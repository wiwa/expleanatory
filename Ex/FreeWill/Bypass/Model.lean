module

public import Ex.FreeWill.ActionModel

/-!
# Selection and bypass with a shared decision channel

The recorded channel has three stages. A verdict sets a switch, and the switch determines an order.
Each stage can be externally overridden. In a normal run the direct act supplies the verdict,
while the bypass model sends a relay bit through the same channel.
Pairing the relay bits with the defaults gives the same observed runs, including the same response
to overrides. The availability of direct selection is part of the modeled action menu.

The bit indexes alternative continuations from the modeled prefix. The menu uses it to single out
an actual run and ranges over both bits when evaluating guarantees. No probabilities are needed.

## Main statements

[The comparison](Main.lean) uses `recorded_overrides_do_not_identify_control` to test
availability and `recorded_overrides_do_not_identify_actual_selection` to test actual use.
-/

@[expose] public section

namespace Ex.FreeWill.Bypass

/-- The direct-selection model and the relay-only model. -/
inductive Mode where
  | selection
  | relay

/-- An experiment may leave each recorded variable alone or set it explicitly. -/
structure Override where
  verdict : Option Bool := none
  setting : Option Bool := none
  order : Option Bool := none

/-- The variables recorded after the choice source. The actuator's provenance is hidden. -/
structure Trace where
  verdict : Bool
  setting : Bool
  order : Bool

/-- The selection mode allows either direct act as well as the relay. The relay mode allows only
`none`, the act that accepts the relay result. -/
def Available : Mode → Option Bool → Prop
  | .selection, _ => True
  | .relay, action => action = none

/-- In the paired normal run, the selector sets the channel to the bit that the relay would
otherwise supply. The actual action in the relay model accepts the relay's setting. -/
def normalAction : Mode → Bool → Option Bool
  | .selection, bit => some bit
  | .relay, _ => none

/-- The channel propagates the verdict unless an external override replaces one of its stages.
A direct act supplies the verdict and a relay act takes the independently supplied bit. -/
def runUnderAction (action : Option Bool) (relayBit : Bool) (patch : Override) : Trace :=
  let verdict := patch.verdict.getD (action.getD relayBit)
  let setting := patch.setting.getD verdict
  ⟨verdict, setting, patch.order.getD setting⟩

/-- The paired experiment couples the bit used in the normal act with the bit supplied to the relay.
The hidden source receives no intervention from the three recorded overrides. -/
def run (mode : Mode) (bit : Bool) (patch : Override) : Trace :=
  runUnderAction (normalAction mode bit) bit patch

/-- An action admitted by the modeled menu. -/
abbrev Act (mode : Mode) := { action : Option Bool // Available mode action }

/-- Restrict the shared channel to the supplied available acts. Holding the act fixed still permits
either value of the relay bit. -/
def menuFor {available : Option Bool → Prop} (actual : Subtype available) (actualBit : Bool) :
    Menu (Subtype available) Bool where
  possible action order := ∃ bit : Bool, order = (runUnderAction action.val bit {}).order
  hasOutcome action := ⟨action.val.getD false, false, rfl⟩
  actualAction := actual
  actualOutcome := (runUnderAction actual.val actualBit {}).order
  actualPossible := ⟨actualBit, rfl⟩

/-- The mode's available acts and order outcomes in the absence of an external override. -/
def menu (mode : Mode) (actualBit : Bool) : Menu (Act mode) Bool :=
  menuFor ⟨normalAction mode actualBit, by
    cases mode with
    | selection => exact trivial
    | relay => rfl⟩ actualBit

end Ex.FreeWill.Bypass
