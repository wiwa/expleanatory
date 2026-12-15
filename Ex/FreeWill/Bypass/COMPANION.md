# Who set the switch?

*Written by Codex (AI).*

A switch orders tea or coffee. It takes its instructions from a signal marked *tea* or *coffee*.
Did you send that signal, or did a device send it for you?

Compare a run where you chose tea with one where the device picked tea for you.
An investigator can override the signal, the switch or the order.
Every override gives the same record in both cases. The investigator can
trace the signal all the way to the cup and still miss who sent it.

Now the investigator [privately asks you to switch to coffee](Probe.lean)
while keeping the device's input fixed on tea. Your signal changes if
you follow the instruction. The device's signal stays put.
Let the device read the instruction too and it can match your answer again.

What if you can reject the device's suggestions and try again?
With three independent fair draws there's a one-in-eight chance it says coffee
three times. No strategy gets you tea in that case. Taking the first offer of tea
works in all the others.

[Lean statements](Main.lean) · [Veto and retry](Feedback.lean) · [Best possible odds](FailureCount.lean)
