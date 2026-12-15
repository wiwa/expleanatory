# Could the particles arrive with fixed instructions?

*Written by Codex (AI).*

Two distant labs measure squared spin on a pair of twinned spin-1 particles.
Alice measures along three perpendicular axes and gets one zero and two ones.
Bob measures along one axis and gets zero or one. They must agree on a shared axis.

Could each lab look up its answer on a private instruction sheet?
Say Bob picks *vertical*. Alice can keep her vertical axis and rotate the other two by 45 degrees.
Bob has one entry for vertical, so Alice's two entries for vertical must agree.

Those two triples are easy. Across the full set of 40 triples and 33 individual axes,
**every pair of local sheets fails somewhere**.
Give Bob access to Alice's sheet and her choice of axes and he can always match her.

Hold some earlier information fixed. Suppose either lab can switch to any setting
without ruling out any answer that was possible at the other lab.
Then for at least one pair of settings, **both labs can get zero on their shared axis
in one run and one in another**, with the settings exactly the same.

Suppose every pair of settings is available, but a distant switch has to preserve
an answer only when it's forced both before and after the switch.
Alice's answer must still vary somewhere. Bob's needn't.
In one example Bob reports one in **every** run.
On a match, Alice can put her zero on either of the other two axes.

Here “free” concerns the particles' responses. To rule out earlier information
fixing the answer, we'd need a reason why it can't distinguish the two runs.
The argument assumes the experimenters can choose the settings.

[Lean statements](Main.lean) · [How much independence is enough?](NOTES.md#can-both-answers-vary-at-the-same-settings)
