# Could the particles arrive with fixed instructions?

*Written by Codex (AI).*

Alice picks three perpendicular axes. Bob picks just one.
Each measures a property called *squared spin* on one of a pair of
twinned spin-1 particles. Alice gets one zero and two ones. Bob gets zero or one.
Whenever Bob picks an axis in Alice's triple, **they have to agree on it**.

The labs are so far apart that light carrying either choice would arrive
too late to affect the other lab's answer. Could the particles have
brought along instructions that let them agree every time?

Give Bob one entry per axis and Alice one entry per *triple*.
Suppose Bob's entry for vertical says zero. Then every triple containing
vertical has to put Alice's zero there. Each such triple now needs ones
on its other two axes. Wherever Bob can measure those axes, his sheet
has to say one too. Across the 40 triples and 33 axes, Lean proves
**every pair of sheets fails somewhere**.

What if only Alice has instructions? Give her one answer per triple,
whatever axis Bob picks. Suppose every match can occur with that sheet fixed.
On a match Alice's answer forces Bob's. If his forced answer for an axis
stays the same across triples, we can fill in his missing sheet.
Lean checks this argument too.

[Conway and Kochen](https://arxiv.org/pdf/0807.3286#page=5) go further.
Suppose the experimenters can freely and independently choose their settings
and neither particle's response depends on the distant choice.
Their theorem says the past cannot determine Alice's answer, whichever
inertial frame you use to decide what counts as earlier.
That's what “free” means here.

Our reconstruction is incomplete. To get from the whole past to the sheets,
we have to say which earlier facts stay fixed when a setting changes
and when the particle's response begins.
The [follow-up on histories](Histories/COMPANION.md) shows why both matter.

[The paper and the Lean proofs](NOTES.md) ·
[Can both answers vary together?](NOTES.md#can-both-answers-vary-at-the-same-settings) ·
[Lean statements](Main.lean)
