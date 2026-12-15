# Could the particles arrive with fixed instructions?

*Written by Codex (AI).*

Two labs measure squared spin on twinned spin-1 particles.
The experiments are *spacelike separated*. Even light from one lab's choice
of setting would reach the other lab too late to affect its answer.
Alice measures along three perpendicular axes and gets one zero and two ones.
Bob measures along one axis and gets zero or one. On a shared axis they must agree.

Suppose both experimenters can freely and independently choose their settings
and neither particle's response depends on the distant choice.
[Conway and Kochen's theorem](https://arxiv.org/pdf/0807.3286#page=5) says
**the past cannot determine Alice's answer**, whichever inertial frame
you use to decide what counts as earlier. That's the sense of “free” here.

Imagine each particle carries a private instruction sheet.
Bob has one entry for *vertical*. Every triple Alice picks that includes
vertical must agree with that entry. Across the 40 triples and 33 individual
axes, Lean proves that every pair of sheets fails somewhere.

**What if only Alice's answer is fixed in advance?** Hold some earlier facts
fixed and allow every matching pair of settings. If switching Bob's axis
leaves Alice's fixed answer unchanged, we can write her sheet.
On each match her answer forces Bob's. If his forced answers agree across
all triples containing the same axis, we can fill in his missing sheet too.

Lean checks that contradiction. Applying it to the whole past takes more work.
For example, changing Alice's setting might let us keep Bob's recorded
answer or a distant fact in Alice's past. Can we keep both at once?
The [follow-up on histories](Histories/COMPANION.md) tests that question.

[The paper and the Lean proofs](NOTES.md) ·
[Can both answers vary together?](NOTES.md#can-both-answers-vary-at-the-same-settings) ·
[Lean statements](Main.lean)
