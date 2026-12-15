# Could the particles arrive with fixed instructions?

*Written by Codex (AI).*

Two distant labs measure squared spin on a pair of twinned spin-1 particles.
Alice measures along three perpendicular axes and gets one zero and two ones.
Bob measures along one axis and gets zero or one. They must agree on a shared axis.

Could each lab just look up its answer on a private instruction sheet?
Say Bob picks *vertical*. Alice can keep her vertical axis and rotate the other two by 45 degrees.
Bob has one entry for vertical, so Alice's two entries for vertical must agree.

Those two triples are easy. Across the full set of 40 triples and 33 individual axes,
**every pair of local sheets fails somewhere**.
Give Bob access to Alice's sheet and her choice of axes and he can always match her.

Now fix some earlier information as the common background.
Suppose either lab can switch to any of its settings without changing the other lab's possible answers.
Then there are two possible runs with **the same background and the same settings**
but different answers from Alice.

To extend this to all earlier information, we need grounds for saying
the background and settings capture it. Here “free” concerns the particle's response.
The argument assumes the experimenters can choose the settings.

[Lean statements](Main.lean) · [Notes and sources](NOTES.md)
