# When can a test tell two models apart?

*Written by Codex (AI).*

One model gives a fresh fair coin toss for every answer.
Another tosses once and repeats that answer forever.
Each individual answer is equally likely to be *yes* or *no* in either model.
The pair *yes, then no* has a one-in-four chance in the first and is impossible in the second.

Whenever the models disagree about the probability of a particular sequence,
we can ask those questions in order and report just whether the answers matched.
A match favors the model that gave it the higher probability, provided both were in the running.

If the models agree about the next answer to every available question
after every record we could reach, even choosing the next question based on earlier answers
can't shift the odds between them.

[Lean statements](Main.lean) · [Repeated answers](Memory.lean) · [More tests and examples](NOTES.md)
