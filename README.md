# Unavoidable Anagrams

> **Indago · Local Lean check**
>
> All 34 theorem declarations passed Indago’s local Lean checks module by module. The combined run printed an internal Lean error about duplicate private names. The hosted paper review has not run.
>
> [Local verification record](INDAGO.md) · [Indago checker](https://github.com/ae-hackathons/indago/blob/5411ece1c63b38e4ed3aba070a323145e93eec06/backend/proofaudit/checks/lean/Check.lean)

[Try the demo](https://ae-hackathons.github.io/square-drift/) · [Slides](talk.pdf) · [Paper](paper.pdf) · [Lean source](SquareDrift.lean) · [Proof ZIP](lean-proof.zip)

**Every sufficiently long binary word contains more than C times its length in abelian-square occurrences, for any fixed C.** Two adjacent nonempty blocks form an abelian square if they are anagrams. We count each position and half-length separately. In `0110`, both `1|1` and `01|10` count. In `0000`, three short matches and one long match count.

This gives a negative answer to the finite-limit question in [Bhattacharjee, §6.5, p. 12](https://hexagonmath.org/pdf/2610.00473v2#page=12). It gives partial progress on [Simpson, Question 0.7](https://arxiv.org/pdf/1802.04481#page=7), which asks for the minimum itself. The proof applies to ordinary binary strings. It leaves the exact rate open. See [scope and priority](REVIEW.md).

## Proof in brief

1. Count ones in prefixes. A match is a zero second difference at a valid center and radius.
2. Fix any minimum radius. Within a suitable finite range, Roth’s theorem makes centers with only small nonzero differences rare. A large difference spreads its sign across nearby centers. A maximum argument shows that the same sign cannot persist at almost every center in a window.
3. Thus at least one center per 8,192 bits on average has a match in this range once the word is long enough. Repeat in disjoint ranges. The contributions add without double counting.

Any program writing one record per match takes superlinear time even in the best case, assuming at least one step per record. The argument leaves counting and compressed representations separate.

## Check the result

See [CHECKING.md](CHECKING.md) for the pinned Lean 4.19.0 environment and [the recorded log](verification.txt). Run `bash verify.sh` after dependency setup. The main results in [SquareDrift.lean](SquareDrift.lean) are `superlinear`, `minimum_rate` and `no_linear`. The [word definition and equivalence proof](SquareDrift/Words.lean) connect actual list slices to prefix counts. The proof imports Roth’s theorem from mathlib.

The interactive demo runs entirely locally. Open `index.html` or run `node test.cjs` to repeat the checks of all 524,286 nonempty binary strings up to 18 bits. The tests compare the minima to [OEIS A268084](https://oeis.org/A268084) and compare all pairs to direct sorting through 14 bits. See [test results](tests.txt). Lean uses none of those data.

## Materials

- [Paper source](paper.tex) builds with two runs of `pdflatex paper.tex`.
- [PowerPoint](talk.pptx) contains the complete Lean source in the speaker notes of slides 5–12. The [PDF version](talk.pdf) embeds the Lean ZIP.
- [Presenter script](TALK.md) and [hackathon materials](SUBMISSION.md).

Tiago de Gaspari · December 2026. AI assisted with the research, proof, formalization and materials. This is a preprint with no claim of independent peer review or established research priority.
