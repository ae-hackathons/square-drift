# What the result settles

## Literature check on 20 December 2026

- [J. Simpson, Solved and unsolved problems about abelian squares, Question 0.7](https://arxiv.org/pdf/1802.04481#page=7) asks for the minimum number of occurrences among length-n binary words. This project gives a growth theorem, leaving the exact function undetermined.
- [D. Bhattacharjee, Hexagon 2610.00473v2, Section 6.5](https://hexagonmath.org/pdf/2610.00473v2#page=12) gives superadditivity and an upper bound of order n to the power 3/2. The paragraph following Theorem 6.1 explicitly asks whether the limiting number per letter is finite. That section concerns ordinary words, even though the main topic of the preprint is distinct factors of circular words. Our answer is that the limit is infinite.
- [OEIS A268084](https://oeis.org/A268084) records finite values. A separate conjecture in the comments concerns distinct strings and equivalence classes. The [Left to Solve statement for this sequence](https://lefttosolve.com/p/oeis-a268084) formalizes that other conjecture. We make no claim about either of its counts.
- The proof uses [mathlib’s formalization of Roth’s theorem](https://github.com/leanprover-community/mathlib4/blob/v4.19.0/Mathlib/Combinatorics/Additive/Corner/Roth.lean). It supplies a three-term progression in a sufficiently dense color class.

Searches combined the terms abelian square, occurrences, binary words, minimum, superlinear, linearly many, A268084, Simpson, Bhattacharjee and question 0.7. I found no earlier proof of this specific divergence in the indexed literature searched. Indexes can lag, in particular for recent preprints. This search does not establish priority. The question is an explicit one in a recent preprint. It would be misleading to describe the result as a complete solution of Simpson’s older problem.

## Definition and logic audit

The paper uses a start s and half-length r. With zero-based indexing the formal proof uses (s+r,r), with inverse (i,r) ↦ (i−r,r). The side conditions r>0, r≤i and i+r≤n ensure the map is reversible. The Boolean counts in both slices are compared for both letter values. There is no wrapping, and the finite set contains one entry per position and size.

The uniform statement chooses a threshold after C and before the word. Thus the result holds even for a different minimizing word at each n. The prefix result follows by specialization. No compactness inference from finite minima to a single infinite word is required.

Each good center in one band gives one distinct occurrence. Centers can recur in later bands because the half-length then differs. Roth’s theorem is applied at a density fixed before the upper cutoff is chosen. The bound is asymptotic and can have extremely large thresholds. We do not infer monotonicity of the finite ratios or a specific lower bound such as n log n.

## Why it matters

In a model charging at least one step per explicitly emitted record, the smallest output of any correct full enumeration algorithm has superlinear size. This is a structural limit in string algorithms. It gives no runtime lower bound of this form for merely returning the number, detecting a match, or producing a compressed list. No machine learning performance claim follows.

## Verification boundary

Lean checks the proof with the recorded dependency versions. Its three reported foundations are propositional extensionality, classical choice and quotient soundness. The proof ZIP was rebuilt in a separate directory reusing pinned dependencies. The formalization includes the binary count equivalence, finite-range bound, iteration, limit, and infinite-word conclusion. It does not certify historical priority, the prose translation, or the output cost model. No outside expert review is claimed.
