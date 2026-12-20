# Reproducing the proof

Use Lean 4.19.0 and Lake with the included toolchain and dependency manifest. With elan installed, unpack the ZIP, open the directory containing lakefile.toml and run

```sh
lake exe cache get Mathlib.Combinatorics.Additive.Corner.Roth Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
bash verify.sh
```

Lake fetches the pinned dependencies. The mathlib cache saves compilation time. If the native cache executable fails to link after dependency checkout, use `lake env lean --run .lake/packages/mathlib/Cache/Main.lean get` followed by the same four modules. Alternatively run the build without a cache. An online dependency fetch may be needed. No external solver or experiment supplies proof data.

The script builds the library, checks the root file with warnings as errors, inspects the axioms of eight named declarations and scans local Lean source for common proof shortcuts. The expected dependencies are propext, Classical.choice and Quot.sound. The source scan is supplementary. The Lean kernel checks the proofs. The verification log records one local run.

Start with SquareDrift/Words.lean for the occurrence definition. A pair (i,r) in this code describes blocks [i−r,i) and [i,i+r). A starting index s in zero-based notation corresponds to i=s+r. Positive r and both boundaries are enforced, and both symbols are counted. The minimum ranges over all finite Boolean lists of length n. The theorem minimum_rate divides in the reals and concerns n tending to infinity. The theorem no_linear covers every real constant and every eventual prefix bound.

To read in dependency order, open Cover, Barrier, OneSign, Sparse, Windows, Bands and Words in SquareDrift/, then SquareDrift.lean. Roth's theorem is imported from mathlib. No part of the browser demonstration is a premise.
