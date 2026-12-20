# Unavoidable Anagrams

Allow about five minutes. Open [the demo](https://ae-hackathons.github.io/square-drift/) and select “Short example” before presenting. The full proof is attached to the PDF and included in the editable deck’s notes.

## 1. Unavoidable Anagrams

Why even the best binary string eventually has more matches per bit than any fixed limit

Tiago de Gaspari    /    AI Math Hackathon

Our question is about how much repetition a string designer can avoid. We count two neighboring blocks as a match when one can be rearranged to form the other.

## 2. Two ways to match in just four bits

Look at 01 next to 10.

Each half has one zero and one one. Their order can change. This kind of pair is called an abelian square.

The two middle ones also match. That gives two matches at the same split.

Read the bits from left to right. The orange dot represents the full string and the blue dot the shorter match. We count a location and a half-length each time, including overlaps.

Interactive demo    /    Short example

## 3. What if we use only zeros?

Twelve zeros give 36 matches.

There are 11 ways to take two neighboring single bits. For blocks of two, there are 9 positions. Then 7, 5, 3 and 1.

Each dot counts once, even when the same text appears elsewhere.

The horizontal position is the split. Move up for larger halves. Click the All zeros preset to explore.

Interactive demo    /    All zeros

## 4. How few can we get away with?

At 12 bits, the minimum is 8.

We tried all 4,096 strings of this length. The string on the left is one of the best.

What happens if we keep making the string longer?

The small counts also agree with OEIS A268084. Searching finite lengths helps us test definitions. The proof must handle arbitrary lengths and all possible strings.

Interactive demo    /    Fewest for 12     •     OEIS A268084

## 5. Can matches per bit stay bounded?

Pick any limit, even a million matches per bit.

We proved that beyond some length, every binary string has more matches than that limit times its length. This is an average across the whole string.

The result answers the growth question left open in Section 6.5 of Bhattacharjee’s preprint.

Simpson asked for the minimum count T(n). The 2026 preprint asked specifically whether T(n) divided by n has a finite limit. Our proof shows that this ratio tends to infinity. It does not determine T(n) exactly. Research priority needs independent review.

Simpson, Question 0.7 (2018)    /    Bhattacharjee, Section 6.5 (2026)

## 6. How do we recognize a match?

Count the ones on the right and subtract the ones on the left.

Zero means the halves match. Now add one bit to each side. The difference can go up by one, go down by one or stay still.

If the lead changes sides as the blocks grow, the difference must pass through zero.

Both blocks have the same length, so matching the ones automatically matches the zeros. The difference is a second difference of the running count of ones.

Proof    /    Words.lean and Windows.lean

## 7. What if one side stays ahead?

A big lead at one split gives the same side a lead at nearby splits.

Suppose almost no split gives a match or keeps the gap small. Then almost every split nearby favors the same side across a whole range of block sizes.

We show that this much agreement is impossible.

Changing the split by one changes the difference by at most four. A lead larger than four times the window length spreads across it. At each split without a match the sign then persists. For the contradiction we may reverse the sign everywhere.

Proof    /    Windows.lean    /    spread and window

## 8. Why the lead cannot persist

Track the running count of ones. A right-hand lead puts the middle below the average of its two neighbors.

We subtract a distance penalty to keep the highest score away from the edges. At that highest point, neither neighbor can score higher.

We choose the penalty so the lead still puts one neighbor above the highest score. That is impossible.

Multiply the signed running count by 32 times the square of the starting half-length R. Subtract the sum of distances to clean central points. Choose a maximum over good splits. Take the shortest allowed jump with two good endpoints. For a short jump the penalty changes too little. For a long jump many blocked shorter jumps force a dense cluster of exceptions. The clean points avoid it, so the penalty is linear across the jump. Page 3 proves both estimates.

Proof    /    The maximum argument on page 3 of the paper

## 9. Can the gaps all stay small?

Group splits by the remainders of their position and running count after division by a large number.

If too many gaps stay small without a match, Roth’s theorem gives three equally spaced splits in one group. Their two blocks differ in ones by a multiple of that number.

The gap is smaller than the divisor. The only possible multiple is zero, which gives a match.

Roth’s theorem says that a set with a fixed positive fraction of the positions in a long enough interval contains a nonconstant three-term arithmetic progression. Using the position remainder makes the spacing at least the required minimum half-length.

Proof    /    Sparse.lean    /    Roth’s theorem in mathlib

## 10. Each new range adds more matches

Choose any starting block size. We can find a finite range from there that forces at least one match per 8,192 bits on average.

Start the next range above the previous one. Each range adds new matches because its sizes have never been counted before. The string must be long enough for all the ranges.

With enough ranges, the total beats any fixed number of matches per bit.

There are at least K divided by 1,024 successful splits in a block of length 4K. Tiling the string and discarding the leftover part gives the constant 8,192. The thresholds can be enormous. This argument gives no precise growth rate.

Proof    /    Bands.lean and Words.lean    /    band and iterate

## 11. Why it matters for algorithms

Imagine a program that must write one line for every match.

Even the shortest possible output eventually exceeds any fixed number of lines per input bit. Just writing those lines takes more than linear time, even on the easiest inputs.

A program that returns only a count or a compressed description could behave differently.

We have proved a best-case output-size lower bound for explicit enumeration in a model with at least one step per record. The proof gives no timing prediction for a particular input size. The demo is at https://ae-hackathons.github.io/square-drift/

Consequence    /    Explicit reporting with one record per occurrence

## 12. Lean checks the full argument

For every multiplier C, one threshold N works for every binary string.

Here w is a list of bits. Its length is the number of input bits. The hash sign counts the occurrence pairs. The last steps rely on iterate, which uses the density proof for disjoint ranges. The complete eight source files appear in the speaker notes on slides 5 through 12 and in the ZIP attached to the PDF. Run bash verify.sh with the pinned dependencies. Lean verifies the mathematics. It cannot certify priority.

Formal proof    /    SquareDrift.lean    /    superlinear

~~~lean
theorem superlinear (C : ℕ) :
    ∃ N : ℕ, ∀ w : List Bool, N ≤ w.length → C * w.length < #(occurrences w) := by
  obtain ⟨k,hk⟩ := iterate (8192*C+1)
  refine ⟨8*k+1,?_⟩
  intro w hw
  have le : #(through w k) ≤ #(occurrences w) := card_le_card (filter_subset _ _)
  have a := hk w (by omega)
  rw [add_mul,mul_assoc,one_mul] at a
  omega
~~~
