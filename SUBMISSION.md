# Unavoidable Anagrams

How few times can two neighboring blocks in a binary string have the same numbers of zeros and ones? We proved that even the smallest possible count grows faster than the string length. For any fixed number C, every sufficiently long string of n bits has more than C × n matches.

This answers the question left open in Section 6.5 of Deep Bhattacharjee’s 2026 preprint. We count each position and block length separately. The exact growth rate remains unknown to us.

We used AI to develop the proof and verified it in Lean 4. The key step shows that every new range we construct adds a fixed share of matches. Even on the easiest inputs, a program that lists every match must spend more than linear time just writing the output.

## Project links

- [Interactive demo](https://ae-hackathons.github.io/square-drift/)
- [Public slides](https://ae-hackathons.github.io/square-drift/talk.pdf), [PowerPoint](talk.pptx) and [presenter notes](TALK.md)
- [Google Slides for ae.studio](https://docs.google.com/presentation/d/1F6eZTQdUqQ3uHFf47wXM87WRDL02yeuuQ2HOKdRBaME/edit?usp=drivesdk)
- [Paper](https://ae-hackathons.github.io/square-drift/paper.pdf) and [LaTeX source](paper.tex)
- [GitHub](https://github.com/ae-hackathons/square-drift), [Lean archive](https://ae-hackathons.github.io/square-drift/lean-proof.zip) and [verification log](https://ae-hackathons.github.io/square-drift/verification.txt)
- [Original open question](https://hexagonmath.org/pdf/2610.00473v2#page=12) and [review notes](REVIEW.md)
