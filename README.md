# The r-full parts of two consecutive integers (Erdős problem #367)

**Iulian Robert Andrei**, Independent researcher, Bucharest, Romania · 2 December 2026 · preprint draft, not peer-reviewed

Note: [`rfull-consecutive.pdf`](rfull-consecutive.pdf) (source: `rfull-consecutive.tex`).

## The question

Let B_r(m) be the r-full part of m, the product of the prime powers p^a ∥ m with a ≥ r. Erdős and Graham (1980, p. 68) asked for upper and lower bounds for the product of B_r over k consecutive integers ([Erdős problem #367](https://www.erdosproblems.com/367)). Under the abc conjecture this product is ≪ n^{r/(r−1)+ε} for every fixed k (Langevin; Shorey–Tijdeman 2016, Theorem 8.1(a)).

## Results for two consecutive integers (k = 2)

All lower bounds below are **unconditional**. That the exponent r/(r−1) is the **exact** value follows **only under abc**.

| r | lower bound for B_r(n)·B_r(n+1), infinitely often | exponent | previous lower bound |
|---|---|---|---|
| even | n^{r/(r−1)−o(1)}; for r ≥ 4 the ratio to n^{r/(r−1)} is unbounded | r/(r−1) | (r+1)/r [ST16]; 1 + (r+1)/r² claimed [Hu26] |
| 3 | > 1.24 · n^{3/2} | 3/2 | 40/27 claimed [Hu26] |
| 5 | > n^{5/4}/2000 | 5/4 | 31/25 claimed [Hu26] |
| 7 | ≥ e^{−19.33} · n^{351/301} | **351/301 ≈ 1.16611, partial record only** (abc limit 7/6 ≈ 1.16667) | 57/49 ≈ 1.16327 claimed [Hu26] |
| odd ≥ 7 | exponent (r³+r+1)/(r³−r²+r) | partial; the exact value is open | 1 + (r+1)/r² claimed [Hu26] |

For blocks of length k → ∞, the exponent r/(r−1) is approached for every odd r (Theorem C of the note).

Previous bounds:
- **[ST16]** T. N. Shorey and R. Tijdeman, *Arithmetic properties of blocks of consecutive integers*, in *From Arithmetic to Zeta-Functions*, Springer, 2016, 455–471, eq. (15) (arXiv:1612.05438).
- **[Hu26]** S. Hughes, comment of 10 June 2026 on the [discussion thread of problem #367](https://www.erdosproblems.com/forum/thread/367); Lean files at [github.com/scottdhughes/erdos367](https://github.com/scottdhughes/erdos367) (commit of 10 June 2026).

As of 2 December 2026 that thread has no later comments, the problem page lists no proof claims, and we found no later work on arXiv.

## Constructions (metoda folosită)

- **Even r:** a ladder a_{j+1} = (2a_j − 1)^r. Each term is a perfect r-th power, and the integer just below it absorbs the previous pair, because 4a(a−1) divides (2a−1)^r − 1.
- **r = 3 and r = 5:** Pell-type polynomial identities, in the spirit of Danilov (1982) and Elkies (2000):
  - r = 3: 64x³w + (x−w)³(9x−w) = (3x²+6xw−w²)². The first pair is 6655 = 5·11³ and 6656 = 2⁹·13.
  - r = 5: 27y⁵L = A⁵m + g⁶, with g = 17y² + 3yz − z². The first pair is 156249999 and 156250000 = 2⁴·5¹⁰.
- **r = 7 (partial):** a rational 7-valent Shabat polynomial of degree 43, composed with x⁷, plus Hughes's Hensel step.
- **Second construction for r = 3:** an iterated quintic, from an infinite family of trivalent Shabat polynomials over ℚ.

## Verification

- `verification/`: PARI/GP scripts, one per theorem, with their output logs. They check the identities symbolically, the divisibilities and orbits with exact integers, full factorisations of the first terms, and the constants.
- Every check was also done by a second, separately written program while the results were being found.
- `lean/`: Lean 4 / Mathlib formalisations. Toolchain leanprover/lean4:v4.33.1, Mathlib revision 0df444a360ea. They contain no `sorry`, and the logs list only the axioms propext, Classical.choice and Quot.sound. They cover:
  - the divisibility core and main inequality of Theorem A (`RFullLadder*.lean`);
  - the ladder of Theorem C (`OddLongBlock.lean`);
  - the iterated quintic, Theorem E (`CubeLadder.lean`).
- Theorems B and D are **not** formalised.
- An independent referee re-checked Theorems A, C and E. This referee was an AI agent without access to our working files. Theorems B and D were re-checked by separate programs.

## Credit

Iulian Robert Andrei. Claude (Anthropic) assisted with the constructions, the proofs, the Lean formalisations and the verification.
