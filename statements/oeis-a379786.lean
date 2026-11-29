import Mathlib

/-!
# OEIS A379786: Sloane's bound on the square-difference greedy sequence

Let `seq = A377091 : ℕ → ℤ` be defined by `seq 0 = 0` and, for `k ≥ 1`, `seq k` is the
integer `x` of smallest absolute value (trying `1, -1, 2, -2, 3, -3, ...` in this order)
such that `x` does not occur among `seq 0, ..., seq (k - 1)` and `|x - seq (k - 1)|` is a
perfect square. Initial terms: `0, 1, 2, -2, -1, 3, 4, 5, -4, -3, 6, 7, 8, -8, -7, ...`.

A379059(n) is the index `i` with `seq i = n`, and A379786(n) = A379059(n) - 2n.

Conjecture (N. J. A. Sloane, Jan 19 2025): for `n ≥ 10`, `|A379786(n)| < 2 √n`;
for `n ≥ 1000`, `|A379786(n)| < 1.59 √n`.

Source: https://oeis.org/A379786 (see also https://oeis.org/A377091, https://oeis.org/A379059)
Credit: @dotneet
-/

namespace OMA.S_oeis_a379786

/-- Enumeration of `ℤ` in the order `0, 1, -1, 2, -2, 3, -3, ...`. -/
def enumInt (t : ℕ) : ℤ :=
  if t = 0 then 0 else if t % 2 = 1 then (((t + 1) / 2 : ℕ) : ℤ) else -(((t / 2 : ℕ) : ℤ))

/-- `isSq n` holds iff `n` is a perfect square, i.e. `∃ r : ℕ, r * r = n`. -/
def isSq (n : ℕ) : Bool := Nat.sqrt n * Nat.sqrt n == n

/-- `hist k` is the list `[seq k, seq (k - 1), ..., seq 0]` (most recent term first).
At step `k + 1` at most `k + 1` values are visited, while the `k + 2` distinct values
`prev + r ^ 2` (`r ≤ k + 1`) all have `enumInt` index `< 2 * (|prev| + (k + 1) ^ 2) + 3`,
so the bounded search below always succeeds (the `getD 0` default is never used). -/
def hist : ℕ → List ℤ
  | 0 => [0]
  | k + 1 =>
    let l := hist k
    let prev := l.headD 0
    let next := (((List.range (2 * (prev.natAbs + (k + 1) ^ 2) + 3)).map enumInt).find?
      (fun x => !(l.contains x) && isSq (x - prev).natAbs)).getD 0
    next :: l

/-- OEIS A377091. -/
def seq (k : ℕ) : ℤ := (hist k).headD 0

/-- Sloane's conjecture on A379786(n) = A379059(n) - 2n, where A379059(n) is the
(unique) index `i` with `seq i = n`. -/
theorem main :
    (∀ n : ℕ, 10 ≤ n → ∃ i : ℕ, seq i = (n : ℤ) ∧
        |(i : ℝ) - 2 * (n : ℝ)| < 2 * Real.sqrt (n : ℝ)) ∧
    (∀ n : ℕ, 1000 ≤ n → ∃ i : ℕ, seq i = (n : ℤ) ∧
        |(i : ℝ) - 2 * (n : ℝ)| < (159 / 100 : ℝ) * Real.sqrt (n : ℝ)) := by
  sorry

end OMA.S_oeis_a379786
