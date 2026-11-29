import Mathlib

/-!
# OEIS A400888: Contents of the quarter-turn corrected Stern vectors associated with the column words of the Gosper-Lafitte triangle

Source: https://oeis.org/A400888
Credit: @dotneet

Let `s(n)` be Stern's diatomic sequence (OEIS A002487), with `s(0) = 0`, `s(1) = 1`,
`s(2m) = s(m)`, and `s(2m + 1) = s(m) + s(m + 1)`.
For each `n ≥ 0`, let `p = s(n)` and `q = s(n + 1)`. By the modular formula of OEIS A000361,
the top-to-bottom filled-empty word `V(n) = (v_0, ..., v_{q-1})` of column `n` of the
Gosper-Lafitte triangle is given for `0 ≤ j < q` by
`v_j = (((j * p - 1) mod q) + 1 - p) mod 2` (using Euclidean remainder modulo `q` in `ℤ`),
with `1` for filled and `0` for empty.

Starting from `(1, 1)` and reading `V(n)` in order, replace `(P, Q)` by `(P + Q, Q)` on `1`
and by `(P, P + Q)` on `0` to obtain the Stern vector `(p_n, q_n)`. Let `f_n` and `e_n` be the
numbers of `1`s and `0`s in `V(n)`. Then
`a(n) = gcd(p_n - e_n, q_n + f_n)` is the content of the quarter-turn corrected vector
`(p_n, q_n) + (-e_n, f_n)`.

Conjecture (OEIS A400888): the sequence `a(n)` is surjective onto the positive integers.
-/

namespace OMA.S_oeis_a400888

/-- Stern's diatomic sequence (OEIS A002487). -/
def stern : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if (n + 2) % 2 = 0 then
      stern ((n + 2) / 2)
    else
      stern ((n + 2) / 2) + stern ((n + 2) / 2 + 1)

/-- The top-to-bottom binary column word `V(n)` of column `n` of the Gosper-Lafitte triangle
(OEIS A000361, read in reverse order), where `true` represents `1` (filled) and `false` represents
`0` (empty). -/
def columnWord (n : ℕ) : List Bool :=
  let p : ℤ := stern n
  let q : ℕ := stern (n + 1)
  (List.range q).map fun j =>
    ((((j : ℤ) * p - 1) % (q : ℤ) + 1 - p) % 2) == 1

/-- The Stern vector `(p_n, q_n)` obtained from a binary word by starting at `(1, 1)` and
applying `(P, Q) ↦ (P + Q, Q)` on `true` (`1`) and `(P, Q) ↦ (P, P + Q)` on `false` (`0`). -/
def sternVector (w : List Bool) : ℕ × ℕ :=
  w.foldl (fun pq b => if b then (pq.1 + pq.2, pq.2) else (pq.1, pq.1 + pq.2)) (1, 1)

/-- `a(n) = gcd(p_n - e_n, q_n + f_n)`, the content of the quarter-turn corrected Stern vector
of column `n` (OEIS A400888). -/
def a (n : ℕ) : ℕ :=
  let w := columnWord n
  let pq := sternVector w
  let f := w.count true
  let e := w.count false
  Int.gcd ((pq.1 : ℤ) - (e : ℤ)) ((pq.2 : ℤ) + (f : ℤ))

/-- Conjecture (OEIS A400888): the sequence `a(n)` is surjective onto the positive integers. -/
theorem main : ∀ m : ℕ, 0 < m → ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a400888
