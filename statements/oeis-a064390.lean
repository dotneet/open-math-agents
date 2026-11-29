import Mathlib

/-!
# OEIS A064390: exceptional exponents for double-error-correcting binary cyclic codes

Source: https://oeis.org/A064390
Credit: @dotneet

OEIS A064390 is the sequence of positive integers of the form `2^k * (2^n + 1)`
or `2^k * (4^n - 2^n + 1)` (with `k, n ∈ ℕ`):

  1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 16, 17, 18, 20, 24, 26, 32, ...

Call a positive integer `m` exceptional if the binary cyclic code of length
`2^k - 1` with defining zeros `w` and `w^m` (where `w` is a primitive element
of `GF(2^k)`) is double-error-correcting for infinitely many `k`. The conjecture
recorded in OEIS A064390 (due to Janwa, McGuire, and Wilson, 1995) states that
the exceptional exponents `m` are precisely the terms of A064390 with the powers
of `2` omitted (equivalently, `2^k * (2^n + 1)` with `n ≥ 1` or
`2^k * (4^n - 2^n + 1)` with `n ≥ 2`, i.e., `2^k`-multiples of Gold and
Kasami-Welch exponents). Hernando and McGuire proved the classification for odd
exponents at least 3 (https://arxiv.org/abs/0903.2016). Doubling an exponent
preserves the binary code since evaluating a binary polynomial at the square
of a field element squares its value. The odd exponent 1 gives the Hamming
code for lengths `2^k - 1` with `k ≥ 2`.

Conventions:
* `GF(2^k)` for `k ≥ 1` is `GaloisField 2 k`, and a primitive element `w` is a
  primitive `(2^k - 1)`-th root of unity (`IsPrimitiveRoot w (2 ^ k - 1)`).
  Since all primitive elements of `GF(2^k)` are powers `w^r` with
  `gcd(r, 2^k - 1) = 1`, the resulting codes are permutation-equivalent and
  have the same minimum Hamming distance.
* A binary word `c : Fin (2 ^ k - 1) → ZMod 2` belongs to the binary cyclic
  code with zeros `w` and `w^m` when the polynomial `∑ i, c_i X^i` vanishes at
  both `w` and `w^m` in `GaloisField 2 k`.
* A binary code is double-error-correcting when every two distinct codewords
  have Hamming distance at least `5` (`5 ≤ hammingDist c₁ c₂`).
* In `ℕ`, `4 ^ n - 2 ^ n + 1` has no underflow since `2 ^ n ≤ 4 ^ n` for all
  `n : ℕ`.
-/

namespace OMA.S_oeis_a064390

/-- A binary word `c` of length `2^k - 1` lies in the binary cyclic code with
defining zeros `w` and `w^m` in `GF(2^k)` when the associated binary polynomial
vanishes at `w` and `w^m`. -/
def InBinaryCyclicCode (k m : ℕ) (w : GaloisField 2 k) (c : Fin (2 ^ k - 1) → ZMod 2) : Prop :=
  (∑ i : Fin (2 ^ k - 1), c i • w ^ i.val = 0) ∧
    (∑ i : Fin (2 ^ k - 1), c i • (w ^ m) ^ i.val = 0)

/-- The binary cyclic code of length `2^k - 1` with zeros `w` and `w^m` is
double-error-correcting, i.e., any two distinct codewords have Hamming distance
at least `5`. -/
def IsDoubleErrorCorrectingCode (k m : ℕ) (w : GaloisField 2 k) : Prop :=
  ∀ c₁ c₂ : Fin (2 ^ k - 1) → ZMod 2,
    InBinaryCyclicCode k m w c₁ →
    InBinaryCyclicCode k m w c₂ →
    c₁ ≠ c₂ →
    5 ≤ hammingDist c₁ c₂

/-- An exponent `m` is exceptional if for infinitely many `k ≥ 1`, the binary
cyclic code of length `2^k - 1` with zeros `w` and `w^m` (`w` primitive in
`GF(2^k)`) is double-error-correcting. -/
def IsExceptional (m : ℕ) : Prop :=
  Set.Infinite
    {k : ℕ | 1 ≤ k ∧ ∃ w : GaloisField 2 k,
      IsPrimitiveRoot w (2 ^ k - 1) ∧ IsDoubleErrorCorrectingCode k m w}

/-- Membership in OEIS A064390: numbers of the form `2^k * (2^n + 1)` or
`2^k * (4^n - 2^n + 1)`. -/
def InA064390 (m : ℕ) : Prop :=
  ∃ k n : ℕ, m = 2 ^ k * (2 ^ n + 1) ∨ m = 2 ^ k * (4 ^ n - 2 ^ n + 1)

/-- Classification recorded in OEIS A064390: a positive integer `m` is
exceptional if and only if `m` belongs to A064390 and is not a power of `2`. -/
theorem main : ∀ m : ℕ, 0 < m → (IsExceptional m ↔ InA064390 m ∧ ¬ ∃ j : ℕ, m = 2 ^ j) := by
  sorry

end OMA.S_oeis_a064390
