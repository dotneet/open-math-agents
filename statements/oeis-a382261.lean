import Mathlib

/-!
# OEIS A382261: Golden-ratio Mills-type prime-generating sequence

Source: https://oeis.org/A382261
Credit: @dotneet

OEIS A382261 gives the terms `⌊x ^ (φ ^ n)⌋` for `n ≥ 1`, where A382260
specifies the least positive real `x` generating primes this way. A382260
discusses this constant under Oppermann's conjecture. The statement below
asserts unconditionally that such a least generator exists. Its membership in
the set of generators says that every term is prime.
-/

namespace OMA.S_oeis_a382261

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def phi : ℝ :=
  (1 + Real.sqrt 5) / 2

/-- Positive real numbers whose golden-ratio powers have prime floors at every positive index. -/
def primeGenerators : Set ℝ :=
  {x | 0 < x ∧ ∀ n : ℕ, 1 ≤ n → Nat.Prime ⌊x ^ (phi ^ n)⌋₊}

/-- The least prime generator specified by OEIS A382260 exists. -/
theorem main : ∃ x : ℝ, IsLeast primeGenerators x := by
  sorry

end OMA.S_oeis_a382261
