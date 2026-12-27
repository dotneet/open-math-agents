import OMAReductions.R_mo_497324_R1_H1_R1_H2_R1

-- MathOverflow 497324. A single witness works for every proposed shift.
-- The gcd at 154 is 683, the first prime in OEIS A344202. All 300
-- following gcds are 1. The checks use the original integer powers.
theorem OMA.solution : OMA.R_mo_497324_R1_H1_R1_H2_R1.H1 := by
  have hit : Nat.gcd (2^154 - 1) (3^(154+1) - 1) = 683 := by decide +kernel
  have gap : ∀ p : Fin 301, 0 < p.val →
      Nat.gcd (2^(154+p.val) - 1) (3^(154+p.val+1) - 1) = 1 := by
    decide +kernel
  intro P hP hle
  refine ⟨154, by decide, ?_⟩
  have h := gap ⟨P, by omega⟩ hP
  rw [hit, h]
  decide
