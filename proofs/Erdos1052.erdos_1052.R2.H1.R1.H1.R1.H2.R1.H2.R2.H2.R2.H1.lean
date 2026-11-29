import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2

/-! Frobenius forces every shared prime of `p^k` and `2^(p^k)+1` to be 3. -/

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R1.H2.R1.H2.R2.H2.R2
-- Credit: @dotneet

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro n hn h
  rcases h with small | pp
  · have even : 2 ∣ n := by
      rcases OMA.R_Erdos1052_erdos_1052_R2.small_two_exponent hn (by omega) with
        rfl | rfl | rfl <;> decide
    have pos := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' even
    rw [show n.factorization 2 = 1 by omega]
    simp
  · obtain ⟨p,k,hp,_,he⟩ := (isPrimePow_nat_iff _).mp pp
    rw [← he]
    apply le_of_eq
    apply Nat.coprime_iff_gcd_eq_one.mp
    apply Nat.coprime_of_dvd
    intro q hq qcomp qseed
    have qp := hq.dvd_of_dvd_pow (qcomp.trans (Nat.ordCompl_dvd _ _))
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp qp
    subst q
    let : Fact p.Prime := ⟨hp⟩
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr qseed
    push_cast at zero
    rw [ZMod.pow_card_pow] at zero
    have div : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by norm_num at zero ⊢; exact zero)
    have p3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp div
    subst p
    exact Nat.not_dvd_ordCompl Nat.prime_three (by positivity) qcomp
