import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R2_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R8.H2.R2.H3.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R8.H2.R2.H3.R1
-- Credit: @dotneet
-- H2 := ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) → 4 ≤ padicValNat 2 n → 6 ≤ padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

/-!
Write `a` for the exponent of 2 in `n`, `S` for the odd primes of `n`, `F p = (1 + p ^ e) / p ^ e`
and `V p = v_2 (1 + p ^ e)`. Then `∏ F = 2 ^ (a + 1) / (1 + 2 ^ a)` and `∑ V = a + 1` over `S`, and
`1 + 2 ^ a` divides the odd part of `n`.

With `r = 14 / 13` every odd prime power other than those of 3 and 5 satisfies `F p ≤ r ^ V p`
(the prime powers 7 and 11 use `V = 3` and `V = 2`). The primes 3, 5, 11, 17 have sharper
bounds `r ^ k * F p ≤ c * r ^ V p`. Multiplying these gives
* for `a = 4` (so `17 ∣ n`): `32 / 17 ≤ (18 / 17) * (4 / 3) * (6 / 5) * r`,
* for `a = 5` (so `3 ∣ n` and `11 ∣ n`): `64 / 33 ≤ (4 / 3) * (12 / 11) * (6 / 5) * r`,
and both are false. The weight `(14 / 13) ^ V` and the lemma `padicValNat_two_prod` follow the
merged proof of `Erdos1052.erdos_1052.R9.H2.R2.H1` by zzzfu411.
-/

namespace DNStep_Erdos1052_erdos_1052_R8_H2_R2_H3_R1_H2

open scoped BigOperators

/-- The weight base. -/
def r : ℚ := 14 / 13

/-- `(1 + p ^ e) / p ^ e` for the prime power of `p` in `n`. -/
def F (n p : ℕ) : ℚ := (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p

/-- The 2-adic valuation of `1 + p ^ e`. -/
def V (n p : ℕ) : ℕ := padicValNat 2 (1 + p ^ n.factorization p)

lemma r_one : (1 : ℚ) ≤ r := by norm_num [r]

lemma F_nonneg (n p : ℕ) : 0 ≤ F n p := by
  unfold F
  positivity

lemma F_le (n p b : ℕ) (hb : 0 < b) (h : b ≤ p ^ n.factorization p) :
    F n p ≤ (1 + (b : ℚ)) / (b : ℚ) := by
  unfold F
  have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
  have hle : (b : ℚ) ≤ (p : ℚ) ^ n.factorization p := by exact_mod_cast h
  have hyQ : (0 : ℚ) < (p : ℚ) ^ n.factorization p := lt_of_lt_of_le hbQ hle
  rw [div_le_div_iff₀ hyQ hbQ]
  linarith

lemma V_ge (n p k : ℕ) (h : 2 ^ k ∣ 1 + p ^ n.factorization p) : k ≤ V n p := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold V
  exact (padicValNat_dvd_iff_le (by positivity)).mp h

lemma V_pos (n p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : 1 ≤ V n p := by
  apply V_ge
  have hodd : Odd (p ^ n.factorization p) := (hp.odd_of_ne_two hp2).pow
  simpa using (Odd.add_odd odd_one hodd).two_dvd

/-- A prime with a sharper bound: exponent one is exact, larger exponents are small. -/
lemma special (n p k k0 : ℕ) (c : ℚ) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ n.factorization p)
    (hc : 0 ≤ c) (hk0 : 2 ^ k0 ∣ 1 + p)
    (h1 : r ^ k * ((1 + (p : ℚ)) / (p : ℚ)) ≤ c * r ^ k0)
    (h2 : r ^ k * ((1 + ((p ^ 2 : ℕ) : ℚ)) / ((p ^ 2 : ℕ) : ℚ)) ≤ c * r ^ 1) :
    r ^ k * F n p ≤ c * r ^ V n p := by
  rcases Nat.eq_or_lt_of_le he with he1 | he2
  · have hF : F n p = (1 + (p : ℚ)) / (p : ℚ) := by
      unfold F
      rw [← he1, pow_one]
    have hV : k0 ≤ V n p := by
      apply V_ge
      rw [← he1, pow_one]
      exact hk0
    rw [hF]
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r_one hV) hc)
  · have hF : F n p ≤ (1 + ((p ^ 2 : ℕ) : ℚ)) / ((p ^ 2 : ℕ) : ℚ) :=
      F_le n p (p ^ 2) (by have := hp.pos; positivity) (Nat.pow_le_pow_right hp.pos he2)
    have hV : 1 ≤ V n p := V_pos n p hp hp2
    calc r ^ k * F n p
        ≤ r ^ k * ((1 + ((p ^ 2 : ℕ) : ℚ)) / ((p ^ 2 : ℕ) : ℚ)) :=
          mul_le_mul_of_nonneg_left hF (pow_nonneg (le_trans zero_le_one r_one) k)
      _ ≤ c * r ^ 1 := h2
      _ ≤ c * r ^ V n p := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r_one hV) hc

/-- Every odd prime other than 3 and 5 satisfies the plain weight bound. -/
lemma other (n p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hp5 : p ≠ 5)
    (he : 1 ≤ n.factorization p) : F n p ≤ r ^ V n p := by
  by_cases h7 : p = 7
  · subst h7
    have h := special n 7 0 3 1 hp hp2 he (by norm_num) (by decide) (by norm_num [r])
      (by norm_num [r])
    simpa using h
  by_cases h11 : p = 11
  · subst h11
    have h := special n 11 0 2 1 hp hp2 he (by norm_num) (by decide) (by norm_num [r])
      (by norm_num [r])
    simpa using h
  have hp13 : 13 ≤ p := by
    by_contra hlt
    have hcases : p = 0 ∨ p = 1 ∨ p = 4 ∨ p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 12 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hp
  have h13 : 13 ≤ p ^ n.factorization p := le_trans hp13 (Nat.le_self_pow (by omega) p)
  have hF := F_le n p 13 (by norm_num) h13
  have hV : 1 ≤ V n p := V_pos n p hp hp2
  have hr : r ^ 1 ≤ r ^ V n p := pow_le_pow_right₀ r_one hV
  have e : (1 + ((13 : ℕ) : ℚ)) / ((13 : ℕ) : ℚ) = r ^ 1 := by norm_num [r]
  rw [e] at hF
  exact hF.trans hr

/-- Remove one prime from the product, with its own constant. -/
lemma peel {U : Finset ℕ} {f : ℕ → ℚ} {v : ℕ → ℕ} {c C : ℚ} {k j : ℕ} (q : ℕ)
    (hc : 0 ≤ c) (hf : ∀ p ∈ U, 0 ≤ f p)
    (hin : q ∈ U → r ^ k * f q ≤ c * r ^ v q) (hout : q ∉ U → r ^ k ≤ c)
    (hrest : r ^ j * ∏ p ∈ U.erase q, f p ≤ C * r ^ ∑ p ∈ U.erase q, v p) :
    r ^ (k + j) * ∏ p ∈ U, f p ≤ c * C * r ^ ∑ p ∈ U, v p := by
  have hr0 : (0 : ℚ) ≤ r := le_trans zero_le_one r_one
  by_cases hq : q ∈ U
  · rw [← Finset.mul_prod_erase U f hq, ← Finset.add_sum_erase U v hq]
    have h1 := hin hq
    have hnn : 0 ≤ r ^ j * ∏ p ∈ U.erase q, f p :=
      mul_nonneg (pow_nonneg hr0 j)
        (Finset.prod_nonneg fun p hp => hf p (Finset.mem_of_mem_erase hp))
    have h2 := mul_le_mul h1 hrest hnn (mul_nonneg hc (pow_nonneg hr0 _))
    calc r ^ (k + j) * (f q * ∏ p ∈ U.erase q, f p)
        = (r ^ k * f q) * (r ^ j * ∏ p ∈ U.erase q, f p) := by rw [pow_add]; ring
      _ ≤ (c * r ^ v q) * (C * r ^ ∑ p ∈ U.erase q, v p) := h2
      _ = c * C * r ^ (v q + ∑ p ∈ U.erase q, v p) := by rw [pow_add]; ring
  · rw [Finset.erase_eq_of_notMem hq] at hrest
    have h1 := hout hq
    have hnn : 0 ≤ r ^ j * ∏ p ∈ U, f p :=
      mul_nonneg (pow_nonneg hr0 j) (Finset.prod_nonneg hf)
    have h2 := mul_le_mul h1 hrest hnn hc
    calc r ^ (k + j) * ∏ p ∈ U, f p = r ^ k * (r ^ j * ∏ p ∈ U, f p) := by rw [pow_add]; ring
      _ ≤ c * (C * r ^ ∑ p ∈ U, v p) := h2
      _ = c * C * r ^ ∑ p ∈ U, v p := by ring

lemma padicValNat_two_prod {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat 2 (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat 2 (f x) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∏ x ∈ s, f x ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [padicValNat.mul hfa hfs, ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

end DNStep_Erdos1052_erdos_1052_R8_H2_R2_H3_R1_H2

open DNStep_Erdos1052_erdos_1052_R8_H2_R2_H3_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R8_H2_R2_H3_R1.H2 := by
  intro n hcond ha4
  obtain ⟨hn, hprod⟩ := hcond
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn0 : n ≠ 0 := by omega
  have hfa : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  rw [hfa] at ha4 ⊢
  have h2n : 2 ∣ n := by
    have hpow : 2 ^ n.factorization 2 ∣ n := Nat.ordProj_dvd n 2
    exact dvd_trans (dvd_pow_self 2 (by omega)) hpow
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hXeq : (1 + 2 ^ n.factorization 2) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n :=
    (Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem).trans hprod
  have hnprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    rw [← Nat.support_factorization]
    exact Nat.prod_factorization_pow_eq_self hn0
  have hYeq : 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p = n :=
    (Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem).trans hnprod
  -- facts about the odd primes
  have hS : ∀ p ∈ n.primeFactors.erase 2, p.Prime ∧ p ≠ 2 ∧ 1 ≤ n.factorization p := by
    intro p hp
    rw [Finset.mem_erase, Nat.mem_primeFactors] at hp
    obtain ⟨hne, hpp, hpn, -⟩ := hp
    exact ⟨hpp, hne, hpp.factorization_pos_of_dvd hn0 hpn⟩
  -- the sum of the valuations
  have hvsum : ∑ p ∈ n.primeFactors.erase 2, V n p = n.factorization 2 + 1 := by
    have hval := congrArg (padicValNat 2) hXeq
    have hne1 : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
    have hne2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
    rw [padicValNat.mul hne1 hne2, padicValNat.mul (by norm_num) hn0, padicValNat_self,
      padicValNat_two_prod (fun _ _ => by positivity), hfa] at hval
    have hodd2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
      have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      intro hdiv
      omega
    rw [padicValNat.eq_zero_of_not_dvd hodd2] at hval
    unfold V
    omega
  -- the product of the ratios
  have hFprod : ∏ p ∈ n.primeFactors.erase 2, F n p =
      (2 : ℚ) ^ (n.factorization 2 + 1) / (1 + (2 : ℚ) ^ n.factorization 2) := by
    have hbalQ : ((1 : ℚ) + 2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + (p : ℚ) ^ n.factorization p) = 2 * (n : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) hXeq
      push_cast at h
      exact h
    have hselfQ : (2 : ℚ) ^ n.factorization 2 *
        ∏ p ∈ n.primeFactors.erase 2, (p : ℚ) ^ n.factorization p = (n : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) hYeq
      push_cast at h
      exact h
    have hden_pos : (0 : ℚ) < ∏ p ∈ n.primeFactors.erase 2, (p : ℚ) ^ n.factorization p := by
      refine Finset.prod_pos fun p hp => ?_
      have := (hS p hp).1.pos
      positivity
    have hpos2 : (0 : ℚ) < 1 + (2 : ℚ) ^ n.factorization 2 := by positivity
    simp only [F]
    rw [Finset.prod_div_distrib, div_eq_div_iff hden_pos.ne' hpos2.ne']
    linear_combination hbalQ - 2 * hselfQ
  -- 1 + 2 ^ a divides the odd part
  have hdivY : 1 + 2 ^ n.factorization 2 ∣
      ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
    have hdvd : (1 + 2 ^ n.factorization 2) ∣
        2 ^ (n.factorization 2 + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p := by
      refine ⟨∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p), ?_⟩
      rw [show 2 ^ (n.factorization 2 + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p =
        2 * (2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p) by ring,
        hYeq, hXeq]
    have hnd : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
      have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
      intro h
      omega
    have hcop2 : Nat.Coprime (1 + 2 ^ n.factorization 2) 2 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd)
    exact (Nat.Coprime.pow_right (n.factorization 2 + 1) hcop2).dvd_of_dvd_mul_left hdvd
  have hdivn : 1 + 2 ^ n.factorization 2 ∣ n := by
    have h := dvd_mul_of_dvd_right hdivY (2 ^ n.factorization 2)
    rwa [hYeq] at h
  have hmemS : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + 2 ^ n.factorization 2 →
      q ∈ n.primeFactors.erase 2 := fun q hq hq2 hd =>
    Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, dvd_trans hd hdivn, hn0⟩⟩
  have hbase : ∀ U : Finset ℕ, (∀ p ∈ U, p ∈ n.primeFactors.erase 2 ∧ p ≠ 3 ∧ p ≠ 5) →
      r ^ 0 * ∏ p ∈ U, F n p ≤ 1 * r ^ ∑ p ∈ U, V n p := by
    intro U hU
    have h : ∏ p ∈ U, F n p ≤ ∏ p ∈ U, r ^ V n p :=
      Finset.prod_le_prod (fun p _ => F_nonneg n p) (fun p hp =>
        other n p (hS p (hU p hp).1).1 (hS p (hU p hp).1).2.1 (hU p hp).2.1 (hU p hp).2.2
          (hS p (hU p hp).1).2.2)
    rw [Finset.prod_pow_eq_pow_sum] at h
    simpa using h
  have hne4 : n.factorization 2 ≠ 4 := by
    intro h4
    rw [h4] at hvsum hFprod hmemS
    have h17 : 17 ∈ n.primeFactors.erase 2 := hmemS 17 (by norm_num) (by norm_num) (by norm_num)
    have s5 := peel (k := 1) (c := 6 / 5) 5 (by norm_num) (fun p _ => F_nonneg n p)
      (fun h5 => special n 5 1 1 (6 / 5)
        (hS 5 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h5))).1 (by norm_num)
        (hS 5 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h5))).2.2 (by norm_num)
        (by decide) (by norm_num [r]) (by norm_num [r]))
      (fun _ => by norm_num [r])
      (hbase ((((n.primeFactors.erase 2).erase 17).erase 3).erase 5) (fun p hp => by
        have h1 := Finset.mem_erase.mp hp
        have h2 := Finset.mem_erase.mp h1.2
        exact ⟨Finset.mem_of_mem_erase h2.2, h2.1, h1.1⟩))
    have s3 := peel (k := 2) (c := 4 / 3) 3 (by norm_num) (fun p _ => F_nonneg n p)
      (fun h3 => special n 3 2 2 (4 / 3) (hS 3 (Finset.mem_of_mem_erase h3)).1 (by norm_num)
        (hS 3 (Finset.mem_of_mem_erase h3)).2.2 (by norm_num) (by decide) (by norm_num [r])
        (by norm_num [r]))
      (fun _ => by norm_num [r]) s5
    have s17 := peel (k := 1) (c := 18 / 17) 17 (by norm_num) (fun p _ => F_nonneg n p)
      (fun h => special n 17 1 1 (18 / 17) (hS 17 h).1 (by norm_num) (hS 17 h).2.2
        (by norm_num) (by decide) (by norm_num [r]) (by norm_num [r]))
      (fun h => absurd h17 h) s3
    rw [hFprod, hvsum] at s17
    norm_num [r] at s17
  have hne5 : n.factorization 2 ≠ 5 := by
    intro h5
    rw [h5] at hvsum hFprod hmemS
    have h3 : 3 ∈ n.primeFactors.erase 2 := hmemS 3 (by norm_num) (by norm_num) (by norm_num)
    have h11 : 11 ∈ n.primeFactors.erase 2 := hmemS 11 (by norm_num) (by norm_num) (by norm_num)
    have h11' : 11 ∈ (n.primeFactors.erase 2).erase 3 := Finset.mem_erase.mpr ⟨by norm_num, h11⟩
    have s5 := peel (k := 1) (c := 6 / 5) 5 (by norm_num) (fun p _ => F_nonneg n p)
      (fun h5 => special n 5 1 1 (6 / 5)
        (hS 5 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h5))).1 (by norm_num)
        (hS 5 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h5))).2.2 (by norm_num)
        (by decide) (by norm_num [r]) (by norm_num [r]))
      (fun _ => by norm_num [r])
      (hbase ((((n.primeFactors.erase 2).erase 3).erase 11).erase 5) (fun p hp => by
        have h1 := Finset.mem_erase.mp hp
        have h2 := Finset.mem_erase.mp h1.2
        have h3' := Finset.mem_erase.mp h2.2
        exact ⟨h3'.2, h3'.1, h1.1⟩))
    have s11 := peel (k := 2) (c := 12 / 11) 11 (by norm_num) (fun p _ => F_nonneg n p)
      (fun h => special n 11 2 2 (12 / 11) (hS 11 (Finset.mem_of_mem_erase h)).1 (by norm_num)
        (hS 11 (Finset.mem_of_mem_erase h)).2.2 (by norm_num) (by decide) (by norm_num [r])
        (by norm_num [r]))
      (fun h => absurd h11' h) s5
    have s3 := peel (k := 2) (c := 4 / 3) 3 (by norm_num) (fun p _ => F_nonneg n p)
      (fun h => special n 3 2 2 (4 / 3) (hS 3 h).1 (by norm_num) (hS 3 h).2.2 (by norm_num)
        (by decide) (by norm_num [r]) (by norm_num [r]))
      (fun h => absurd h3 h) s11
    rw [hFprod, hvsum] at s3
    norm_num [r] at s3
  refine ⟨by omega, ?_⟩
  have hdiv : n / 2 ^ n.factorization 2 =
      ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p :=
    Nat.div_eq_of_eq_mul_right (by positivity) hYeq.symm
  rw [hdiv, show 2 ^ n.factorization 2 + 1 = 1 + 2 ^ n.factorization 2 by ring]
  exact hdivY
