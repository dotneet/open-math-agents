import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R2_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R6.H2.R2.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R6.H2.R2.H2.R2.H2.R1
-- Credit: @dotneet
-- H2 := ∀ K : ℕ, ∃ A : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) → n.primeFactors.card ≤ K →     padicValNat 2 n ≤ A

/-!
For fixed `k`, `N` and `D > 0` the equation `D * ∏ (1 + x) = N * ∏ x` has only finitely many
solutions in multisets of `k` positive integers: all entries are bounded.

Induction on `k`. Let `m` be the least entry. Every factor `(1 + x) / x` is at most `(1 + m) / m`,
which gives `m * ∏ (1 + x) + ∏ x ≤ (m + 2 ^ k) * ∏ x`. With `N > D` this bounds `m` by
`D * 2 ^ k` (and `N ≤ D` is impossible for a nonempty multiset). Removing `m` leaves the same
kind of equation with `N * m` and `D * (1 + m)`, and there are finitely many `m`.

Applied to the prime powers of `n` with `N = 2`, `D = 1`, this bounds `2 ^ v_2(n)`.
-/

namespace DNStep_Erdos1052_erdos_1052_R6_H2_R2_H2_R2_H2_R1_H2

lemma prod_le_prod_succ (R : Multiset ℕ) : R.prod ≤ (R.map (fun x => 1 + x)).prod := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons y R ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
    exact Nat.mul_le_mul (by omega) ih

lemma prod_pos' (R : Multiset ℕ) (h : ∀ x ∈ R, 0 < x) : 0 < R.prod := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons y R ih =>
    rw [Multiset.prod_cons]
    exact Nat.mul_pos (h y (Multiset.mem_cons_self y R))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

lemma aux (m T y : ℕ) (hm : 1 ≤ m) (hT : 1 ≤ T) (hy : m ≤ y) : m + T ≤ T * y + 1 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hT
  nlinarith [Nat.mul_le_mul_left (1 + t) hy, Nat.zero_le (t * s)]

lemma key (R : Multiset ℕ) (m : ℕ) (hm : 1 ≤ m) (h : ∀ x ∈ R, m ≤ x) :
    m * (R.map (fun x => 1 + x)).prod + R.prod ≤ (m + 2 ^ R.card) * R.prod := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons y R ih =>
    have hy : m ≤ y := h y (Multiset.mem_cons_self y R)
    have ih' := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    have hT1 : 1 ≤ 2 ^ R.card := Nat.one_le_two_pow
    generalize (R.map (fun x => 1 + x)).prod = P1 at ih' ⊢
    generalize R.prod = P0 at ih' ⊢
    generalize 2 ^ R.card = T at ih' hT1 ⊢
    have h1 : m + T ≤ T * y + 1 := aux m T y hm hT1 hy
    have h2 : (1 + y) * (m * P1 + P0) ≤ (1 + y) * ((m + T) * P0) := Nat.mul_le_mul_left _ ih'
    have h3 : (m + T) * P0 ≤ (T * y + 1) * P0 := Nat.mul_le_mul_right _ h1
    nlinarith [h2, h3]

theorem bound : ∀ k : ℕ, ∀ N D : ℕ, 0 < D → ∃ B : ℕ, ∀ xs : Multiset ℕ, xs.card = k →
    (∀ x ∈ xs, 0 < x) → D * (xs.map (fun x => 1 + x)).prod = N * xs.prod →
    ∀ x ∈ xs, x ≤ B := by
  intro k
  induction k with
  | zero =>
    intro N D _
    refine ⟨0, fun xs hc _ _ x hx => ?_⟩
    rw [Multiset.card_eq_zero] at hc
    subst hc
    simp at hx
  | succ k ih =>
    intro N D hD
    choose f hf using fun m : ℕ => ih (N * m) (D * (1 + m)) (Nat.mul_pos hD (by omega))
    refine ⟨D * 2 ^ (k + 1) + ∑ m ∈ Finset.range (D * 2 ^ (k + 1) + 1), f m, ?_⟩
    intro xs hc hpos heq x hx
    -- the least entry
    have hne : xs.toFinset.Nonempty := ⟨x, Multiset.mem_toFinset.mpr hx⟩
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image xs.toFinset id hne
    rw [Multiset.mem_toFinset] at hm
    have hmin' : ∀ y ∈ xs, m ≤ y := fun y hy => hmin y (Multiset.mem_toFinset.mpr hy)
    have hm1 : 1 ≤ m := hpos m hm
    obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hm
    have hcR : R.card = k := by
      rw [Multiset.card_cons] at hc
      omega
    have hposR : ∀ y ∈ R, 0 < y := fun y hy => hpos y (Multiset.mem_cons_of_mem hy)
    have hR0 : 0 < R.prod := prod_pos' R hposR
    have hR : R.prod ≤ (R.map (fun x => 1 + x)).prod := prod_le_prod_succ R
    have hk := key (m ::ₘ R) m hm1 hmin'
    rw [Multiset.card_cons, hcR] at hk
    simp only [Multiset.map_cons, Multiset.prod_cons] at heq hk
    have heqR : D * (1 + m) * (R.map (fun x => 1 + x)).prod = N * m * R.prod := by
      rw [Nat.mul_assoc, Nat.mul_assoc]
      exact heq
    have hRbound := hf m R hcR hposR heqR
    generalize (R.map (fun x => 1 + x)).prod = R1 at heq hk hR
    generalize R.prod = R0 at heq hk hR hR0
    generalize 2 ^ (k + 1) = T at hk ⊢
    -- N ≤ D is impossible
    have hND : D + 1 ≤ N := by
      by_contra hlt
      have hle : N ≤ D := by omega
      have h1 : m * R0 < (1 + m) * R1 := by nlinarith
      have h2 : N * (m * R0) ≤ D * (m * R0) := Nat.mul_le_mul_right _ hle
      have h3 : D * (m * R0) < D * ((1 + m) * R1) := mul_lt_mul_of_pos_left h1 hD
      linarith
    -- the least entry is bounded
    have hmB : m ≤ D * T := by
      have e : m * (D * ((1 + m) * R1)) = m * (N * (m * R0)) := by rw [heq]
      have hP0 : 0 < m * R0 := Nat.mul_pos hm1 hR0
      have h4 : (m * N + D) * (m * R0) ≤ (D * m + D * T) * (m * R0) := by
        nlinarith [Nat.mul_le_mul_left D hk, e]
      have h5 : m * N + D ≤ D * m + D * T := Nat.le_of_mul_le_mul_right h4 hP0
      have h6 : m * (D + 1) ≤ m * N := Nat.mul_le_mul_left m hND
      nlinarith [h5, h6]
    rw [Multiset.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_trans hmB (Nat.le_add_right _ _)
    · have h7 : f m ≤ ∑ i ∈ Finset.range (D * T + 1), f i :=
        Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      have h8 := hRbound x hx
      omega

end DNStep_Erdos1052_erdos_1052_R6_H2_R2_H2_R2_H2_R1_H2

open DNStep_Erdos1052_erdos_1052_R6_H2_R2_H2_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R2_H2_R2_H2_R1.H2 := by
  intro K
  choose B hB using fun k : ℕ => bound k 2 1 (by norm_num)
  refine ⟨∑ k ∈ Finset.range (K + 1), B k, ?_⟩
  intro n hcond hcard
  obtain ⟨hn, hprod⟩ := hcond
  have hn0 : n ≠ 0 := by omega
  have hfa : padicValNat 2 n = n.factorization 2 := (Nat.factorization_def n Nat.prime_two).symm
  rw [hfa]
  by_cases h2 : 2 ∈ n.primeFactors
  · have hnprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hn0
    have hmem : 2 ^ n.factorization 2 ∈
        n.primeFactors.val.map (fun p => p ^ n.factorization p) :=
      Multiset.mem_map_of_mem (fun p => p ^ n.factorization p) h2
    have hc : (n.primeFactors.val.map (fun p => p ^ n.factorization p)).card =
        n.primeFactors.card := by
      rw [Multiset.card_map]
      rfl
    have hpos : ∀ x ∈ n.primeFactors.val.map (fun p => p ^ n.factorization p), 0 < x := by
      intro x hx
      rw [Multiset.mem_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact pow_pos (Nat.pos_of_mem_primeFactors hp) _
    have heq : 1 * ((n.primeFactors.val.map (fun p => p ^ n.factorization p)).map
        (fun x => 1 + x)).prod =
        2 * (n.primeFactors.val.map (fun p => p ^ n.factorization p)).prod := by
      rw [Multiset.map_map, one_mul]
      have e1 : (n.primeFactors.val.map
          ((fun x => 1 + x) ∘ fun p => p ^ n.factorization p)).prod =
          ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := rfl
      have e2 : (n.primeFactors.val.map (fun p => p ^ n.factorization p)).prod =
          ∏ p ∈ n.primeFactors, p ^ n.factorization p := rfl
      rw [e1, e2, hprod, hnprod]
    have hle := hB n.primeFactors.card _ hc hpos heq _ hmem
    have h1 : n.factorization 2 < 2 ^ n.factorization 2 := Nat.lt_two_pow_self
    have h3 : B n.primeFactors.card ≤ ∑ k ∈ Finset.range (K + 1), B k :=
      Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    omega
  · have h0 : n.factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd
      exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hdvd, hn0⟩)
    omega
