import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R3
import Mathlib

/-!
# Two-round generation with exponent 3/8

Each candidate line through a fixed point is recovered if its set of at
most eight witness anchors is sampled. One shared anchor gives O(√n)
overlapping candidates. Five shared anchors place one endpoint on a line
determined by two of eight fixed anchors, leaving at most 256 candidates.
A second-moment estimate at sampling probability proportional to n^(-1/8)
recovers a positive fraction of the quadratically many original lines from
O(n^(3/8)) anchors.

Finite Bernoulli weighting follows @SlipstreamAI and @johnlong-dev, as
documented beside the lemmas. Sampling local recovery sets is also a
classical argument in locally correctable codes.
-/

/- Finite Bernoulli weights, independence, and numerical indicator lemmas below are from
@SlipstreamAI, via @johnlong-dev in proofs/Erdos101.erdos_101.R19.H2.R1.H2.lean (commit bb8e428754).
The full-anchor estimate and two-parameter sampling theorem extend that calculation. -/
namespace GenSample
open Finset
open scoped Classical BigOperators

def bWeight {α : Type*} (q : ℝ) (U B : Finset α) : ℝ :=
  q ^ B.card * (1 - q) ^ (U.card - B.card)

lemma bWeight_nonneg {α : Type*} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (U B : Finset α) :
    0 ≤ bWeight q U B := by
  unfold bWeight
  have h1 : 0 ≤ 1 - q := by linarith
  positivity

lemma sum_bWeight {α : Type*} [DecidableEq α] (q : ℝ) (U : Finset α) :
    ∑ B ∈ U.powerset, bWeight q U B = 1 := by
  induction U using Finset.induction_on with
  | empty =>
    simp [bWeight]
  | @insert a U ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ B ∈ U.powerset, bWeight q (insert a U) B =
          (1 - q) * ∑ B ∈ U.powerset, bWeight q U B := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro B hB
        have hBU : B.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hB)
        unfold bWeight
        rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hBU, pow_succ]
        ring
      have h2 : ∑ B ∈ U.powerset.image (insert a), bWeight q (insert a U) B =
          q * ∑ B ∈ U.powerset, bWeight q U B := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro B hB
          have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
          unfold bWeight
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haB,
              Nat.succ_sub_succ, pow_succ]
          ring
        · intro B₁ hB₁ B₂ hB₂ hEq
          have ha1 : a ∉ B₁ := fun h => ha (Finset.mem_powerset.mp hB₁ h)
          have ha2 : a ∉ B₂ := fun h => ha (Finset.mem_powerset.mp hB₂ h)
          have := congrArg (fun X => X.erase a) hEq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro B hB1 hB2
      obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hB2
      exact ha (Finset.mem_powerset.mp hB1 (Finset.mem_insert_self a C))

lemma sum_bWeight_card {α : Type*} [DecidableEq α] (q : ℝ) (U : Finset α) :
    ∑ B ∈ U.powerset, bWeight q U B * (B.card : ℝ) = q * (U.card : ℝ) := by
  induction U using Finset.induction_on with
  | empty =>
    simp [bWeight]
  | @insert a U ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ B ∈ U.powerset, bWeight q (insert a U) B * (B.card : ℝ) =
          (1 - q) * ∑ B ∈ U.powerset, bWeight q U B * (B.card : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro B hB
        have hBU : B.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hB)
        unfold bWeight
        rw [Finset.card_insert_of_notMem ha, Nat.succ_sub hBU, pow_succ]
        ring
      have h2 : ∑ B ∈ U.powerset.image (insert a), bWeight q (insert a U) B * (B.card : ℝ) =
          q * (∑ B ∈ U.powerset, bWeight q U B * (B.card : ℝ) +
               ∑ B ∈ U.powerset, bWeight q U B) := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_add_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro B hB
          have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
          unfold bWeight
          rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haB,
              Nat.succ_sub_succ, pow_succ, Nat.cast_add, Nat.cast_one]
          ring
        · intro B₁ hB₁ B₂ hB₂ hEq
          have ha1 : a ∉ B₁ := fun h => ha (Finset.mem_powerset.mp hB₁ h)
          have ha2 : a ∉ B₂ := fun h => ha (Finset.mem_powerset.mp hB₂ h)
          have := congrArg (fun X => X.erase a) hEq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih, sum_bWeight, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      ring
    · rw [Finset.disjoint_left]
      intro B hB1 hB2
      obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hB2
      exact ha (Finset.mem_powerset.mp hB1 (Finset.mem_insert_self a C))

lemma sum_bWeight_mul_disjoint {α : Type*} [DecidableEq α] (q : ℝ) {A C : Finset α} (hAC : Disjoint A C)
    (f g : Finset α → ℝ) :
    ∑ B ∈ (A ∪ C).powerset, bWeight q (A ∪ C) B * (f (B ∩ A) * g (B ∩ C)) =
      (∑ B₁ ∈ A.powerset, bWeight q A B₁ * f B₁) *
      (∑ B₂ ∈ C.powerset, bWeight q C B₂ * g B₂) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : Finset α × Finset α => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · rintro ⟨B₁, B₂⟩ hp
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    rw [Finset.mem_powerset]
    exact Finset.union_subset_union hp.1 hp.2
  · rintro ⟨B₁, B₂⟩ hp ⟨D₁, D₂⟩ hq hEq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp hq
    dsimp only at hEq
    have h1 : B₁ = D₁ := by
      have := congrArg (fun X => X ∩ A) hEq
      have hB2A : B₂ ∩ A = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hAC.symm.mono_left hp.2)
      have hD2A : D₂ ∩ A = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hAC.symm.mono_left hq.2)
      simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1,
             Finset.inter_eq_left.mpr hq.1, hB2A, hD2A] using this
    have h2 : B₂ = D₂ := by
      have := congrArg (fun X => X ∩ C) hEq
      have hB1C : B₁ ∩ C = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hAC.mono_left hp.1)
      have hD1C : D₁ ∩ C = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hAC.mono_left hq.1)
      simpa [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.2,
             Finset.inter_eq_left.mpr hq.2, hB1C, hD1C] using this
    exact Prod.ext h1 h2
  · intro B hB
    rw [Finset.mem_coe, Finset.mem_powerset] at hB
    refine ⟨(B ∩ A, B ∩ C), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
    · dsimp only
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hB]
  · rintro ⟨B₁, B₂⟩ hp
    rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hp
    dsimp only
    have hdisj : Disjoint B₁ B₂ := hAC.mono hp.1 hp.2
    have hB1A : (B₁ ∪ B₂) ∩ A = B₁ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1,
          Finset.disjoint_iff_inter_eq_empty.mp (hAC.symm.mono_left hp.2), Finset.union_empty]
    have hB2C : (B₁ ∪ B₂) ∩ C = B₂ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.2,
          Finset.disjoint_iff_inter_eq_empty.mp (hAC.mono_left hp.1), Finset.empty_union]
    have hc1 : B₁.card ≤ A.card := Finset.card_le_card hp.1
    have hc2 : B₂.card ≤ C.card := Finset.card_le_card hp.2
    have hsub_card : (A ∪ C).card - (B₁ ∪ B₂).card =
        (A.card - B₁.card) + (C.card - B₂.card) := by
      rw [Finset.card_union_of_disjoint hAC, Finset.card_union_of_disjoint hdisj]
      omega
    rw [hB1A, hB2C]
    unfold bWeight
    rw [hsub_card, Finset.card_union_of_disjoint hdisj, pow_add, pow_add]
    ring

lemma sum_bWeight_prod_disjoint {α ι : Type*} [DecidableEq α] [DecidableEq ι] (q : ℝ) (U : Finset α)
    (F : Finset ι) (A : ι → Finset α) (h : ι → Finset α → ℝ)
    (hsub : ∀ i ∈ F, A i ⊆ U)
    (hpw : (F : Set ι).PairwiseDisjoint A) :
    ∑ B ∈ U.powerset, bWeight q U B * ∏ i ∈ F, h i (B ∩ A i) =
      ∏ i ∈ F, (∑ C ∈ (A i).powerset, bWeight q (A i) C * h i C) := by
  induction F using Finset.induction_on generalizing U with
  | empty =>
    simp [sum_bWeight]
  | @insert i F hi ih =>
    have hAiU : A i ⊆ U := hsub i (Finset.mem_insert_self i F)
    have hsplit : A i ∪ (U \ A i) = U := Finset.union_sdiff_of_subset hAiU
    have hdisj : Disjoint (A i) (U \ A i) := Finset.disjoint_sdiff
    have hsub' : ∀ j ∈ F, A j ⊆ U \ A i := by
      intro j hj
      rw [Finset.subset_sdiff]
      refine ⟨hsub j (Finset.mem_insert_of_mem hj), ?_⟩
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      exact hpw (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj))
        (Finset.mem_coe.mpr (Finset.mem_insert_self i F)) hne
    have hpw' : (F : Set ι).PairwiseDisjoint A :=
      hpw.subset (Finset.coe_subset.mpr (Finset.subset_insert i F))
    have hrewrite :
        ∑ B ∈ U.powerset, bWeight q U B * ∏ j ∈ insert i F, h j (B ∩ A j) =
        ∑ B ∈ (A i ∪ (U \ A i)).powerset,
          bWeight q (A i ∪ (U \ A i)) B *
            (h i (B ∩ A i) * ∏ j ∈ F, h j ((B ∩ (U \ A i)) ∩ A j)) := by
      rw [hsplit]
      apply Finset.sum_congr rfl
      intro B _
      rw [Finset.prod_insert hi]
      congr 2
      apply Finset.prod_congr rfl
      intro j hj
      have hinter : (B ∩ (U \ A i)) ∩ A j = B ∩ A j := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (hsub' j hj)]
      rw [hinter]
    rw [hrewrite, sum_bWeight_mul_disjoint q hdisj (h i)
          (fun C => ∏ j ∈ F, h j (C ∩ A j)),
        ih (U \ A i) hsub' hpw', Finset.prod_insert hi]

end GenSample

open Finset
namespace GenRow

theorem row {β γ} [DecidableEq β] [DecidableEq γ] (J : Finset γ) (W : γ → Finset β)
    (r H L : ℕ) (hr : 1 ≤ r) (wid : ∀ i ∈ J, (W i).card ≤ 8)
    (hw : ∀ i ∈ J, (J.filter (fun j => 0 < (W i ∩ W j).card)).card ≤ H)
    (hs : ∀ i ∈ J, (J.filter (fun j => 5 ≤ (W i ∩ W j).card)).card ≤ L) :
    (∑ i ∈ J, ∑ j ∈ J, (r:ℝ)^(W i ∩ W j).card) ≤
      (J.card:ℝ)^2 + (J.card:ℝ) * ((H:ℝ)*(r:ℝ)^4 + (L:ℝ)*(r:ℝ)^8) := by
  classical
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have each (i) (hi : i∈J) : (∑ j ∈ J, (r:ℝ)^(W i ∩ W j).card) ≤
      J.card + ((H:ℝ)*(r:ℝ)^4 + (L:ℝ)*(r:ℝ)^8) := by
    let t (j : γ) := (W i ∩ W j).card
    have major (j : γ) : (r:ℝ)^(t j) ≤
        1 + (if 0 < t j then (r:ℝ)^4 else 0) + (if 5 ≤ t j then (r:ℝ)^8 else 0) := by
      by_cases h5 : 5≤t j
      · have h8 : t j ≤ 8 := (card_le_card inter_subset_left).trans (wid i hi)
        have hle := pow_le_pow_right₀ hr' h8
        have hz : 0<t j := by omega
        simp only [if_pos hz, if_pos h5]
        linarith [show 0 ≤ (r:ℝ)^4 by positivity]
      · by_cases hz : 0<t j
        · simp only [if_pos hz,if_neg h5,add_zero]
          linarith [pow_le_pow_right₀ hr' (show t j ≤ 4 by omega)]
        · simp [show t j = 0 by omega]
    calc
      _ ≤ ∑ j∈J, (1 + (if 0 < t j then (r:ℝ)^4 else 0) + (if 5 ≤ t j then (r:ℝ)^8 else 0)) :=
        sum_le_sum fun j _ => major j
      _ = J.card + ((J.filter (fun j => 0 < t j)).card:ℝ)*(r:ℝ)^4 +
          ((J.filter (fun j => 5 ≤ t j)).card:ℝ)*(r:ℝ)^8 := by
        simp only [sum_add_distrib, ←sum_filter, sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (show ((J.filter (fun j => 0<t j)).card:ℝ)≤ H by exact_mod_cast hw i hi)
            (show 0 ≤ (r:ℝ)^4 by positivity)
        have s := mul_le_mul_of_nonneg_right (show ((J.filter (fun j => 5≤t j)).card:ℝ)≤ L by exact_mod_cast hs i hi)
            (show 0 ≤ (r:ℝ)^8 by positivity)
        linarith
  calc
    _ ≤ ∑ _i∈J, ((J.card:ℝ) + ((H:ℝ)*(r:ℝ)^4 + (L:ℝ)*(r:ℝ)^8)) :=
      sum_le_sum fun i hi => each i hi
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring
end GenRow

open Finset
open scoped Classical BigOperators

namespace GenMoment

private lemma full {β : Type*} [DecidableEq β] (q : ℝ) (B A : Finset β) (hs : A ⊆ B) :
    (∑ S ∈ B.powerset, GenSample.bWeight q B S * (if A ⊆ S then (1:ℝ) else 0)) = q^A.card := by
  have pair : (({()} : Finset Unit) : Set Unit).PairwiseDisjoint (fun _ => A) := by simp
  have h := GenSample.sum_bWeight_prod_disjoint q B ({()} : Finset Unit) (fun _ => A)
    (fun _ C => if C = A then (1:ℝ) else 0) (by simpa) pair
  simpa [Finset.inter_eq_right, GenSample.bWeight, mul_ite] using h

private def score {β : Type*} [DecidableEq β] (r : ℕ) (A S : Finset β) : ℝ :=
  if A ⊆ S then (r:ℝ)^A.card else 0

private lemma mean {β : Type*} [DecidableEq β] (r : ℕ) (hr : 1 ≤ r) (B A : Finset β)
    (hA : A ⊆ B) :
    (∑ S ∈ B.powerset, GenSample.bWeight (1/(r:ℝ)) B S * score r A S) = 1 := by
  have rp : (r:ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  calc
    _ = (∑ S ∈ B.powerset, GenSample.bWeight (1/(r:ℝ)) B S * (if A ⊆ S then (1:ℝ) else 0)) * (r:ℝ)^A.card := by
      rw [sum_mul]; apply sum_congr rfl; intro S _; by_cases h : A ⊆ S <;> simp [score,h]
    _ = _ := by rw [full _ _ _ hA, ← mul_pow]; simp [rp]

private lemma cross {β : Type*} [DecidableEq β] (r : ℕ) (hr : 1 ≤ r) (B A C : Finset β)
    (hA : A ⊆ B) (hC : C ⊆ B) :
    (∑ S ∈ B.powerset, GenSample.bWeight (1/(r:ℝ)) B S * (score r A S * score r C S)) =
      (r:ℝ)^(A ∩ C).card := by
  have rp : (r:ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  calc
    _ = (∑ S ∈ B.powerset, GenSample.bWeight (1/(r:ℝ)) B S * (if A ∪ C ⊆ S then (1:ℝ) else 0)) * (r:ℝ)^(A.card+C.card) := by
      rw [sum_mul]; apply sum_congr rfl; intro S _
      by_cases a : A ⊆ S <;> by_cases c : C ⊆ S <;> simp [score,a,c,union_subset_iff,pow_add]
    _ = _ := by
      rw [full _ _ _ (union_subset hA hC), ← card_union_add_card_inter A C, pow_add, ← mul_assoc, ← mul_pow]
      simp [rp]

private lemma moments {β γ : Type*} [DecidableEq β] [DecidableEq γ] (B : Finset β) (J : Finset γ)
    (W : γ → Finset β) (r : ℕ) (hr : 1 ≤ r) (hsub : ∀ i ∈ J, W i ⊆ B) :
    (∑ S ∈ B.powerset, GenSample.bWeight (1/(r:ℝ)) B S * ∑ i ∈ J, score r (W i) S) = J.card ∧
    (∑ S ∈ B.powerset, GenSample.bWeight (1/(r:ℝ)) B S * (∑ i ∈ J, score r (W i) S)^2) =
      ∑ i ∈ J, ∑ j ∈ J, (r:ℝ)^(W i ∩ W j).card := by
  let w := GenSample.bWeight (1/(r:ℝ)) B
  constructor
  · simp_rw [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ _i ∈ J, (1:ℝ) := sum_congr rfl (fun i hi => mean _ hr _ _ (hsub i hi))
      _ = _ := by simp
  · change (∑ S ∈ B.powerset, w S * (∑ i ∈ J, score r (W i) S)^2) = _
    simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro i hi
    rw [sum_comm]
    exact sum_congr rfl (fun j hj => cross r hr B (W i) (W j) (hsub i hi) (hsub j hj))

private lemma score_low {β γ : Type*} [DecidableEq β] [DecidableEq γ] (r : ℕ) (hr : 1 ≤ r)
    (J : Finset γ) (W : γ → Finset β) (S : Finset β) (hwidth : ∀ i ∈ J, (W i).card ≤ 8)
    (h : (J.filter (fun i => W i ⊆ S)).card < 2) :
    (∑ i ∈ J, score r (W i) S) ≤ (r:ℝ)^8 := by
  calc
    _ ≤ ∑ i ∈ J, (if W i ⊆ S then (r:ℝ)^8 else 0) := by
      refine sum_le_sum (fun i hi => ?_)
      by_cases hs : W i ⊆ S
      · simp only [score,if_pos hs]; exact pow_le_pow_right₀ (by exact_mod_cast hr) (hwidth i hi)
      · simp [score,hs]
    _ = ((J.filter (fun i => W i ⊆ S)).card:ℝ)*(r:ℝ)^8 := by simp [Finset.sum_ite]
    _ ≤ _ := by
      have hc : ((J.filter (fun i => W i ⊆ S)).card:ℝ) ≤ 1 := by exact_mod_cast (by omega : (J.filter (fun i => W i ⊆ S)).card ≤ 1)
      simpa using mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (r:ℝ)^8)

private lemma tail {η : Type*} (P : Finset η) (w y : η → ℝ) (bad : η → Prop) [DecidablePred bad]
    (m d k : ℝ) (hm : 0 < m) (_hd : 0 ≤ d) (hk : 0 < k) (scale : 32*k*d ≤ m)
    (hw : ∀ S ∈ P, 0 ≤ w S) (one : ∑ S ∈ P, w S = 1)
    (meanY : ∑ S ∈ P, w S*y S = m)
    (meanYY : (∑ S ∈ P, w S*(y S)^2) ≤ m^2+m*d)
    (low : ∀ S ∈ P, bad S → 2*y S ≤ m) :
    (∑ S ∈ P, w S*(if bad S then (1:ℝ) else 0)) ≤ 1/(8*k) := by
  have variance : (∑ S ∈ P, w S*(y S-m)^2) ≤ m*d := by
    calc
      _ = (∑ S ∈ P, w S*(y S)^2) - (∑ S ∈ P, w S*y S)*(2*m) + (∑ S ∈ P, w S)*m^2 := by
        simp only [sum_mul,← sum_add_distrib,← sum_sub_distrib]
        exact sum_congr rfl fun S _ => by ring
      _ ≤ _ := by rw [meanY,one]; linarith
  have cheb : m^2 * (∑ S ∈ P, w S*(if bad S then (1:ℝ) else 0)) ≤ 4 * (∑ S ∈ P, w S*(y S-m)^2) := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum; intro S hS
    by_cases b : bad S
    · rw [if_pos b,mul_one]
      have hsq := (sq_le_sq₀ hm.le (show 0 ≤ 2*(m-y S) by linarith [low S hS b])).2 (show m ≤ 2*(m-y S) by linarith [low S hS b])
      nlinarith only [mul_le_mul_of_nonneg_right hsq (hw S hS)]
    · simp only [if_neg b,mul_zero]; have := hw S hS; positivity
  have upper := cheb.trans (mul_le_mul_of_nonneg_left variance (by norm_num))
  rw [le_div_iff₀ (by positivity : 0 < 8*k)]
  apply (mul_le_mul_iff_right₀ (show 0 < m^2 by positivity)).mp
  have h1 := mul_le_mul_of_nonneg_right upper (show 0 ≤ 8*k by positivity)
  have h2 := mul_le_mul_of_nonneg_left scale hm.le
  nlinarith only [h1,h2]

/-- A second-moment bound for full witnesses whose intersections have two possible size bounds. -/
theorem pointwise {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (B : Finset β) (J : Finset γ) (W : γ → Finset β) (r k H L : ℕ)
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hsub : ∀ i ∈ J, W i ⊆ B)
    (hwidth : ∀ i ∈ J, (W i).card ≤ 8)
    (hweak : ∀ i ∈ J, (J.filter (fun j => 0 < (W i ∩ W j).card)).card ≤ H)
    (hstrong : ∀ i ∈ J, (J.filter (fun j => 5 ≤ (W i ∩ W j).card)).card ≤ L)
    (hd : 32*k*(H*r^4 + (L+1)*r^8) ≤ J.card) :
    (∑ S ∈ B.powerset, GenSample.bWeight (1/(r:ℝ)) B S *
      (if (J.filter (fun i => W i ⊆ S)).card < 2 then (1:ℝ) else 0)) ≤ 1/(8*(k:ℝ)) := by
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hrr : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hkp : (0:ℝ) < k := by linarith
  have hrp : (0:ℝ) < r := by linarith
  let d := (H:ℝ)*(r:ℝ)^4 + ((L:ℝ)+1)*(r:ℝ)^8
  have cap : (r:ℝ)^8 ≤ d := by dsimp [d]; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) H) (by positivity : 0 ≤ (r:ℝ)^4), mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) (by positivity : 0 ≤ (r:ℝ)^8)]
  have dp : 0 < d := (pow_pos hrp 8).trans_le cap
  have scale : 32*(k:ℝ)*d ≤ J.card := by dsimp [d]; exact_mod_cast hd
  have hm : (0:ℝ) < J.card := (show 0 < 32*(k:ℝ)*d by positivity).trans_le scale
  have hq0 : 0 ≤ 1/(r:ℝ) := by positivity
  have hq1 : 1/(r:ℝ) ≤ 1 := (div_le_one hrp).2 hrr
  obtain ⟨my,m2⟩ := moments B J W r hr hsub
  refine tail B.powerset (GenSample.bWeight (1/(r:ℝ)) B) (fun S => ∑ i ∈ J, score r (W i) S)
    (fun S => (J.filter (fun i => W i ⊆ S)).card < 2) J.card d k hm dp.le hkp scale
    (fun S _ => GenSample.bWeight_nonneg hq0 hq1 B S) (GenSample.sum_bWeight _ _) my ?_ ?_
  · simp only [m2]
    apply (GenRow.row J W r H L hr hwidth hweak hstrong).trans
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ hm.le
    dsimp [d]; have h8 := (pow_pos hrp 8).le; linarith only [show (L:ℝ)*(r:ℝ)^8 ≤ ((L:ℝ)+1)*(r:ℝ)^8 by nlinarith]
  · intro S _ small
    have h := (score_low r hr J W S hwidth small).trans cap
    nlinarith only [h, scale, mul_le_mul_of_nonneg_right hkr dp.le, dp.le]

end GenMoment

namespace GenMoment
open GenSample Finset
open scoped Classical BigOperators

theorem choose_of_miss {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (X : Finset α) (B : Finset β) (J : α → Finset γ) (W : α → γ → Finset β)
    (r k : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hmiss' : ∀ x∈X, (∑ S ∈ B.powerset, bWeight (1/(r:ℝ)) B S *
      (if ((J x).filter (fun j => W x j ⊆ S)).card < 2 then (1:ℝ) else 0)) ≤ 1/(8*k)) :
    ∃ S ⊆ B, r*S.card ≤ 4*B.card ∧
      k*(X.filter (fun x => (((J x).filter (fun j => W x j ⊆ S)).card < 2))).card ≤ X.card := by
  classical
  by_cases hx : X = ∅
  · subst X; exact ⟨∅, empty_subset _, by simp, by simp⟩
  by_cases hb : B = ∅
  · subst B
    refine ⟨∅, Subset.rfl, by simp, ?_⟩
    have hnone : (X.filter fun x => ((J x).filter fun j => W x j ⊆ ∅).card < 2) = ∅ := by
      refine filter_eq_empty_iff.mpr fun x hx bad => ?_
      have hh := hmiss' x hx
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      rw [powerset_empty, sum_singleton, if_pos bad] at hh
      have weight : bWeight (1/(r:ℝ)) (∅ : Finset β) ∅ = 1 := by simp [bWeight]
      rw [weight,one_mul] at hh
      have hn : 0 < (8:ℝ)*k := by positivity
      have hc := (le_div_iff₀ hn).mp hh
      linarith
    rw [hnone]; simp
  have hX : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hx)
  have hB : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hb)
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hrp : (0:ℝ) < r := by linarith
  have hkp : (0:ℝ) < k := by linarith
  let q : ℝ := 1/r
  have hq : 0 < q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by dsimp [q]; exact (div_le_one hrp).mpr hr1
  let lost (S : Finset β) := X.filter fun x => ((J x).filter fun j => W x j ⊆ S).card < 2
  let w := bWeight q B
  have hmiss (x : α) (h : x ∈ X) :
      (∑ S ∈ B.powerset, w S * (if ((J x).filter fun j => W x j ⊆ S).card < 2 then (1:ℝ) else 0)) ≤ 1/(8*k) := by
    exact hmiss' x h
  have hsum : (∑ S ∈ B.powerset, w S * ((lost S).card : ℝ)) ≤ (X.card:ℝ) * (1/(8*k)) := by
    calc
      _ = ∑ S ∈ B.powerset, ∑ x ∈ X, w S * (if ((J x).filter fun j => W x j ⊆ S).card < 2 then (1:ℝ) else 0) := by
        apply sum_congr rfl
        intro S _
        rw [← mul_sum]
        simp [lost, Finset.sum_boole]
      _ = _ := Finset.sum_comm
      _ ≤ ∑ _x ∈ X, (1:ℝ)/(8*k) := sum_le_sum hmiss
      _ = _ := by simp
  let s := 4*q*(B.card:ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  let cost (S : Finset β) := (S.card:ℝ)/s + (k:ℝ)*((lost S).card:ℝ)/X.card
  have hsplit : (∑ S ∈ B.powerset, w S * cost S) =
      (∑ S ∈ B.powerset, w S * (S.card:ℝ))/s +
      ((k:ℝ)*(∑ S ∈ B.powerset, w S * ((lost S).card:ℝ)))/X.card := by
    simp only [cost, mul_add, sum_add_distrib]
    congr 1
    · rw [sum_div]; exact sum_congr rfl fun _ _ => by ring
    · rw [mul_sum, sum_div]; exact sum_congr rfl fun _ _ => by ring
  have htotal : (∑ S ∈ B.powerset, w S * cost S) < ∑ S ∈ B.powerset, w S * 1 := by
    have hsize : (∑ S ∈ B.powerset, w S * (S.card:ℝ)) = q*(B.card:ℝ) := sum_bWeight_card q B
    have hfirst : q*(B.card:ℝ)/s = 1/4 := by rw [div_eq_iff hs.ne']; dsimp [s]; ring
    have hsecond : ((k:ℝ)*(∑ S ∈ B.powerset, w S * ((lost S).card:ℝ)))/X.card ≤ 1/8 := by
      rw [div_le_iff₀ hX]
      apply (mul_le_mul_of_nonneg_left hsum hkp.le).trans
      field_simp
      ring_nf
      norm_num
    rw [hsplit, hsize, hfirst]
    simp only [mul_one, w, sum_bWeight]
    linarith
  obtain ⟨S,hS,hc⟩ := Finset.exists_lt_of_sum_lt htotal
  have hp : 0 < w S := lt_of_le_of_ne (bWeight_nonneg hq.le hq1 B S) (by intro e; rw [← e] at hc; linarith)
  have hcost : cost S < 1 := (mul_lt_mul_iff_right₀ hp).mp hc
  have hsmall : (S.card:ℝ)/s ≤ cost S := le_add_of_nonneg_right (by positivity)
  have hfew : (k:ℝ)*((lost S).card:ℝ)/X.card ≤ cost S := le_add_of_nonneg_left (by positivity)
  refine ⟨S,mem_powerset.mp hS,?_,?_⟩
  · have hle := (div_le_iff₀ hs).mp (hsmall.trans hcost.le)
    dsimp [s,q] at hle
    field_simp at hle
    exact_mod_cast (show (r:ℝ)*S.card ≤ 4*B.card by linarith)
  · have hle := (div_le_iff₀ hX).mp (hfew.trans hcost.le)
    rw [one_mul] at hle
    exact_mod_cast hle


end GenMoment

namespace GenMoment
open Finset
open scoped Classical BigOperators

theorem choose {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (X : Finset α) (B : Finset β) (J : α → Finset γ) (W : α → γ → Finset β)
    (r k H L : ℕ) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (hsub : ∀ x∈X, ∀ i∈J x, W x i ⊆ B)
    (hwidth : ∀ x∈X, ∀ i∈J x, (W x i).card ≤ 8)
    (hweak : ∀ x∈X, ∀ i∈J x, ((J x).filter (fun j => ((W x i) ∩ (W x j)).Nonempty)).card ≤ H)
    (hstrong : ∀ x∈X, ∀ i∈J x, ((J x).filter (fun j => 5 ≤ ((W x i) ∩ (W x j)).card)).card ≤ L)
    (hd : ∀ x∈X, 32*k*(H*r^4+(L+1)*r^8) ≤ (J x).card) :
    ∃ A ⊆ B, r*A.card ≤ 4*B.card ∧
      k*(X.filter (fun x => ((J x).filter (fun i => W x i ⊆ A)).card < 2)).card ≤ X.card := by
  apply choose_of_miss X B J W r k hr hk
  intro x hx
  exact pointwise B (J x) (W x) r k H L hr hk (hsub _ hx) (hwidth _ hx)
    (fun i hi => by simpa only [Finset.card_pos] using hweak _ hx i hi)
    (hstrong _ hx) (hd _ hx)

end GenMoment

open EuclideanGeometry Finset
open scoped Classical

namespace TwoRound

def round (S : Set ℝ²) : Set ℝ² :=
  {p | p ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
    a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
    p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]}

lemma round_mono {S T : Set ℝ²} (h : S ⊆ T) : round S ⊆ round T := by
  intro p hp
  rcases hp with hp | ⟨a, ha, b, hb, c, hc, d, hd, h'⟩
  · exact Or.inl (h hp)
  · exact Or.inr ⟨a, h ha, b, h hb, c, h hc, d, h hd, h'⟩

lemma cap {V : Finset ℝ²} (h5 : NonCollinearFor 5 (V : Set ℝ²)) (a b : ℝ²) :
    (V.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  classical
  by_contra! h
  obtain ⟨F,hF,hcard⟩ := Finset.exists_subset_card_eq h
  apply h5 (F : Set ℝ²) (hF.trans (filter_subset _ _)) F.finite_toSet (by simpa using hcard)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a,b -ᵥ a,?_⟩
  intro p hp
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp (hF hp)).2
  exact ⟨t,ht.symm⟩

end TwoRound

open EuclideanGeometry Finset
open scoped Classical

namespace TwoRound

lemma three_of_four {a b c d : ℝ²} {T : Finset ℝ²}
    (h : T ⊆ {a,b,c,d}) (hthree : 3 ≤ T.card) :
    (a∈T ∧ b∈T) ∨ (c∈T ∧ d∈T) := by
  by_contra! hn
  let X := T ∩ {a,b}
  let Y := T ∩ {c,d}
  have cap (x y : ℝ²) (hc : ¬ (x∈T ∧ y∈T)) : (T ∩ {x,y}).card ≤ 1 := by
    by_cases hx : x∈T
    · have hy : y∉T := fun hy => hc ⟨hx,hy⟩
      have sub : T ∩ {x,y} ⊆ {x} := by
        intro k hk
        obtain ⟨ht,hp⟩ := mem_inter.mp hk
        rcases mem_insert.mp hp with rfl | hh
        · simp
        · exact (hy (mem_singleton.mp hh ▸ ht)).elim
      simpa using card_le_card sub
    · have sub : T ∩ {x,y} ⊆ {y} := by
        intro k hk
        obtain ⟨ht,hp⟩ := mem_inter.mp hk
        rcases mem_insert.mp hp with rfl | hh
        · exact (hx ht).elim
        · exact hh
      simpa using card_le_card sub
  have sub : T ⊆ X ∪ Y := by
    intro x hx
    have he := h hx
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,by simp⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,by simp⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx,by simp⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hx,by simp⟩)
  have cnt := (card_le_card sub).trans (card_union_le X Y)
  have cx : X.card ≤ 1 := cap a b (by tauto)
  have cy : Y.card ≤ 1 := cap c d (by tauto)
  omega

lemma triple_witnesses {V B : Finset ℝ²} (h5 : NonCollinearFor 5 (V : Set ℝ²))
    (hgen : (V : Set ℝ²) ⊆ round B) :
    ∃ W : ℝ² → Finset ℝ²,
      (∀ p ∈ V, W p ⊆ B ∧ (W p).card ≤ 4 ∧ p ∈ round (W p) ∧
        ∀ T ⊆ W p, 3 ≤ T.card → ∃ a∈T, ∃ b∈T, a ≠ b ∧ p∈line[ℝ,a,b]) ∧
      ∀ a ∈ B, (V.filter (fun p => a ∈ W p)).card ≤ 4 * B.card + 1 := by
  classical
  have aux (p) (hp : p∈V) : ∃ A : Finset ℝ²,
      A ⊆ B ∧ A.card ≤ 4 ∧ p ∈ round A ∧
      (∀ T ⊆ A, 3 ≤ T.card → ∃ a∈T, ∃ b∈T, a ≠ b ∧ p∈line[ℝ,a,b]) ∧
      (∀ a∈A, p=a ∨ ∃ b∈B, a≠b ∧ p∈line[ℝ,a,b]) := by
    rcases hgen hp with h | ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,hdif,hp₁,hp₂⟩
    · refine ⟨{p},singleton_subset_iff.mpr h,by simp,Or.inl (by simp),?_,by simp⟩
      intro T ht hc
      have h1 := card_le_card ht
      simp only [card_singleton] at h1
      omega
    · let A : Finset ℝ² := {a,b,c,d}
      have hA : A ⊆ B := by
        intro x hx
        simp only [A, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have card : A.card ≤ 4 :=
        (card_insert_le ..).trans (by have t := card_insert_le b ({c,d} : Finset ℝ²)
                                      have t' := card_insert_le c ({d} : Finset ℝ²)
                                      simp only [card_singleton] at t'
                                      omega)
      refine ⟨A,hA,card,Or.inr ⟨a,by simp [A],b,by simp [A],c,by simp [A],d,by simp [A],
        hab,hcd,hdif,hp₁,hp₂⟩,?_,?_⟩
      · intro T hT ht
        rcases three_of_four hT ht with ⟨ha,hb⟩ | ⟨hc,hd⟩
        · exact ⟨a,ha,b,hb,hab,hp₁⟩
        · exact ⟨c,hc,d,hd,hcd,hp₂⟩
      · intro x hx
        simp only [A, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inr ⟨b,hb,hab,hp₁⟩
        · exact Or.inr ⟨a,ha,hab.symm,by simpa only [Set.pair_comm x a] using hp₁⟩
        · exact Or.inr ⟨d,hd,hcd,hp₂⟩
        · exact Or.inr ⟨c,hc,hcd.symm,by simpa only [Set.pair_comm x c] using hp₂⟩
  let W (p : ℝ²) := if h : p∈V then (aux p h).choose else ∅
  have spec (p) (h:p∈V) := (aux p h).choose_spec
  have eqv (p) (h:p∈V) : W p = (aux p h).choose := dif_pos h
  refine ⟨W, fun p hp => (eqv p hp).symm ▸ ⟨(spec p hp).1,(spec p hp).2.1,(spec p hp).2.2.1,(spec p hp).2.2.2.1⟩,?_⟩
  intro a ha
  let S (b : ℝ²) := V.filter (fun p => p∈line[ℝ,a,b])
  have sub : (V.filter (fun p => a∈W p)) ⊆ insert a (B.biUnion S) := by
    intro p hp
    obtain ⟨hp,hw⟩ := mem_filter.mp hp
    rw [eqv p hp] at hw
    rcases (spec p hp).2.2.2.2 a hw with rfl | ⟨b,hb,_,hl⟩
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨hp,hl⟩⟩)
  have u : (B.biUnion S).card ≤ B.card * 4 := calc
    _ ≤ ∑ b∈B, (S b).card := card_biUnion_le
    _ ≤ ∑ _∈B, 4 := sum_le_sum (fun b _ => cap h5 a b)
    _ = _ := by simp
  have := (card_le_card sub).trans (card_insert_le ..)
  omega

end TwoRound

open Finset EuclideanGeometry
open scoped Classical

namespace GenMatch

theorem pencil_overlap (V B : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²))
    (z : ℝ²) (hz : z ∈ V) (W : ℝ² → Finset ℝ²) (load : ℕ)
    (hG : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hW : ∀ x ∈ V, W x ⊆ B ∧ (W x).card ≤ 4)
    (hload : ∀ b ∈ B, (V.filter (fun x => b ∈ W x)).card ≤ load)
    (hTriple : ∀ p ∈ V, ∀ T ⊆ W p, 3 ≤ T.card →
      ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ p ∈ line[ℝ,a,b])
    (hCap : ∀ a b : ℝ², a ≠ b → (V.filter (fun p => p∈line[ℝ,a,b])).card ≤ 4) :
    let I := G.filter (fun L => z ∈ L)
    ∃ u v : AffineSubspace ℝ ℝ² → ℝ²,
      (∀ L ∈ I, u L ∈ V ∧ v L ∈ V ∧ u L ≠ v L ∧ line[ℝ,u L,v L]=L) ∧
      let E (L) := W (u L) ∪ W (v L)
      ∀ L ∈ I, (I.filter (fun M => ((E L) ∩ (E M)).Nonempty)).card ≤ 8*load ∧
        (I.filter (fun M => 5 ≤ ((E L) ∩ (E M)).card)).card ≤ 256 := by
  classical
  let I := G.filter (fun L => z ∈ L)
  let P (L : AffineSubspace ℝ ℝ²) := (V.filter (fun x => x ∈ L)).erase z
  have facts {L} (hL : L ∈ I) : L ∈ G ∧ z ∈ L := Finset.mem_filter.mp hL
  have nex : ∀ L, ∃ u v, L ∈ I → u ∈ P L ∧ v ∈ P L ∧ u ≠ v := by
    intro L
    by_cases hL : L ∈ I
    · have hv : ((V.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ V := by
        ext x
        simp [and_comm]
      have hf := (hG L (facts hL).1).2
      rw [← hv, Set.ncard_coe_finset] at hf
      have h3 : (P L).card=3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hz,(facts hL).2⟩),hf]
      obtain ⟨u,hu,v,hv,hn⟩ := Finset.one_lt_card.mp (show 1<(P L).card by omega)
      exact ⟨u,v,fun _ => ⟨hu,hv,hn⟩⟩
    · exact ⟨z,z,fun h => (hL h).elim⟩
  choose u v huv using nex
  have mem {L x} (h : x ∈ P L) : x ∈ V ∧ x ∈ L ∧ x ≠ z := by
    obtain ⟨hn,hm⟩ := Finset.mem_erase.mp h
    exact ⟨(Finset.mem_filter.mp hm).1,(Finset.mem_filter.mp hm).2,hn⟩
  have identify {L x y} (hL : L ∈ I) (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) :
      line[ℝ,x,y]=L := by
    obtain ⟨⟨a,_,b,_,_,hab⟩,_⟩ := hG L (facts hL).1
    rw [←hab] at hx hy ⊢
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hne
  let E (L : AffineSubspace ℝ ℝ²) := W (u L) ∪ W (v L)
  have width (L) (hL : L∈I) : (E L).card ≤ 8 := by
    obtain ⟨hu,hv,_⟩ := huv L hL
    have h := Finset.card_union_le (W (u L)) (W (v L))
    exact h.trans (Nat.add_le_add (hW _ (mem hu).1).2 (hW _ (mem hv).1).2)
  have loadAll (b : ℝ²) : (V.filter (fun x => b ∈ W x)).card ≤ load := by
    by_cases h : (V.filter (fun x => b ∈ W x)).Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨hxV,hxb⟩ := Finset.mem_filter.mp hx
      exact hload b ((hW x hxV).1 hxb)
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have countpts (A : Finset (AffineSubspace ℝ ℝ²)) (S : Finset ℝ²)
      (hA : A ⊆ I) (cover : ∀ L ∈ A, ∃ x ∈ S, x ∈ P L) : A.card ≤ S.card := by
    have choosept (L : ↥A) := cover L.val L.property
    choose x hxS hxP using choosept
    let f (L : ↥A) : ↥S := ⟨x L,hxS L⟩
    have idL (L : ↥A) : line[ℝ,x L,z]=L.val := by
      have hL := hA L.property
      exact identify hL (mem (hxP L)).2.1 (facts hL).2 (mem (hxP L)).2.2
    have inj : Function.Injective f := by
      intro L M he
      have hxm : x L=x M := congrArg Subtype.val he
      apply Subtype.ext
      rw [←idL L,←idL M,hxm]
    simpa using Fintype.card_le_of_injective f inj
  have degree (b : ℝ²) : (I.filter (fun L => b ∈ E L)).card ≤ load := by
    refine (countpts _ (V.filter (fun x => b∈W x)) (Finset.filter_subset ..) ?_).trans (loadAll b)
    intro L hL
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hL
    obtain ⟨hu,hv,_⟩ := huv _ hi
    rcases Finset.mem_union.mp he with hb|hb
    · exact ⟨_,Finset.mem_filter.mpr ⟨(mem hu).1,hb⟩,hu⟩
    · exact ⟨_,Finset.mem_filter.mpr ⟨(mem hv).1,hb⟩,hv⟩
  refine ⟨u,v,?_,?_⟩
  · intro L hL
    obtain ⟨hu,hv,hn⟩ := huv L hL
    exact ⟨(mem hu).1,(mem hv).1,hn,identify hL (mem hu).2.1 (mem hv).2.1 hn⟩
  change ∀ L ∈ I, (I.filter (fun M => (E L ∩ E M).Nonempty)).card ≤ 8*load ∧
    (I.filter (fun M => 5 ≤ (E L ∩ E M).card)).card ≤ 256
  intro L hL
  obtain w := width L hL
  constructor
  · let C (b : ℝ²) := I.filter (fun M => b∈E M)
    have sub : I.filter (fun M => (E L ∩ E M).Nonempty) ⊆ (E L).biUnion C := by
      intro M hM
      obtain ⟨hMI,b,hb⟩ := Finset.mem_filter.mp hM
      obtain ⟨hbL,hbM⟩ := Finset.mem_inter.mp hb
      exact Finset.mem_biUnion.mpr ⟨b,hbL,Finset.mem_filter.mpr ⟨hMI,hbM⟩⟩
    calc _ ≤ _ := Finset.card_le_card sub
         _ ≤ ∑ b∈E L, (C b).card := Finset.card_biUnion_le
         _ ≤ ∑ _∈E L, load := Finset.sum_le_sum fun b _ => degree b
         _ = (E L).card*load := by simp
         _ ≤ _ := Nat.mul_le_mul_right _ w
  · let S (ab : ℝ² × ℝ²) := if ab.1 = ab.2 then ∅ else V.filter (fun p => p∈line[ℝ,ab.1,ab.2])
    let D := (E L).product (E L)
    have boundS (ab : ℝ² × ℝ²) : (S ab).card ≤ 4 := by
      by_cases h : ab.1=ab.2
      · simp [S,h]
      · simpa only [S,if_neg h] using hCap _ _ h
    have small : (D.biUnion S).card ≤ 256 := calc
      _ ≤ ∑ ab∈D, (S ab).card := Finset.card_biUnion_le
      _ ≤ ∑ _∈D, 4 := Finset.sum_le_sum fun ab _ => boundS ab
      _ = (E L).card*(E L).card*4 := by simp [D]
      _ ≤ 8*8*4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul w w)
    refine (countpts _ (D.biUnion S) (Finset.filter_subset ..) ?_).trans small
    intro M hM
    obtain ⟨hi,hfive⟩ := Finset.mem_filter.mp hM
    obtain ⟨hu,hv,_⟩ := huv _ hi
    let T (p : ℝ²) := E L ∩ W p
    have good (p : ℝ²) (hp : p∈P M) (h3 : 3≤(T p).card) : ∃ x∈D.biUnion S, x∈P M := by
      obtain ⟨a,ha,b,hb,hab,hl⟩ := hTriple p (mem hp).1 _ Finset.inter_subset_right h3
      refine ⟨p,Finset.mem_biUnion.mpr ⟨(a,b),?_,?_⟩,hp⟩
      · exact Finset.mem_product.mpr ⟨(Finset.mem_inter.mp ha).1,(Finset.mem_inter.mp hb).1⟩
      · simp only [S,if_neg hab]
        exact Finset.mem_filter.mpr ⟨(mem hp).1,hl⟩
    by_cases h3 : 3 ≤ (T (u M)).card
    · exact good _ hu h3
    · apply good _ hv
      have heq : E L ∩ E M = T (u M) ∪ T (v M) := Finset.inter_union_distrib_left ..
      rw [heq] at hfive
      have h := Finset.card_union_le (T (u M)) (T (v M))
      omega
end GenMatch

open EuclideanGeometry Finset
open scoped Classical

namespace TwoRound

theorem pencil_bound {V : Finset ℝ²} {G : Finset (AffineSubspace ℝ ℝ²)}
    (rich : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) {p : ℝ²} (hp : p ∈ V) :
    3 * (G.filter (fun L => p ∈ L)).card ≤ V.card - 1 := by
  classical
  let F := G.filter (fun L => p ∈ L)
  let T (L : AffineSubspace ℝ ℝ²) := (V.filter (· ∈ L)).erase p
  have three (L) (hL : L ∈ F) : (T L).card = 3 := by
    obtain ⟨hg,hl⟩ := Finset.mem_filter.mp hL
    have hs : ((V.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (V : Set ℝ²) := by
      ext x
      simp [and_comm]
    have hfour := (rich L hg).2
    rw [← hs, Set.ncard_coe_finset] at hfour
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp,hl⟩),hfour]
  have identify {L : AffineSubspace ℝ ℝ²} (hL : L ∈ F) {q : ℝ²} (hq : q ∈ T L) :
      line[ℝ,q,p] = L := by
    obtain ⟨hg,hl⟩ := Finset.mem_filter.mp hL
    obtain ⟨hne,hq'⟩ := Finset.mem_erase.mp hq
    obtain ⟨a,ha,b,hb,hab,rfl⟩ := (rich L hg).1
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp hq').2 hl hne
  have separated : (F : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint T := by
    intro L hL M hM hne
    exact Finset.disjoint_left.mpr fun q hq hq' => hne ((identify hL hq).symm.trans (identify hM hq'))
  have sub : F.biUnion T ⊆ V.erase p := by
    intro q hq
    obtain ⟨L,_,hq'⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne,hqV⟩ := Finset.mem_erase.mp hq'
    exact Finset.mem_erase.mpr ⟨hne,(Finset.mem_filter.mp hqV).1⟩
  have bound := Finset.card_le_card sub
  rw [Finset.card_biUnion separated,Finset.sum_congr rfl three,Finset.card_erase_of_mem hp] at bound
  simpa [mul_comm] using bound

end TwoRound

open EuclideanGeometry Finset
open scoped Classical
namespace TwoRound

theorem thin8 (V B : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)) (r k : ℕ)
    (h5 : NonCollinearFor 5 (V : Set ℝ²)) (hgen : (V : Set ℝ²) ⊆ round B)
    (hG : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (pick : ∀ (X : Finset ℝ²) (J : ℝ² → Finset (AffineSubspace ℝ ℝ²))
      (W : ℝ² → AffineSubspace ℝ ℝ² → Finset ℝ²),
      (∀ x ∈ X, 32*k*((8*(4*B.card+1))*r^4+(256+1)*r^8) ≤ (J x).card) →
      (∀ x ∈ X, ∀ j ∈ J x, W x j ⊆ B ∧ (W x j).card ≤ 8) →
      (∀ x ∈ X, ∀ i ∈ J x,
        ((J x).filter (fun j => ((W x i) ∩ (W x j)).Nonempty)).card ≤ 8*(4*B.card+1)) →
      (∀ x ∈ X, ∀ i ∈ J x,
        ((J x).filter (fun j => 5 ≤ ((W x i) ∩ (W x j)).card)).card ≤ 256) →
      ∃ A ⊆ B, r*A.card ≤ 4*B.card ∧
        k*(X.filter (fun x => ((J x).filter (fun j => W x j ⊆ A)).card < 2)).card ≤ X.card) :
    ∃ A ⊆ B, r*A.card ≤ 4*B.card ∧
      let kept := G.filter (fun L => ∀ p ∈ V, p∈L → p ∈ round (round A))
      k * G.card ≤ k * kept.card +
        (k * (32*k*(8*(4*B.card+1)*r^4+257*r^8))) * V.card + V.card^2 := by
  classical
  obtain ⟨support, facts, load⟩ := triple_witnesses h5 hgen
  let I (x : ℝ²) := G.filter (fun L => x∈L)
  let D := 32*k*(8*(4*B.card+1)*r^4+257*r^8)
  let X := V.filter (fun x => D ≤ (I x).card)
  have get (x : ℝ²) : ∃ u v : AffineSubspace ℝ ℝ² → ℝ²,
      x∈X → (∀ L ∈ I x, u L∈V ∧ v L∈V ∧ u L≠v L ∧ line[ℝ,u L,v L]=L) ∧
      (let w := fun L => support (u L) ∪ support (v L)
       (∀ L∈I x, ((I x).filter (fun M => ((w L) ∩ (w M)).Nonempty)).card ≤ 8*(4*B.card+1)) ∧
       (∀ L∈I x, ((I x).filter (fun M => 5 ≤ ((w L) ∩ (w M)).card)).card ≤ 256)) := by
    by_cases hx : x∈X
    · obtain ⟨u,v,hend,hov⟩ := GenMatch.pencil_overlap V B G x (mem_filter.mp hx).1 support
        (4*B.card+1) hG (fun p hp => ⟨(facts p hp).1,(facts p hp).2.1⟩) load
        (fun p hp => (facts p hp).2.2.2) (fun a b _ => cap h5 a b)
      exact ⟨u,v,fun _ => ⟨hend,fun L hL => (hov L hL).1,fun L hL => (hov L hL).2⟩⟩
    · exact ⟨fun _ => x, fun _ => x, fun h => (hx h).elim⟩
  choose u v spec using get
  let J := I
  let W (x : ℝ²) (j : AffineSubspace ℝ ℝ²) := support (u x j) ∪ support (v x j)
  have blocks (x) (hx : x∈X) (j) (hj : j∈J x) : W x j ⊆ B ∧ (W x j).card ≤ 8 := by
    obtain ⟨hu,hv,_,_⟩ := (spec x hx).1 j hj
    refine ⟨union_subset (facts _ hu).1 (facts _ hv).1,?_⟩
    exact (card_union_le ..).trans (Nat.add_le_add (facts _ hu).2.1 (facts _ hv).2.1)
  obtain ⟨A,hA,small,few⟩ := pick X J W (fun x hx => (mem_filter.mp hx).2) blocks
    (fun x hx => (spec x hx).2.1) (fun x hx => (spec x hx).2.2)
  let Y := X.filter (fun x => ((J x).filter (fun j => W x j ⊆ A)).card < 2)
  have recovered (x) (hx : x ∈ X) (hy : x ∉ Y) : x ∈ round (round A) := by
    have hc : 1 < ((J x).filter (fun j => W x j ⊆ A)).card := by
      by_contra! h
      exact hy (mem_filter.mpr ⟨hx,by omega⟩)
    obtain ⟨L, hL, M, hM, hne⟩ := one_lt_card.mp hc
    have grab {N} (hN : N∈(J x).filter (fun j => W x j ⊆ A)) :
        ∃ a ∈ round A, ∃ b ∈ round A, a ≠ b ∧ line[ℝ,a,b]=N ∧ x∈N := by
      obtain ⟨hj,sub⟩ := mem_filter.mp hN
      obtain ⟨hu,hv,hne,eqv⟩ := (spec x hx).1 N hj
      have su : support (u x N) ⊆ A := subset_union_left.trans sub
      have sv : support (v x N) ⊆ A := subset_union_right.trans sub
      exact ⟨_,round_mono su (facts _ hu).2.2.1,_,round_mono sv (facts _ hv).2.2.1,
        hne,eqv,(mem_filter.mp hj).2⟩
    obtain ⟨a,ha,b,hb,hab,rfl,hlx⟩ := grab hL
    obtain ⟨c,hc,d,hd,hcd,rfl,hmx⟩ := grab hM
    exact Or.inr ⟨a,ha,b,hb,c,hc,d,hd,hab,hcd,hne,hlx,hmx⟩
  let K := G.filter (fun L => ∀ p∈V, p∈L → p∈round (round A))
  have sub : G \ K ⊆ (V \ X).biUnion I ∪ Y.biUnion I := by
    intro L hL
    obtain ⟨hg,hk⟩ := mem_sdiff.mp hL
    have fail : ¬ (∀ p∈V, p∈L → p∈round (round A)) := fun h => hk (mem_filter.mpr ⟨hg,h⟩)
    push Not at fail
    obtain ⟨p,hp,hl,hn⟩ := fail
    by_cases hx : p∈X
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,not_not.mp (fun hy => hn (recovered p hx hy)),mem_filter.mpr ⟨hg,hl⟩⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨hp,hx⟩,mem_filter.mpr ⟨hg,hl⟩⟩)
  have low : ((V \ X).biUnion I).card ≤ V.card * D := calc
    _ ≤ ∑ p ∈ V \ X, (I p).card := card_biUnion_le
    _ ≤ ∑ _ ∈ V \ X, D := sum_le_sum fun p hp => by
      obtain ⟨hv,hm⟩ := mem_sdiff.mp hp
      exact le_of_lt (lt_of_not_ge fun h => hm (mem_filter.mpr ⟨hv,h⟩))
    _ ≤ _ := by simpa using Nat.mul_le_mul_right D (card_le_card (sdiff_subset : V \ X ⊆ V))
  have high : (Y.biUnion I).card ≤ Y.card * V.card := calc
    _ ≤ ∑ p ∈ Y, (I p).card := card_biUnion_le
    _ ≤ ∑ _ ∈ Y, V.card := sum_le_sum fun p hp => by
      have hv : p∈V := (mem_filter.mp (mem_filter.mp hp).1).1
      have h := pencil_bound hG hv
      change (I p).card ≤ V.card
      change 3*(I p).card ≤ V.card-1 at h
      omega
    _ = _ := by simp
  have count := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add low high))
  have partition := card_sdiff_add_card_eq_card (filter_subset _ G : K ⊆ G)
  have hbad : k*Y.card ≤ V.card := few.trans (card_le_card (filter_subset _ _))
  have hbad' := Nat.mul_le_mul_right V.card hbad
  have hr := Nat.mul_le_mul_left k count
  refine ⟨A,hA,small,?_⟩
  change k*G.card ≤ k*K.card + k*D*V.card + V.card^2
  rw [← partition, Nat.mul_add]
  nlinarith only [hr,hbad']

end TwoRound

namespace TwoRound

theorem scale8 (C d : ℕ) (hd : 0 < d) :
    ∃ N E : ℕ, ∀ n b : ℕ, N ≤ n → b^2 ≤ C*n →
    ∃ r : ℕ, 1 ≤ r ∧ d*((b+1)*r^4 + r^8) ≤ n ∧
      ∀ a : ℕ, r*a ≤ 4*b → a^8 ≤ E*n^3 := by
  let e := 16*d^2*(C+1)
  let E := 2^8 * e * 4^8 * C^4
  have hepos : 0 < e := by dsimp [e]; positivity
  refine ⟨e,E,?_⟩
  intro n b hn hb
  have hp := hepos.trans_le hn
  let P (r:ℕ) := e*r^8 ≤ n
  have h1 : P 1 := by simpa [P] using hn
  let r := Nat.findGreatest P n
  have hr : 1 ≤ r := Nat.le_findGreatest (by omega) h1
  have fits : P r := Nat.findGreatest_spec (by omega) h1
  have next : ¬ P (r+1) := by
    by_cases h : r+1 ≤ n
    · exact Nat.findGreatest_is_greatest (by change r < r+1; omega) h
    · intro h'
      have hs := Nat.mul_le_mul_right ((r+1)^8) (show 1 ≤ e from hepos)
      simp only [one_mul] at hs
      exact h ((Nat.le_self_pow (n:=8) (by decide) (r+1)).trans (hs.trans h'))
  have bsmall : (b+1)^2 ≤ 4*(C+1)*n := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) b]
  have fits' : 16*d^2*(C+1)*r^8 ≤ n := fits
  have fit2 : 2*d*(b+1)*r^4 ≤ n := by
    have h := Nat.mul_le_mul_right (4*d^2*r^8) bsmall
    have h' := Nat.mul_le_mul_right n fits'
    by_contra! hbad
    nlinarith only [h,h',Nat.mul_self_lt_mul_self hbad]
  have e2 : 2*d ≤ e := by
    change 2*d ≤ 16*d^2*(C+1)
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) d]
  have fit3 : 2*d*r^8 ≤ n := (Nat.mul_le_mul_right _ e2).trans fits
  refine ⟨r,hr,by nlinarith only [fit2,fit3],?_⟩
  intro a ha
  have hr' := Nat.pow_le_pow_left (by omega : r+1 ≤ 2*r) 8
  have hnl : n ≤ 2^8*e*r^8 := calc
    _ ≤ e*(r+1)^8 := le_of_lt (Nat.lt_of_not_ge next)
    _ ≤ e*(2*r)^8 := Nat.mul_le_mul_left _ hr'
    _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right (c:=n) _ hp
  calc
    a^8*n ≤ a^8*(2^8*e*r^8) := Nat.mul_le_mul_left _ hnl
    _ = 2^8*e*(r*a)^8 := by ring
    _ ≤ 2^8*e*(4*b)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 8)
    _ = (2^8*e*4^8)*(b^2)^4 := by ring
    _ ≤ (2^8*e*4^8)*(C*n)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 4)
    _ = E*n^3*n := by dsimp [E]; ring

end TwoRound

open EuclideanGeometry Finset
open scoped Classical

namespace TwoRound

theorem extract8 (s C : ℕ) (hs : 0 < s) :
    ∃ N E : ℕ, ∀ V B : Finset ℝ², N ≤ V.card →
    NonCollinearFor 5 (V : Set ℝ²) → B.card^2 ≤ C*V.card → (V : Set ℝ²) ⊆ round B →
    ∀ G : Finset (AffineSubspace ℝ ℝ²), (∀ L∈G, L∈linesWithPointsFor 4 (V : Set ℝ²)) →
    V.card^2 ≤ s*G.card →
    ∃ A ⊆ B, A.card^8 ≤ E*V.card^3 ∧ ∃ K ⊆ G, G.card ≤ 2*K.card ∧
      ∀ L∈K, ∀ p∈V, p∈L → p∈round (round A) := by
  classical
  let k := 4*s
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨N,E,sc⟩ := scale8 C (8224*k^2) (by positivity)
  refine ⟨N,E,?_⟩
  intro V B hN h5 hB hgen G hrich hdense
  obtain ⟨r,hr,hlim,ha⟩ := sc V.card B.card hN hB
  obtain ⟨A,hA,hcheap,counts⟩ := thin8 V B G r k h5 hgen hrich
    (fun X J W degree blocks overlap heavy => GenMoment.choose X B J W r k (8*(4*B.card+1)) 256 hr hk
      (fun x hx j hj => (blocks x hx j hj).1) (fun x hx j hj => (blocks x hx j hj).2) overlap heavy degree)
  let K := G.filter (fun L => ∀p∈V, p∈L → p∈round (round A))
  refine ⟨A,hA,ha _ hcheap,K,filter_subset _ _,?_,fun _ hL => (mem_filter.mp hL).2⟩
  have sd : k*(32*k*(8*(4*B.card+1)*r^4+257*r^8)) ≤ V.card := calc
    _ ≤ 8224*k^2*((B.card+1)*r^4+r^8) := by ring_nf; omega
    _ ≤ _ := hlim
  have sd' := Nat.mul_le_mul_right V.card sd
  change k*G.card ≤ k*K.card+(k*(32*k*(8*(4*B.card+1)*r^4+257*r^8)))*V.card+V.card^2 at counts
  dsimp [k] at counts sd'
  apply Nat.le_of_mul_le_mul_left (c:=s) _ hs
  nlinarith only [counts,sd',hdense]

end TwoRound

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R3.H1 := TwoRound.extract8
