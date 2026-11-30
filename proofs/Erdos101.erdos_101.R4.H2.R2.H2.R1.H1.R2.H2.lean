import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H1_R2
import Mathlib

/-
Erdos101.erdos_101.R4.H2.R2.H2.R1.H1.R2.H2: affine Bezout bound.  If F is an irreducible real
polynomial in two variables, G is nonzero of smaller total degree and T is a finite set of common
real zeros, then T has at most deg F * deg G points.

Proof (dimension count).  Write m = deg F, n = deg G, N = card T, and let V k be the space of
polynomials of total degree at most k, of dimension (k+1)(k+2)/2 (monomial basis, counted through
antidiagonals).  Put W1 = V(N+n) * F and W2 = V(N+m) * G inside V(N+m+n).
* dim W1 = dim V(N+n) and dim W2 = dim V(N+m) since multiplication by a nonzero element is injective.
* W1 inf W2 is contained in V(N) * (F*G): if A F = B G then F divides B (F is prime, since
  MvPolynomial over a field is a UFD, and F does not divide G by degrees), so B = F C and
  deg C <= N.  Hence dim (W1 inf W2) <= dim V(N).
* Every element of W1 sup W2 vanishes on T, and evaluation V(N+m+n) -> (T -> R) is surjective
  (Lagrange type interpolation with products of linear forms, of degree < N).  By rank nullity
  dim (W1 sup W2) + N <= dim V(N+m+n).
Combining with dim(W1 sup W2) + dim(W1 inf W2) = dim W1 + dim W2 gives N <= m n.
-/

namespace BezoutSol

open MvPolynomial

abbrev P := MvPolynomial (Fin 2) ℝ
abbrev E2 := EuclideanSpace ℝ (Fin 2)
noncomputable abbrev V (k : ℕ) : Submodule ℝ P := restrictTotalDegree (Fin 2) ℝ k

-- Counting monomials

def tri (k : ℕ) : Finset (ℕ × ℕ) := (Finset.range (k + 1)).biUnion (fun t => Finset.HasAntidiagonal.antidiagonal t)

theorem mem_tri (k : ℕ) (p : ℕ × ℕ) : p ∈ tri k ↔ p.1 + p.2 ≤ k := by
  simp only [tri, Finset.mem_biUnion, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
  constructor
  · rintro ⟨t, ht, h⟩
    omega
  · intro h
    exact ⟨p.1 + p.2, by omega, rfl⟩

theorem sum_succ_range (k : ℕ) :
    2 * ∑ t ∈ Finset.range (k + 1), (t + 1) = (k + 1) * (k + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

theorem card_tri (k : ℕ) : 2 * (tri k).card = (k + 1) * (k + 2) := by
  have h : (tri k).card = ∑ t ∈ Finset.range (k + 1), (t + 1) := by
    unfold tri
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl (fun t _ => Finset.Nat.card_antidiagonal t)
    · intro i _ j _ hij
      exact Finset.disjoint_left.mpr (fun p hp hq =>
        hij ((Finset.HasAntidiagonal.mem_antidiagonal.mp hp).symm.trans
          (Finset.HasAntidiagonal.mem_antidiagonal.mp hq)))
  rw [h, sum_succ_range]

theorem sum_two (s : Fin 2 →₀ ℕ) : (s.sum fun _ e => e) = s 0 + s 1 := by
  rw [Finsupp.sum_fintype s (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two]

noncomputable def idxEquiv (k : ℕ) :
    ({s : Fin 2 →₀ ℕ | (s.sum fun _ e => e) ≤ k} : Set (Fin 2 →₀ ℕ)) ≃
      {p : ℕ × ℕ // p ∈ tri k} where
  toFun s := ⟨(s.1 0, s.1 1), by
    have h : (s.1.sum fun _ e => e) ≤ k := s.2
    rw [sum_two] at h
    exact (mem_tri k _).mpr h⟩
  invFun p := ⟨Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2, by
    have h := (mem_tri k p.1).mp p.2
    show ((Finsupp.single 0 p.1.1 + Finsupp.single 1 p.1.2 : Fin 2 →₀ ℕ).sum fun _ e => e) ≤ k
    rw [sum_two]
    simpa [Finsupp.single_apply] using h⟩
  left_inv s := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp
  right_inv p := by
    apply Subtype.ext
    simp

theorem finrank_V (k : ℕ) : 2 * Module.finrank ℝ (V k) = (k + 1) * (k + 2) := by
  have h1 : Module.finrank ℝ (V k) =
      Nat.card ({s : Fin 2 →₀ ℕ | (s.sum fun _ e => e) ≤ k} : Set (Fin 2 →₀ ℕ)) :=
    Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _)
  have h2 : Nat.card ({s : Fin 2 →₀ ℕ | (s.sum fun _ e => e) ≤ k} : Set (Fin 2 →₀ ℕ)) =
      (tri k).card := by
    rw [Nat.card_congr (idxEquiv k), Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [h1, h2, card_tri]

-- Interpolation

theorem exists_sep (p q : E2) (h : q ≠ p) :
    ∃ l : P, l.totalDegree ≤ 1 ∧ eval (fun i => p i) l = 1 ∧ eval (fun i => q i) l = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, q i ≠ p i := by
    by_contra hc
    exact h (PiLp.ext (fun i => by_contra (fun hi => hc ⟨i, hi⟩)))
  have hne : p i - q i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
  refine ⟨C (p i - q i)⁻¹ * (X i - C (q i)), ?_, ?_, ?_⟩
  · have h1 : (C (p i - q i)⁻¹ : P).totalDegree = 0 := totalDegree_C _
    have h2 : (X i - C (q i) : P).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (by simp)
    have h3 := totalDegree_mul (C (p i - q i)⁻¹ : P) (X i - C (q i))
    omega
  · rw [map_mul, map_sub, eval_C, eval_X, eval_C]
    exact inv_mul_cancel₀ hne
  · rw [map_mul, map_sub, eval_C, eval_X, eval_C, sub_self, mul_zero]

theorem exists_interp (S : Finset E2) (p : E2) (hp : p ∉ S) :
    ∃ u : P, u.totalDegree ≤ S.card ∧ eval (fun i => p i) u = 1 ∧
      ∀ q ∈ S, eval (fun i => q i) u = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp, by simp⟩
  | insert q S hq ih =>
    have hpS : p ∉ S := fun h => hp (Finset.mem_insert_of_mem h)
    have hqp : q ≠ p := fun h => hp (h ▸ Finset.mem_insert_self q S)
    obtain ⟨u, hu1, hu2, hu3⟩ := ih hpS
    obtain ⟨l, hl1, hl2, hl3⟩ := exists_sep p q hqp
    refine ⟨l * u, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hq]
      have := totalDegree_mul l u
      omega
    · rw [map_mul, hl2, hu2, one_mul]
    · intro r hr
      rw [map_mul]
      rcases Finset.mem_insert.mp hr with hrq | hrS
      · rw [hrq, hl3, zero_mul]
      · rw [hu3 r hrS, mul_zero]

/-- Evaluation at the points of `T`, on polynomials of degree at most `d`. -/
noncomputable def evT (T : Finset E2) (d : ℕ) : ↥(V d) →ₗ[ℝ] (↥T → ℝ) where
  toFun f := fun p => eval (fun i => p.1 i) (f : P)
  map_add' f g := by
    funext p
    simp
  map_smul' r f := by
    funext p
    simp [smul_eval]

theorem evT_surjective (T : Finset E2) (d : ℕ) (hd : T.card ≤ d) :
    Function.Surjective (evT T d) := by
  classical
  intro g
  choose u hu1 hu2 hu3 using fun p : ↥T =>
    exists_interp (T.erase p.1) p.1 (Finset.notMem_erase p.1 T)
  have hmem : ∀ p : ↥T, u p ∈ V d := by
    intro p
    rw [mem_restrictTotalDegree]
    have h1 := Finset.card_erase_le (s := T) (a := p.1)
    have h2 := hu1 p
    omega
  refine ⟨⟨∑ p : ↥T, g p • u p,
    Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (hmem p))⟩, ?_⟩
  funext q
  show eval (fun i => q.1 i) (∑ p : ↥T, g p • u p) = g q
  rw [map_sum, Finset.sum_eq_single q]
  · rw [smul_eval, hu2 q, mul_one]
  · intro p _ hpq
    rw [smul_eval, hu3 p q.1 (Finset.mem_erase.mpr ⟨fun h => hpq (Subtype.ext h.symm), q.2⟩),
      mul_zero]
  · intro h
    exact absurd (Finset.mem_univ q) h

-- Linear algebra

theorem finrank_map_mul (H : P) (hH : H ≠ 0) (k : ℕ) :
    Module.finrank ℝ ((V k).map (LinearMap.mulRight ℝ H)) = Module.finrank ℝ (V k) := by
  have hinj : Function.Injective (LinearMap.mulRight ℝ H) := by
    intro x y hxy
    have h' : x * H = y * H := hxy
    exact mul_right_cancel₀ hH h'
  exact (Submodule.equivMapOfInjective _ hinj (V k)).finrank_eq.symm

theorem inf_le_map (F G : P) (hFp : Prime F) (hFG : ¬ F ∣ G) (c : ℕ) :
    (V (c + G.totalDegree)).map (LinearMap.mulRight ℝ F) ⊓
        (V (c + F.totalDegree)).map (LinearMap.mulRight ℝ G)
      ≤ (V c).map (LinearMap.mulRight ℝ (F * G)) := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx
  obtain ⟨A, hA, hAx⟩ := Submodule.mem_map.mp hx1
  obtain ⟨B, hB, hBx⟩ := Submodule.mem_map.mp hx2
  have e1 : A * F = x := hAx
  have e2 : B * G = x := hBx
  have hdvd : F ∣ B * G := ⟨A, by rw [e2, ← e1, mul_comm]⟩
  rcases hFp.dvd_or_dvd hdvd with h | h
  · obtain ⟨C₀, rfl⟩ := h
    refine Submodule.mem_map.mpr ⟨C₀, ?_, ?_⟩
    · rw [mem_restrictTotalDegree] at hB ⊢
      by_cases hC : C₀ = 0
      · rw [hC]
        simp
      · have := totalDegree_mul_of_isDomain hFp.ne_zero hC
        omega
    · show C₀ * (F * G) = x
      rw [← e2]
      ring
  · exact absurd h hFG

theorem sup_bound (F G : P) (T : Finset E2)
    (hTF : ∀ p ∈ T, eval (fun i => p i) F = 0) (hTG : ∀ p ∈ T, eval (fun i => p i) G = 0)
    (a b d : ℕ) (ha : a + F.totalDegree ≤ d) (hb : b + G.totalDegree ≤ d) (hd : T.card ≤ d) :
    Module.finrank ℝ
        ↥((V a).map (LinearMap.mulRight ℝ F) ⊔ (V b).map (LinearMap.mulRight ℝ G)) + T.card
      ≤ Module.finrank ℝ (V d) := by
  classical
  have hle : (V a).map (LinearMap.mulRight ℝ F) ⊔ (V b).map (LinearMap.mulRight ℝ G) ≤ V d := by
    refine sup_le ?_ ?_
    · intro x hx
      obtain ⟨A, hA, hAx⟩ := Submodule.mem_map.mp hx
      have e1 : A * F = x := hAx
      rw [mem_restrictTotalDegree] at hA ⊢
      rw [← e1]
      have := totalDegree_mul A F
      omega
    · intro x hx
      obtain ⟨B, hB, hBx⟩ := Submodule.mem_map.mp hx
      have e1 : B * G = x := hBx
      rw [mem_restrictTotalDegree] at hB ⊢
      rw [← e1]
      have := totalDegree_mul B G
      omega
  have hrn := LinearMap.finrank_range_add_finrank_ker (evT T d)
  have hrange : Module.finrank ℝ ↥(LinearMap.range (evT T d)) = T.card := by
    rw [LinearMap.range_eq_top.mpr (evT_surjective T d hd), finrank_top,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hW' : Submodule.comap (V d).subtype
      ((V a).map (LinearMap.mulRight ℝ F) ⊔ (V b).map (LinearMap.mulRight ℝ G))
        ≤ LinearMap.ker (evT T d) := by
    intro f hf
    rw [LinearMap.mem_ker]
    have hf' : (f : P) ∈
        (V a).map (LinearMap.mulRight ℝ F) ⊔ (V b).map (LinearMap.mulRight ℝ G) := hf
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hf'
    obtain ⟨A, _, hAy⟩ := Submodule.mem_map.mp hy
    obtain ⟨B, _, hBz⟩ := Submodule.mem_map.mp hz
    have e1 : A * F = y := hAy
    have e2 : B * G = z := hBz
    funext p
    show eval (fun i => p.1 i) (f : P) = 0
    rw [← hyz, ← e1, ← e2, map_add, map_mul, map_mul, hTF p.1 p.2, hTG p.1 p.2, mul_zero,
      mul_zero, add_zero]
  have h3 := Submodule.finrank_mono hW'
  have h4 : Module.finrank ℝ ↥(Submodule.comap (V d).subtype
      ((V a).map (LinearMap.mulRight ℝ F) ⊔ (V b).map (LinearMap.mulRight ℝ G))) =
      Module.finrank ℝ
        ↥((V a).map (LinearMap.mulRight ℝ F) ⊔ (V b).map (LinearMap.mulRight ℝ G)) :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  omega

theorem bezout (F G : P) (hF : Irreducible F) (hG : G ≠ 0)
    (hdeg : G.totalDegree < F.totalDegree) (T : Finset E2)
    (hTF : ∀ p ∈ T, eval (fun i => p i) F = 0) (hTG : ∀ p ∈ T, eval (fun i => p i) G = 0) :
    T.card ≤ F.totalDegree * G.totalDegree := by
  classical
  have hF0 : F ≠ 0 := hF.ne_zero
  have hFp : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
  have hFG : ¬ F ∣ G := fun h => by
    have := totalDegree_le_of_dvd_of_isDomain h hG
    omega
  have hW1 := finrank_map_mul F hF0 (T.card + G.totalDegree)
  have hW2 := finrank_map_mul G hG (T.card + F.totalDegree)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    ((V (T.card + G.totalDegree)).map (LinearMap.mulRight ℝ F))
    ((V (T.card + F.totalDegree)).map (LinearMap.mulRight ℝ G))
  have hinf := (Submodule.finrank_mono (inf_le_map F G hFp hFG T.card)).trans
    (Submodule.finrank_map_le (LinearMap.mulRight ℝ (F * G)) (V T.card))
  have hker := sup_bound F G T hTF hTG (T.card + G.totalDegree) (T.card + F.totalDegree)
    (T.card + F.totalDegree + G.totalDegree) (by omega) (by omega) (by omega)
  have f1 := finrank_V T.card
  have f2 := finrank_V (T.card + G.totalDegree)
  have f3 := finrank_V (T.card + F.totalDegree)
  have f4 := finrank_V (T.card + F.totalDegree + G.totalDegree)
  have key : 2 * T.card + 2 * Module.finrank ℝ (V (T.card + G.totalDegree)) +
      2 * Module.finrank ℝ (V (T.card + F.totalDegree)) ≤
      2 * Module.finrank ℝ (V (T.card + F.totalDegree + G.totalDegree)) +
      2 * Module.finrank ℝ (V T.card) := by
    omega
  rw [f1, f2, f3, f4] at key
  nlinarith [key]

end BezoutSol

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H1_R2.H2 := by
  intro F G hF hG hdeg T hTF hTG
  exact BezoutSol.bezout F G hF hG hdeg T hTF hTG
