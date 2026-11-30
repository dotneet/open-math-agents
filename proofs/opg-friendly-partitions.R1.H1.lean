import OMAReductions.R_opg_friendly_partitions_R1
import Mathlib

/-
opg-friendly-partitions.R1.H1: every 3-regular graph on at least 22 vertices has a friendly
partition (both classes nonempty, every vertex has at least as many neighbours in its own class
as in the other one; for a cubic graph: at least 2 neighbours in its own class).

Proof.  Write dg Z v for the number of neighbours of v inside Z, call Z good if it is nonempty and
every vertex of Z has dg Z >= 2, and let Pc Z be the sum of dg Z z over z in Z.
* Removing a vertex u from Z lowers Pc by exactly 2 * dg Z u.  Hence (pruning vertices of inner
  degree at most 1) every nonempty Z with Pc Z >= 2 |Z| contains a good set.
* Let X be a good set of minimum size and Y its complement.  Then Pc Y = 3 |Y| - e(X, Y), so it
  is enough to show e(X, Y) <= |Y| and Y nonempty; then Y contains a good set disjoint from X.
  If |X| <= 11 this holds because every vertex of X has at most one neighbour outside and
  |Y| >= 11.  If |X| >= 12, minimality gives Pc X <= 2 |X| + 1, and no outside vertex y has two
  neighbours in X: otherwise in Z = X + y at most 5 vertices have inner degree 3, so (as
  |Z| >= 13) two adjacent vertices of inner degree 2 exist, and removing both leaves a set of
  size |X| - 1 with Pc >= 2 * size, contradicting minimality.
* Given two disjoint good sets A0, B0, take a good B disjoint from A0 of maximum size.  Then the
  complement of B is good as well, which is the friendly partition.
-/

namespace FriendlySol

open OMA.S_opg_friendly_partitions

theorem sum_le_const {α : Type} (S : Finset α) (f : α → ℕ) (c : ℕ) (h : ∀ x ∈ S, f x ≤ c) :
    ∑ x ∈ S, f x ≤ S.card * c := by
  calc ∑ x ∈ S, f x ≤ ∑ _x ∈ S, c := Finset.sum_le_sum h
    _ = S.card * c := by rw [Finset.sum_const, smul_eq_mul]

theorem const_le_sum {α : Type} (S : Finset α) (f : α → ℕ) (c : ℕ) (h : ∀ x ∈ S, c ≤ f x) :
    S.card * c ≤ ∑ x ∈ S, f x := by
  calc S.card * c = ∑ _x ∈ S, c := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ S, f x := Finset.sum_le_sum h

theorem sum_eq_const {α : Type} (S : Finset α) (f : α → ℕ) (c : ℕ) (h : ∀ x ∈ S, f x = c) :
    ∑ x ∈ S, f x = S.card * c := by
  rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul]

section basic

variable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of neighbours of `v` inside `Z`. -/
def dg (Z : Finset V) (v : V) : ℕ := (Z.filter (fun w => G.Adj v w)).card

/-- Sum of the inner degrees of `Z`. -/
def Pc (Z : Finset V) : ℕ := ∑ z ∈ Z, dg G Z z

/-- Nonempty, with all inner degrees at least two. -/
def Good (Z : Finset V) : Prop := Z.Nonempty ∧ ∀ z ∈ Z, 2 ≤ dg G Z z

theorem dg_eq_sum (Z : Finset V) (v : V) :
    dg G Z v = ∑ w ∈ Z, (if G.Adj v w then 1 else 0) := by
  unfold dg
  rw [Finset.card_filter]

theorem dg_mono {Z W : Finset V} (h : Z ⊆ W) (v : V) : dg G Z v ≤ dg G W v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

theorem dg_empty (v : V) : dg G ∅ v = 0 := by simp [dg]

theorem Pc_empty : Pc G ∅ = 0 := by simp [Pc]

theorem sum_dg_comm (S T : Finset V) : ∑ y ∈ T, dg G S y = ∑ x ∈ S, dg G T x := by
  simp only [dg_eq_sum]
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl
    (fun y _ => if_congr (G.adj_comm y x) rfl rfl))

theorem dg_filter_split (Z : Finset V) (p : V → Prop) [DecidablePred p] (v : V) :
    dg G (Z.filter p) v + dg G (Z.filter (fun z => ¬ p z)) v = dg G Z v := by
  simp only [dg_eq_sum]
  exact Finset.sum_filter_add_sum_filter_not Z p _

/-- Many vertices, all inner degrees 2 or 3, few of them 3: two adjacent vertices of inner
degree 2. -/
theorem adjacent_pair (Z : Finset V) (hge : ∀ z ∈ Z, 2 ≤ dg G Z z)
    (hle : ∀ (S : Finset V) (v : V), dg G S v ≤ 3)
    (hP : Pc G Z ≤ 2 * Z.card + 5) (hcard : 13 ≤ Z.card) :
    ∃ u ∈ Z, ∃ w ∈ Z, G.Adj u w ∧ dg G Z u = 2 ∧ dg G Z w = 2 := by
  by_contra hcon
  obtain ⟨D2, hD2⟩ : ∃ D : Finset V, D = Z.filter (fun z => dg G Z z = 2) := ⟨_, rfl⟩
  obtain ⟨D3, hD3⟩ : ∃ D : Finset V, D = Z.filter (fun z => ¬ dg G Z z = 2) := ⟨_, rfl⟩
  have hc : D2.card + D3.card = Z.card := by
    rw [hD2, hD3]
    exact Finset.card_filter_add_card_filter_not (fun z => dg G Z z = 2)
  have hs : ∑ z ∈ D2, dg G Z z + ∑ z ∈ D3, dg G Z z = Pc G Z := by
    rw [hD2, hD3]
    exact Finset.sum_filter_add_sum_filter_not Z (fun z => dg G Z z = 2) (fun z => dg G Z z)
  have hs2 : ∑ z ∈ D2, dg G Z z = D2.card * 2 :=
    sum_eq_const D2 _ 2 (fun z hz => by
      rw [hD2] at hz
      exact (Finset.mem_filter.mp hz).2)
  have hs3 : D3.card * 3 ≤ ∑ z ∈ D3, dg G Z z :=
    const_le_sum D3 _ 3 (fun z hz => by
      show 3 ≤ dg G Z z
      rw [hD3] at hz
      have h1 := Finset.mem_filter.mp hz
      have h2 := hge z h1.1
      have h3 := h1.2
      omega)
  have hD3le : D3.card ≤ 5 := by omega
  have hu2 : ∀ u ∈ D2, dg G D3 u = 2 := by
    intro u hu
    rw [hD2] at hu
    obtain ⟨huZ, hdu⟩ := Finset.mem_filter.mp hu
    have hsp : dg G D2 u + dg G D3 u = dg G Z u := by
      rw [hD2, hD3]
      exact dg_filter_split G Z (fun z => dg G Z z = 2) u
    have h0 : dg G D2 u = 0 := by
      rw [dg_eq_sum G D2 u]
      refine Finset.sum_eq_zero (fun w hw => if_neg (fun hadj => hcon ?_))
      rw [hD2] at hw
      obtain ⟨hwZ, hdw⟩ := Finset.mem_filter.mp hw
      exact ⟨u, huZ, w, hwZ, hadj, hdu, hdw⟩
    omega
  have hcount : ∑ u ∈ D2, dg G D3 u = D2.card * 2 := sum_eq_const D2 _ 2 hu2
  have hcomm : ∑ u ∈ D2, dg G D3 u = ∑ x ∈ D3, dg G D2 x := sum_dg_comm G D3 D2
  have hbound : ∑ x ∈ D3, dg G D2 x ≤ D3.card * 3 :=
    sum_le_const D3 _ 3 (fun x _ => hle D2 x)
  omega

end basic

section dec

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem dg_erase (Z : Finset V) (u v : V) (hu : u ∈ Z) :
    dg G Z v = dg G (Z.erase u) v + (if G.Adj v u then 1 else 0) := by
  rw [dg_eq_sum, dg_eq_sum, ← Finset.add_sum_erase Z _ hu, add_comm]

theorem dg_erase_self (Z : Finset V) (u : V) (hu : u ∈ Z) :
    dg G (Z.erase u) u = dg G Z u := by
  rw [dg_erase G Z u u hu, if_neg G.irrefl, add_zero]

theorem Pc_erase (Z : Finset V) (u : V) (hu : u ∈ Z) :
    Pc G Z = Pc G (Z.erase u) + 2 * dg G Z u := by
  have h1 : ∑ z ∈ Z.erase u, dg G Z z =
      ∑ z ∈ Z.erase u, dg G (Z.erase u) z +
        ∑ z ∈ Z.erase u, (if G.Adj z u then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun z _ => dg_erase G Z u z hu)
  have h2 : ∑ z ∈ Z.erase u, (if G.Adj z u then 1 else 0) = dg G Z u := by
    rw [← dg_erase_self G Z u hu, dg_eq_sum G (Z.erase u) u]
    exact Finset.sum_congr rfl (fun z _ => if_congr (G.adj_comm z u) rfl rfl)
  have h3 : Pc G Z = dg G Z u + ∑ z ∈ Z.erase u, dg G Z z := by
    unfold Pc
    exact (Finset.add_sum_erase Z _ hu).symm
  rw [h3, h1, h2]
  unfold Pc
  ring

/-- Pruning: a nonempty set with `Pc Z ≥ 2 |Z|` contains a good set. -/
theorem exists_good_subset (k : ℕ) : ∀ Z : Finset V, Z.card = k → Z.Nonempty →
    2 * Z.card ≤ Pc G Z → ∃ W, W ⊆ Z ∧ Good G W := by
  induction k with
  | zero =>
    intro Z hk hne _
    exact absurd (Finset.card_pos.mpr hne) (by omega)
  | succ k ih =>
    intro Z hk hne hP
    by_cases hall : ∀ z ∈ Z, 2 ≤ dg G Z z
    · exact ⟨Z, Finset.Subset.refl Z, hne, hall⟩
    · obtain ⟨u, hu⟩ := not_forall.mp hall
      obtain ⟨huZ, hlt⟩ := Classical.not_imp.mp hu
      have hPe := Pc_erase G Z u huZ
      have hcard := Finset.card_erase_of_mem huZ
      have hne' : (Z.erase u).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        have h0 := dg_erase_self G Z u huZ
        rw [he] at hPe h0
        rw [Pc_empty] at hPe
        rw [dg_empty] at h0
        omega
      obtain ⟨W, hW, hg⟩ := ih (Z.erase u) (by omega) hne' (by omega)
      exact ⟨W, hW.trans (Finset.erase_subset u Z), hg⟩

/-- In a minimum good set of size at least 12, no outside vertex has two neighbours inside. -/
theorem claim_b (hle3 : ∀ (Z : Finset V) (v : V), dg G Z v ≤ 3)
    (X : Finset V) (hX : Good G X) (hbig : 12 ≤ X.card)
    (hmin' : ∀ W : Finset V, W.Nonempty → 2 * W.card ≤ Pc G W → X.card ≤ W.card)
    (hm2 : Pc G X ≤ 2 * X.card + 1) (y : V) (hyX : y ∉ X) (hj : 2 ≤ dg G X y) : False := by
  have hyZ : y ∈ insert y X := Finset.mem_insert_self y X
  have hZcard : (insert y X).card = X.card + 1 := Finset.card_insert_of_notMem hyX
  have hPZ : Pc G (insert y X) = Pc G X + 2 * dg G X y := by
    have h1 := Pc_erase G (insert y X) y hyZ
    have h2 := dg_erase_self G (insert y X) y hyZ
    rw [Finset.erase_insert hyX] at h1 h2
    rw [h1, h2]
  have hPX : X.card * 2 ≤ Pc G X := const_le_sum X _ 2 hX.2
  have hge2 : ∀ z ∈ insert y X, 2 ≤ dg G (insert y X) z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hzy | hzX
    · rw [hzy]
      exact hj.trans (dg_mono G (Finset.subset_insert _ _) _)
    · exact (hX.2 z hzX).trans (dg_mono G (Finset.subset_insert _ _) _)
  have hP5 : Pc G (insert y X) ≤ 2 * (insert y X).card + 5 := by
    have := hle3 X y
    omega
  obtain ⟨u, hu, w, hw, hadj, hdu, hdw⟩ :=
    adjacent_pair G (insert y X) hge2 hle3 hP5 (by omega)
  have hne : w ≠ u := by
    intro h
    rw [h] at hadj
    exact G.irrefl hadj
  have hw1 : w ∈ (insert y X).erase u := Finset.mem_erase.mpr ⟨hne, hw⟩
  have hP1 := Pc_erase G (insert y X) u hu
  have hd1 := dg_erase G (insert y X) u w hu
  rw [if_pos hadj.symm] at hd1
  have hP2 := Pc_erase G ((insert y X).erase u) w hw1
  have hc1 := Finset.card_erase_of_mem hu
  have hc2 := Finset.card_erase_of_mem hw1
  have hne2 : (((insert y X).erase u).erase w).Nonempty := by
    rw [← Finset.card_pos]
    omega
  have := hmin' _ hne2 (by omega)
  omega

end dec

section fin

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem dg_univ (v : V) : dg G Finset.univ v = G.degree v := by
  unfold dg
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp

theorem dg_add_compl (Z : Finset V) (v : V) : dg G Z v + dg G Zᶜ v = G.degree v := by
  rw [← dg_univ]
  simp only [dg_eq_sum]
  exact Finset.sum_add_sum_compl Z _

theorem same_in (A : Finset V) (v : V) (hv : v ∈ A) :
    ((G.neighborFinset v).filter (fun w => (w ∈ A ↔ v ∈ A))).card = dg G A v := by
  unfold dg
  congr 1
  ext w
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2.mpr hv, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, ⟨fun _ => hv, fun _ => h1⟩⟩

theorem same_out (A : Finset V) (v : V) (hv : v ∉ A) :
    ((G.neighborFinset v).filter (fun w => (w ∈ A ↔ v ∈ A))).card = dg G Aᶜ v := by
  unfold dg
  congr 1
  ext w
  simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_compl]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun hw => hv (h2.mp hw), h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, ⟨fun hw => absurd hw h1, fun hv' => absurd hv' hv⟩⟩

theorem friendly_of_good (h3 : G.IsRegularOfDegree 3) (A : Finset V) (hA : Good G A)
    (hAc : Good G Aᶜ) : IsFriendlyPartition G A := by
  refine ⟨hA.1, hAc.1, fun v => ?_⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := G.neighborFinset v)
    (fun w => (w ∈ A ↔ v ∈ A))
  have hdeg : (G.neighborFinset v).card = 3 := h3 v
  have h2 : 2 ≤ ((G.neighborFinset v).filter (fun w => (w ∈ A ↔ v ∈ A))).card := by
    by_cases hv : v ∈ A
    · rw [same_in G A v hv]
      exact hA.2 v hv
    · rw [same_out G A v hv]
      exact hAc.2 v (Finset.mem_compl.mpr hv)
  omega

/-- Two disjoint good sets give a partition into two good sets. -/
theorem exists_partition (h3 : G.IsRegularOfDegree 3) (A₀ B₀ : Finset V) (hA : Good G A₀)
    (hB : Good G B₀) (hd : Disjoint B₀ A₀) : ∃ A : Finset V, Good G A ∧ Good G Aᶜ := by
  classical
  obtain ⟨B, hBmem, hBmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun B : Finset V => Good G B ∧ Disjoint B A₀)) Finset.card
    ⟨B₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB, hd⟩⟩
  have hBg : Good G B ∧ Disjoint B A₀ := (Finset.mem_filter.mp hBmem).2
  have hsub : A₀ ⊆ Bᶜ := fun x hx =>
    Finset.mem_compl.mpr (fun hxB => Finset.disjoint_left.mp hBg.2 hxB hx)
  refine ⟨Bᶜ, ⟨?_, ?_⟩, by rw [compl_compl]; exact hBg.1⟩
  · obtain ⟨x, hx⟩ := hA.1
    exact ⟨x, hsub hx⟩
  · intro v hv
    have hvB : v ∉ B := Finset.mem_compl.mp hv
    by_cases hvA : v ∈ A₀
    · exact (hA.2 v hvA).trans (dg_mono G hsub v)
    · by_contra hlt
      have hsplit := dg_add_compl G B v
      rw [h3 v] at hsplit
      have hBv : 2 ≤ dg G B v := by omega
      have hgood : Good G (insert v B) := by
        refine ⟨⟨v, Finset.mem_insert_self v B⟩, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with hzv | hzB
        · rw [hzv]
          exact hBv.trans (dg_mono G (Finset.subset_insert _ _) _)
        · exact (hBg.1.2 z hzB).trans (dg_mono G (Finset.subset_insert _ _) _)
      have hdisj : Disjoint (insert v B) A₀ := by
        rw [Finset.disjoint_insert_left]
        exact ⟨hvA, hBg.2⟩
      have hmax := hBmax (insert v B)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood, hdisj⟩)
      rw [Finset.card_insert_of_notMem hvB] at hmax
      omega

/-- A cubic graph on at least 22 vertices has two disjoint good sets. -/
theorem exists_two (h3 : G.IsRegularOfDegree 3) (hn : 22 ≤ Fintype.card V) :
    ∃ A₀ B₀ : Finset V, Good G A₀ ∧ Good G B₀ ∧ Disjoint B₀ A₀ := by
  classical
  have hdeg : ∀ (Z : Finset V) (v : V), dg G Z v + dg G Zᶜ v = 3 := fun Z v => by
    rw [dg_add_compl]
    exact h3 v
  have hle3 : ∀ (Z : Finset V) (v : V), dg G Z v ≤ 3 := fun Z v => by
    have := hdeg Z v
    omega
  have hV : (Finset.univ : Finset V).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ]
    omega
  have huniv : Good G Finset.univ := by
    refine ⟨hV, fun z _ => ?_⟩
    rw [dg_univ, h3 z]
    norm_num
  obtain ⟨X, hXmem, hXmin⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun X : Finset V => Good G X)) Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huniv⟩⟩
  have hX : Good G X := (Finset.mem_filter.mp hXmem).2
  have hmin' : ∀ W : Finset V, W.Nonempty → 2 * W.card ≤ Pc G W → X.card ≤ W.card := by
    intro W hne hP
    obtain ⟨W', hsub, hg⟩ := exists_good_subset G W.card W rfl hne hP
    exact (hXmin W' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)).trans
      (Finset.card_le_card hsub)
  have hcompl : Xᶜ.card = Fintype.card V - X.card := Finset.card_compl X
  have hXle : X.card ≤ Fintype.card V := Finset.card_le_univ X
  have hmain : Xᶜ.Nonempty ∧ ∑ y ∈ Xᶜ, dg G X y ≤ Xᶜ.card := by
    by_cases hsmall : X.card ≤ 11
    · constructor
      · rw [← Finset.card_pos]
        omega
      · rw [sum_dg_comm G X Xᶜ]
        have hs : ∑ x ∈ X, dg G Xᶜ x ≤ X.card * 1 :=
          sum_le_const X _ 1 (fun x hx => by
            show dg G Xᶜ x ≤ 1
            have h1 := hdeg X x
            have h2 := hX.2 x hx
            omega)
        omega
    · have hbig : 12 ≤ X.card := by omega
      have hm2 : Pc G X ≤ 2 * X.card + 1 := by
        by_contra hcon
        have hPbig : 2 * X.card + 2 ≤ Pc G X := by omega
        by_cases hex : ∃ u ∈ X, dg G X u ≤ 2
        · obtain ⟨u, hu, hdu⟩ := hex
          have hPe := Pc_erase G X u hu
          have hcard := Finset.card_erase_of_mem hu
          have hne : (X.erase u).Nonempty := by
            rw [← Finset.card_pos]
            omega
          have := hmin' (X.erase u) hne (by omega)
          omega
        · obtain ⟨u, hu⟩ := hX.1
          have hall : ∀ x ∈ X, 3 ≤ dg G X x := by
            intro x hx
            by_contra hlt
            exact hex ⟨x, hx, by omega⟩
          have hsum : X.card * 3 ≤ Pc G X := const_le_sum X _ 3 hall
          have hdu : dg G X u ≤ 3 := hle3 X u
          have hPe := Pc_erase G X u hu
          have hcard := Finset.card_erase_of_mem hu
          have hne : (X.erase u).Nonempty := by
            rw [← Finset.card_pos]
            omega
          have := hmin' (X.erase u) hne (by omega)
          omega
      constructor
      · by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hall : ∀ x ∈ X, 3 ≤ dg G X x := by
          intro x hx
          have h1 := hdeg X x
          rw [hempty, dg_empty] at h1
          omega
        have hsum : X.card * 3 ≤ Pc G X := const_le_sum X _ 3 hall
        omega
      · have hb : ∀ y ∈ Xᶜ, dg G X y ≤ 1 := by
          intro y hy
          have hyX : y ∉ X := Finset.mem_compl.mp hy
          by_contra hcon
          exact claim_b G hle3 X hX hbig hmin' hm2 y hyX (by omega)
        have hs : ∑ y ∈ Xᶜ, dg G X y ≤ Xᶜ.card * 1 := sum_le_const Xᶜ _ 1 hb
        omega
  obtain ⟨hYne, hkey⟩ := hmain
  have hPY : Pc G Xᶜ + ∑ y ∈ Xᶜ, dg G X y = Xᶜ.card * 3 := by
    unfold Pc
    rw [← Finset.sum_add_distrib]
    exact sum_eq_const Xᶜ _ 3 (fun y _ => by
      show dg G Xᶜ y + dg G X y = 3
      have h1 := hdeg X y
      omega)
  obtain ⟨W, hsub, hg⟩ := exists_good_subset G Xᶜ.card Xᶜ rfl hYne (by omega)
  exact ⟨X, W, hX, hg,
    Finset.disjoint_left.mpr (fun w hw hwX => Finset.mem_compl.mp (hsub hw) hwX)⟩

theorem main_cubic (hn : 22 ≤ Fintype.card V) (h3 : G.IsRegularOfDegree 3) :
    ∃ A : Finset V, IsFriendlyPartition G A := by
  obtain ⟨A₀, B₀, hA, hB, hd⟩ := exists_two G h3 hn
  obtain ⟨A, hA1, hA2⟩ := exists_partition G h3 A₀ B₀ hA hB hd
  exact ⟨A, friendly_of_good G h3 A hA1 hA2⟩

end fin

end FriendlySol

theorem OMA.solution : OMA.R_opg_friendly_partitions_R1.H1 := by
  unfold OMA.R_opg_friendly_partitions_R1.H1
  refine ⟨22, ?_⟩
  intro V _ _ G _ hn h3
  exact FriendlySol.main_cubic G hn h3
