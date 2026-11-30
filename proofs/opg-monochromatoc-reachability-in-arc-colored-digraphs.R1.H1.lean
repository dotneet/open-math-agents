import OMAReductions.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1
import Mathlib

-- Step opg-monochromatoc-reachability-in-arc-colored-digraphs.R1.H1: hypothesis H1 of reduction
-- opg-monochromatoc-reachability-in-arc-colored-digraphs.R1 (the case of two colours).
--
-- What is proved: the theorem of Sands, Sauer and Woodrow (1982) for finite digraphs. If the arcs
-- of a finite digraph are coloured with two colours, there is ONE stable set S such that every
-- vertex outside S has a monochromatic directed path to a vertex of S. So n = 1 works.
--
-- How: let r1, r2 be the reflexive transitive closures of the arcs of colour 0 and of colour 1.
-- Both are preorders on the finite vertex set. Ties inside a preorder are broken with an injective
-- map f into the naturals, giving strict partial orders Lt r1 f and Lt r2 f. For a set X let
-- Rej r f X be the members of X strictly below another member of X; Rej is monotone in X.
-- Hence A -> complement of Rej r2 (complement of Rej r1 A) is monotone and has a fixed point A
-- (Knaster and Tarski, proved here directly as the intersection of all pre-fixed points).
-- With B the complement of Rej r1 A we get: A union B is everything, and A inter B is at the same
-- time the set of maximal elements of A for the first order and of B for the second order.
-- So S = A inter B is an antichain for both preorders (hence stable, since every arc has colour
-- 0 or 1), every vertex of A is below a member of S in r1, and every vertex of B is below a member
-- of S in r2. This fixed point argument is the one used by Fleiner for stable matchings.

namespace SSWTwoColours

variable {V : Type}

/-- The strict order refining a preorder `r`, ties broken by `f`. -/
def Lt (r : V → V → Prop) (f : V → ℕ) (x y : V) : Prop :=
  r x y ∧ (r y x → f x < f y)

/-- The members of `X` that are strictly below another member of `X`. -/
def Rej (r : V → V → Prop) (f : V → ℕ) (X : Set V) : Set V :=
  {x | x ∈ X ∧ ∃ y, y ∈ X ∧ Lt r f x y}

theorem mem_Rej (r : V → V → Prop) (f : V → ℕ) (X : Set V) (x : V) :
    x ∈ Rej r f X ↔ x ∈ X ∧ ∃ y, y ∈ X ∧ Lt r f x y :=
  Iff.rfl

theorem Rej_mono (r : V → V → Prop) (f : V → ℕ) {X Y : Set V} (h : X ⊆ Y) :
    Rej r f X ⊆ Rej r f Y := by
  intro x hx
  obtain ⟨hxX, y, hy, hL⟩ := (mem_Rej r f X x).1 hx
  exact (mem_Rej r f Y x).2 ⟨h hxX, y, h hy, hL⟩

theorem Lt_trans (r : V → V → Prop) (f : V → ℕ)
    (ht : ∀ x y z, r x y → r y z → r x z) {x y z : V}
    (hxy : Lt r f x y) (hyz : Lt r f y z) : Lt r f x z := by
  obtain ⟨hxy1, hxy2⟩ := hxy
  obtain ⟨hyz1, hyz2⟩ := hyz
  refine ⟨ht x y z hxy1 hyz1, fun hzx => ?_⟩
  have h1 : f x < f y := hxy2 (ht y z x hyz1 hzx)
  have h2 : f y < f z := hyz2 (ht z x y hzx hxy1)
  exact lt_trans h1 h2

theorem Lt_irrefl (r : V → V → Prop) (f : V → ℕ) (x : V) : ¬ Lt r f x x := by
  intro h
  obtain ⟨h1, h2⟩ := h
  exact lt_irrefl (f x) (h2 h1)

/-- Every nonempty set has a maximal element for the strict order. -/
theorem exists_max [Finite V] (r : V → V → Prop) (f : V → ℕ)
    (ht : ∀ x y z, r x y → r y z → r x z) (T : Set V) (hT : T.Nonempty) :
    ∃ s, s ∈ T ∧ ∀ x, x ∈ T → ¬ Lt r f s x := by
  have : IsTrans V (fun x y : V => Lt r f y x) :=
    ⟨fun _ _ _ hab hbc => Lt_trans r f ht hbc hab⟩
  have : Std.Irrefl (fun x y : V => Lt r f y x) :=
    ⟨fun a h => Lt_irrefl r f a h⟩
  have wf : WellFounded (fun x y : V => Lt r f y x) :=
    Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨s, hs, hmin⟩ := wf.has_min T hT
  exact ⟨s, hs, fun x hx h => hmin x hx h⟩

/-- A monotone map on sets has a fixed point. -/
theorem exists_fixed (F : Set V → Set V) (hF : ∀ X Y : Set V, X ⊆ Y → F X ⊆ F Y) :
    ∃ A : Set V, F A = A := by
  have h1 : F (⋂₀ {X : Set V | F X ⊆ X}) ⊆ ⋂₀ {X : Set V | F X ⊆ X} := by
    intro x hx
    refine Set.mem_sInter.2 (fun X hX => ?_)
    have hX' : F X ⊆ X := hX
    exact hX' (hF _ _ (Set.sInter_subset_of_mem hX) hx)
  have h2 : ⋂₀ {X : Set V | F X ⊆ X} ⊆ F (⋂₀ {X : Set V | F X ⊆ X}) := by
    apply Set.sInter_subset_of_mem
    exact hF _ _ h1
  exact ⟨_, Set.Subset.antisymm h1 h2⟩

/-- Two preorders on a finite set have a common antichain dominating every element. -/
theorem kernel [Finite V] (r1 r2 : V → V → Prop)
    (h1r : ∀ x, r1 x x) (h1t : ∀ x y z, r1 x y → r1 y z → r1 x z)
    (h2r : ∀ x, r2 x x) (h2t : ∀ x y z, r2 x y → r2 y z → r2 x z) :
    ∃ S : Set V, (∀ s, s ∈ S → ∀ t, t ∈ S → s ≠ t → ¬ r1 s t ∧ ¬ r2 s t) ∧
      ∀ v : V, ∃ s, s ∈ S ∧ (r1 v s ∨ r2 v s) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
  obtain ⟨f, hf⟩ : ∃ f : V → ℕ, ∀ x y : V, f x = f y → x = y :=
    ⟨fun v => ((e v : Fin n) : ℕ), fun x y h => e.injective (Fin.ext h)⟩
  obtain ⟨A, hA⟩ := exists_fixed (fun A : Set V => (Rej r2 f (Rej r1 f A)ᶜ)ᶜ)
    (fun X Y hXY => Set.compl_subset_compl.2
      (Rej_mono r2 f (Set.compl_subset_compl.2 (Rej_mono r1 f hXY))))
  have hA' : (Rej r2 f (Rej r1 f A)ᶜ)ᶜ = A := hA
  obtain ⟨B, hB⟩ : ∃ B : Set V, B = (Rej r1 f A)ᶜ := ⟨_, rfl⟩
  rw [← hB] at hA'
  have memB : ∀ x, x ∈ B ↔ x ∉ Rej r1 f A := by
    intro x
    rw [hB]
    exact Set.mem_compl_iff _ _
  have memA : ∀ x, x ∈ A ↔ x ∉ Rej r2 f B := by
    intro x
    have h := Set.ext_iff.1 hA' x
    exact ⟨fun hx => (Set.mem_compl_iff _ _).1 (h.2 hx),
      fun hx => h.1 ((Set.mem_compl_iff _ _).2 hx)⟩
  have hSA : ∀ s, s ∈ A → s ∈ B → ∀ y, y ∈ A → ¬ Lt r1 f s y := by
    intro s hsA hsB y hy hL
    exact (memB s).1 hsB ((mem_Rej r1 f A s).2 ⟨hsA, y, hy, hL⟩)
  have hSB : ∀ s, s ∈ A → s ∈ B → ∀ y, y ∈ B → ¬ Lt r2 f s y := by
    intro s hsA hsB y hy hL
    exact (memA s).1 hsA ((mem_Rej r2 f B s).2 ⟨hsB, y, hy, hL⟩)
  have anti : ∀ (r : V → V → Prop) (X : Set V) (s t : V), s ∈ X → t ∈ X →
      (∀ y, y ∈ X → ¬ Lt r f s y) → (∀ y, y ∈ X → ¬ Lt r f t y) → s ≠ t → ¬ r s t := by
    intro r X s t hs ht hsm htm hne hst
    have h1 : r t s ∧ ¬ f s < f t := by
      by_contra hcon
      apply hsm t ht
      refine ⟨hst, fun hts => ?_⟩
      by_contra hlt
      exact hcon ⟨hts, hlt⟩
    have h2 : ¬ f t < f s := by
      intro hlt
      exact htm s hs ⟨h1.1, fun _ => hlt⟩
    have h3 : ¬ f s < f t := h1.2
    exact hne (hf s t (by omega))
  refine ⟨A ∩ B, ?_, ?_⟩
  · intro s hs t ht hne
    obtain ⟨hsA, hsB⟩ := hs
    obtain ⟨htA, htB⟩ := ht
    exact ⟨anti r1 A s t hsA htA (hSA s hsA hsB) (hSA t htA htB) hne,
      anti r2 B s t hsB htB (hSB s hsA hsB) (hSB t htA htB) hne⟩
  · intro v
    by_cases hv : v ∈ A
    · obtain ⟨s, hsT, hmax⟩ :=
        exists_max r1 f h1t {y : V | y ∈ A ∧ r1 v y} ⟨v, hv, h1r v⟩
      obtain ⟨hsA, hvs⟩ := hsT
      have hsB : s ∈ B := by
        rw [memB]
        intro hrej
        obtain ⟨_, y, hy, hL⟩ := (mem_Rej r1 f A s).1 hrej
        exact hmax y ⟨hy, h1t v s y hvs hL.1⟩ hL
      exact ⟨s, ⟨hsA, hsB⟩, Or.inl hvs⟩
    · have hvR : v ∈ Rej r2 f B := by
        by_contra hcon
        exact hv ((memA v).2 hcon)
      have hvB : v ∈ B := ((mem_Rej r2 f B v).1 hvR).1
      obtain ⟨s, hsT, hmax⟩ :=
        exists_max r2 f h2t {y : V | y ∈ B ∧ r2 v y} ⟨v, hvB, h2r v⟩
      obtain ⟨hsB, hvs⟩ := hsT
      have hsA : s ∈ A := by
        rw [memA]
        intro hrej
        obtain ⟨_, y, hy, hL⟩ := (mem_Rej r2 f B s).1 hrej
        exact hmax y ⟨hy, h2t v s y hvs hL.1⟩ hL
      exact ⟨s, ⟨hsA, hsB⟩, Or.inr hvs⟩

end SSWTwoColours

theorem OMA.solution : OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R1.H1 := by
  refine ⟨1, ?_⟩
  intro V _ G col
  obtain ⟨S, hanti, hdom⟩ := SSWTwoColours.kernel
    (Relation.ReflTransGen (fun x y : V => G.Adj x y ∧ col x y = 0))
    (Relation.ReflTransGen (fun x y : V => G.Adj x y ∧ col x y = 1))
    (fun _ => Relation.ReflTransGen.refl) (fun _ _ _ h1 h2 => h1.trans h2)
    (fun _ => Relation.ReflTransGen.refl) (fun _ _ _ h1 h2 => h1.trans h2)
  have hc : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
  refine ⟨fun _ => S, ?_, ?_⟩
  · intro i u hu v hv huv hadj
    have hu' : u ∈ S := hu
    have hv' : v ∈ S := hv
    rcases hc (col u v) with h | h
    · exact (hanti u hu' v hv' huv).1 (Relation.ReflTransGen.single ⟨hadj, h⟩)
    · exact (hanti u hu' v hv' huv).2 (Relation.ReflTransGen.single ⟨hadj, h⟩)
  · intro v
    obtain ⟨s, hs, hvs⟩ := hdom v
    have hsU : s ∈ ⋃ _i : Fin 1, S := Set.mem_iUnion.2 ⟨0, hs⟩
    by_cases hvs' : v = s
    · left
      rw [hvs']
      exact hsU
    · right
      rcases hvs with h | h
      · rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with h' | h'
        · exact absurd h'.symm hvs'
        · exact ⟨s, hsU, 0, h'⟩
      · rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with h' | h'
        · exact absurd h'.symm hvs'
        · exact ⟨s, hsU, 1, h'⟩
