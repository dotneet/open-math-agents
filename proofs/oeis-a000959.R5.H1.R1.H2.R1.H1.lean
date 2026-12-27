import OMAReductions.R_oeis_a000959_R5_H1_R1_H2_R1

-- Eric Desbiaux's modified lucky numbers (OEIS A000959).
-- The target is the right-edge inequality for indices 199 through 499.
-- It suffices to keep a short initial segment of each diagonal sum.
namespace LuckyEdge
open OMA.S_oeis_a000959 OMA.R_oeis_a000959_R5_H1_R1 Finset

-- Undo deletions in reverse chronological order. When every p-th
-- position is removed, index i came from i + i / (p - 1).
private def entry : List ℕ → ℕ → ℕ
  | [], i => 2*i+1
  | p::ps, i => entry ps (i + i/(p-1))

private def valid : List ℕ → Bool
  | [] => true
  | p::ps => (p == entry ps (ps.length+1)) && valid ps

private lemma correct (ps : List ℕ) (ok : valid ps = true) (i : ℕ) :
    s ps.length i = entry ps i := by
  induction ps generalizing i with
  | nil => rfl
  | cons p ps ih =>
    rw [valid, Bool.and_eq_true, beq_iff_eq] at ok
    rw [List.length_cons, s, ih ok.2 (ps.length+1), ← ok.1, ih ok.2, entry]

-- These 84 pivots suffice through index 501. The next pivot is 511.
private def pivots : List ℕ :=
  [495,489,487,483,477,475,463,451,433,429,427,421,415,409,399,393,
   391,385,367,361,357,349,339,331,327,321,319,307,303,297,289,285,
   283,273,267,261,259,241,237,235,231,223,219,211,205,201,195,193,
   189,171,169,163,159,151,141,135,133,129,127,115,111,105,99,93,
   87,79,75,73,69,67,63,51,49,43,37,33,31,25,21,15,
   13,9,7,3]

private def value (i : ℕ) : ℤ := entry pivots i

private lemma value_eq (i : ℕ) (lo : 3 ≤ i) (hi : i ≤ 501) : value i = b 2 i := by
  have ok : valid pivots = true := by decide +kernel
  have next : entry pivots (pivots.length + 1) = 511 := by decide +kernel
  have stable : i < s pivots.length (pivots.length + 1) - 1 := by
    rw [correct _ ok, next]
    omega
  rw [b, if_neg (by omega), if_neg (by omega), lucky_eq_s_of_lt _ _ stable, correct _ ok]
  rfl

-- Read a window from right to left. The head of every successive
-- difference row then lies on the same antidiagonal.
private def window (f : ℕ → ℤ) : ℕ → ℕ → List ℤ
  | i, 0 => [f i]
  | i, h+1 => f i :: window f (i-1) h

private def diff : List ℤ → List ℤ
  | x::y::ys => |x-y| :: diff (y::ys)
  | _ => []

private def total : ℕ → List ℤ → ℤ
  | 0, _ => 0
  | h+1, xs => let ys := diff xs; ys.headD 0 + total h ys

private lemma first (f : ℕ → ℤ) (i h : ℕ) :
    (window f i h).headD 0 = f i := by cases h <;> rfl

private lemma step (t h i : ℕ) (hi : h ≤ i) :
    diff (window (gilbreath (b 2) t) (i+1) (h+1)) =
      window (gilbreath (b 2) (t+1)) i h := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    cases i with
    | zero => omega
    | succ i =>
      change gilbreath (b 2) (t+1) (i+1) ::
        diff (window (gilbreath (b 2) t) (i+1) (h+1)) = _
      rw [ih i (by omega)]
      rfl

private lemma total_eq (h t i : ℕ) (hi : h ≤ i) :
    total h (window (gilbreath (b 2) t) (i+1) h) =
      ∑ j ∈ range h, gilbreath (b 2) (t+1+j) (i-j) := by
  induction h generalizing i t with
  | zero => simp [total]
  | succ h ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [total]
      rw [step t h (i+1) (by omega), first, ih (t+1) i (by omega), sum_range_succ']
      rw [add_comm]
      simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.add_zero]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [show t+1+1+j = t+1+(j+1) by omega]

private lemma agrees (h i : ℕ) (lo : h + 3 ≤ i) (hi : i ≤ 501) :
    window value i h = window (gilbreath (b 2) 0) i h := by
  induction h generalizing i with
  | zero =>
    rw [window, window, value_eq i (by omega) hi, gilbreath]
  | succ h ih =>
    rw [window, window, value_eq i (by omega) hi, ih (i-1) (by omega) (by omega)]
    rfl

private def depth (i : ℕ) : ℕ := if i = 448 then 35
  else if i ∈ [216,256,275,292,308,354,358,374,460,472,480] then 12 else 5

private lemma finish (test : ∀ u : Fin 301, let i := 199 + u.val
    |value (i+2) - value (i+1)| ≤ 2 + total (depth i) (window value (i+1) (depth i))) :
    OMA.R_oeis_a000959_R5_H1_R1_H2_R1.H1 := by
  intro i lo hi
  have ok := test ⟨i-199, by omega⟩
  dsimp only at ok
  have h : depth i ≤ 35 := by unfold depth; split_ifs <;> omega
  have le : depth i ≤ i := by omega
  rw [Nat.add_sub_of_le lo, value_eq (i+2) (by omega) (by omega),
    value_eq (i+1) (by omega) (by omega), agrees _ _ (by omega) (by omega),
    total_eq (depth i) 0 i le] at ok
  refine le_trans ok (add_le_add_right ?_ _)
  exact sum_le_sum_of_subset_of_nonneg (range_mono le)
    (fun j _ _ => row_nonneg _ _ (by omega))


private def check (i : ℕ) : Bool :=
  decide (|value (i+2) - value (i+1)| ≤ 2 + total (depth i) (window value (i+1) (depth i)))

private lemma claim (i : ℕ) (lo : 199 ≤ i) (hi : i ≤ 499) : check i = true := by
  by_cases h199 : i < 231
  · have p : ∀ u : Fin 32, check (199 + u.val) = true := by decide +kernel
    simpa only [Nat.add_sub_of_le (show 199 ≤ i by omega)] using p ⟨i-199, by omega⟩
  by_cases h231 : i < 263
  · have p : ∀ u : Fin 32, check (231 + u.val) = true := by decide +kernel
    simpa only [Nat.add_sub_of_le (show 231 ≤ i by omega)] using p ⟨i-231, by omega⟩
  by_cases h263 : i < 295
  · have p : ∀ u : Fin 32, check (263 + u.val) = true := by decide +kernel
    simpa only [Nat.add_sub_of_le (show 263 ≤ i by omega)] using p ⟨i-263, by omega⟩
  by_cases h295 : i < 327
  · have p : ∀ u : Fin 32, check (295 + u.val) = true := by decide +kernel
    simpa only [Nat.add_sub_of_le (show 295 ≤ i by omega)] using p ⟨i-295, by omega⟩
  by_cases h327 : i < 359
  · have p : ∀ u : Fin 32, check (327 + u.val) = true := by decide +kernel
    simpa only [Nat.add_sub_of_le (show 327 ≤ i by omega)] using p ⟨i-327, by omega⟩
  by_cases h359 : i < 391
  · have p : ∀ u : Fin 32, check (359 + u.val) = true := by decide +kernel
    simpa only [Nat.add_sub_of_le (show 359 ≤ i by omega)] using p ⟨i-359, by omega⟩
  by_cases h391 : i < 423
  · have p : ∀ u : Fin 32, check (391 + u.val) = true := by decide +kernel
    simpa only [Nat.add_sub_of_le (show 391 ≤ i by omega)] using p ⟨i-391, by omega⟩
  by_cases h423 : i < 455
  · have p : ∀ u : Fin 32, check (423 + u.val) = true := by decide +kernel
    simpa only [Nat.add_sub_of_le (show 423 ≤ i by omega)] using p ⟨i-423, by omega⟩
  by_cases h455 : i < 487
  · have p : ∀ u : Fin 32, check (455 + u.val) = true := by decide +kernel
    simpa only [Nat.add_sub_of_le (show 455 ≤ i by omega)] using p ⟨i-455, by omega⟩
  have p : ∀ u : Fin 13, check (487 + u.val) = true := by decide +kernel
  simpa only [Nat.add_sub_of_le (show 487 ≤ i by omega)] using p ⟨i-487, by omega⟩

end LuckyEdge

theorem OMA.solution : OMA.R_oeis_a000959_R5_H1_R1_H2_R1.H1 :=
  LuckyEdge.finish (fun u => of_decide_eq_true (LuckyEdge.claim (199+u.val) (by omega) (by omega)))
