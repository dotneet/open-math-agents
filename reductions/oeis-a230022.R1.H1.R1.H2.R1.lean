import OMAReductions.R_oeis_a230022_R1_H1_R1

-- Reduction oeis-a230022.R1.H1.R1.H2.R1 of step oeis-a230022.R1.H1.R1.H2
-- Credit: @dotneet

/-!
A230022 (Zhi-Wei Sun, inequality (i)). Only the stronger concentration
condition of the parent reduction is at issue here.

Write c(u) for the number of blocks with u primes and W = ∑ min(c(u), L).
For 81 ≤ n ≤ 145 we prove the bound outright by counting only blocks
ending at or below 8600. No primality data or reference table is assumed.
For 146 ≤ n ≤ 10000 use three levels of the histogram: 1, M = ⌈L/2⌉, L.
The first two hypotheses are finite checks on their cardinalities.
Above 10000 use only the collision count ∑ c(u)^2, counting ordered
pairs, diagonal included. The proof works for arbitrary histograms.
-/

namespace OMA.R_oeis_a230022_R1_H1_R1_H2_R1
open Finset

-- Put the number of accepted occurrences of u in base-four digit u.
-- Having room in that digit rules out a carry to any other digit.
private lemma inc_digit (z i u : ℕ) (room : z / 4^i % 4 < 2) :
    (z+4^i) / 4^u % 4 = z / 4^u % 4 + (if i = u then 1 else 0) := by
  rcases lt_trichotomy i u with h | h | h
  · rw [if_neg h.ne, Nat.add_zero]
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ u from h)
    rw [ha, pow_add, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.add_div_right _ (by positivity)]
    rw [show (z / 4^i + 1) / 4 = z / 4^i / 4 by omega]
  · subst u
    rw [if_pos rfl, Nat.add_div_right _ (by positivity)]
    omega
  · rw [if_neg h.ne', Nat.add_zero]
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show u + 1 ≤ i from h)
    rw [ha, pow_add, pow_succ, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity)]
    omega

private lemma account (f : ℕ → ℕ) (s : ℕ → ℕ × ℕ) (init : s 0 = (0,0))
    (step : ∀ k, s (k+1) =
      if (s k).1 / 4^(f k) % 4 < 2 then ((s k).1 + 4^(f k), (s k).2+1) else s k)
    (n a : ℕ) (le : a ≤ n) :
    (s a).2 ≤ ∑ u ∈ (range n).image f, min (((range n).filter fun k => f k = u).card) 2 := by
  let R := (range n).image f
  have paid : ∀ j, j ≤ n → (s j).2 = ∑ u ∈ R, ((s j).1 / 4^u % 4) := by
    intro j hj
    induction j with
    | zero => simp [init]
    | succ j ih =>
      have mem : f j ∈ R := mem_image_of_mem f (mem_range.mpr hj)
      rw [step]
      split_ifs with h
      · simp only [inc_digit _ _ _ h, sum_add_distrib, sum_ite_eq, if_pos mem, ih (by omega)]
      · exact ih (by omega)
  have cap (j u : ℕ) :
      (s j).1 / 4^u % 4 ≤ min (((range j).filter fun k => f k = u).card) 2 := by
    induction j with
    | zero => simp [init]
    | succ j ih =>
      have outside : j ∉ (range j).filter (fun k => f k = u) := by simp
      rw [step, range_add_one, filter_insert]
      by_cases h : (s j).1 / 4^(f j) % 4 < 2
      · simp only [if_pos h, inc_digit _ _ _ h]
        by_cases hj : f j = u
        · rw [if_pos hj, if_pos hj, card_insert_of_notMem outside]
          rw [hj] at h
          omega
        · simpa only [if_neg hj, Nat.add_zero] using ih
      · rw [if_neg h]
        split_ifs
        · rw [card_insert_of_notMem outside]
          omega
        · exact ih
  rw [paid a le]
  apply sum_le_sum
  intro u _
  exact (cap a u).trans (min_le_min_right _ (card_le_card (filter_subset_filter _ (range_mono le))))

private lemma trial_spec (trial : ℕ → ℕ → ℕ → Bool)
    (base : ∀ n d, trial n 0 d = true)
    (step : ∀ n t d, trial n (t+1) d =
      (decide (n < d*d) || (n % d != 0 && trial n t (d+1))))
    (n t d : ℕ) (h : n.sqrt < d+t) :
    trial n t d = true ↔ ∀ m, d ≤ m → m ≤ n.sqrt → ¬ m ∣ n := by
  induction t generalizing d with
  | zero =>
    rw [base]
    exact iff_of_true rfl (by intros; omega)
  | succ t ih =>
    rw [step, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne,
      ih (d+1) (by omega), show n % d ≠ 0 ↔ ¬d ∣ n from Nat.dvd_iff_mod_eq_zero.not.symm]
    rw [show n < d*d ↔ n.sqrt < d from not_le.symm.trans (Nat.le_sqrt.symm.not.trans not_le)]
    constructor
    · rintro (small | ⟨nd,rest⟩) m hd hm
      · omega
      rcases hd.eq_or_lt with rfl | lt
      · exact nd
      · exact rest m lt hm
    · intro H
      rcases lt_or_ge n.sqrt d with lt | le
      · exact Or.inl lt
      exact Or.inr ⟨H d le_rfl le, fun m hm => H m (by omega)⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 6000000 in
private lemma initial (n : ℕ) (lo : 80 < n) (hi : n ≤ 145) :
    let f (k : ℕ) := Nat.primeCounting ((k+1)*n) - Nat.primeCounting (k*n)
    let t := (n-2).sqrt
    let L := max 2 (t/4)
    L*t < ∑ u ∈ (range n).image f, min (((range n).filter fun k => f k = u).card) L := by
  let trial := fun n : ℕ => Nat.rec (motive := fun _ => ℕ → Bool)
    (fun _ => true) (fun _ rec d => decide (n < d*d) || (n % d != 0 && rec (d+1)))
  let fast := fun k : ℕ => decide (2 ≤ k) && trial k k 2
  let pc := Nat.rec (motive := fun _ => ℕ) 0 (fun i v => v + if fast (i+1) then 1 else 0)
  have spec (k : ℕ) : fast k = true ↔ k.Prime := by
    have := Nat.sqrt_le_self k
    simp only [fast, Bool.and_eq_true, decide_eq_true_eq, trial_spec trial
      (fun _ _ => rfl) (fun _ _ _ => rfl) k k 2 (by omega), Nat.prime_def_le_sqrt]
  have correct (k : ℕ) : pc k = Nat.primeCounting k := by
    induction k with
    | zero => exact Nat.primeCounting_zero.symm
    | succ k ih =>
      change pc k + (if fast (k+1) then 1 else 0) = Nat.count Nat.Prime (k+1+1)
      simp only [ih, Nat.primeCounting, Nat.primeCounting', Nat.count_succ, spec]
  let run := fun (n : ℕ) => Nat.rec (motive := fun _ => ℕ × ℕ) (0,0) (fun i s =>
    let a := 4^(pc ((i+1)*n) - pc (i*n))
    if s.1 / a % 4 < 2 then (s.1 + a, s.2+1) else s)
  have check : ∀ i : Fin 65,
      let m := i.val+81
      2*(m-2).sqrt < (run m (min m (8600/m))).2 := by
    unfold run pc fast trial
    decide +kernel
  let f (k : ℕ) := pc ((k+1)*n) - pc (k*n)
  have a : 2*(n-2).sqrt < (run n (min n (8600/n))).2 := by
    simpa only [Nat.sub_add_cancel (show 81 ≤ n by omega)] using check ⟨n-81, by omega⟩
  have b := account f (run n) rfl (fun _ => rfl) n (min n (8600/n)) (min_le_left _ _)
  have hs : (n-2).sqrt < 12 := Nat.sqrt_lt.mpr (by omega)
  have hL : max 2 ((n-2).sqrt/4) = 2 := by omega
  simpa only [hL, f, correct] using a.trans_le b

private lemma tiers {R : Finset ℕ} {c : ℕ → ℕ} {t M L : ℕ}
    (pos : ∀ u ∈ R, 1 ≤ c u) (m : 1 ≤ M) (ml : M ≤ L)
    (top : t + 1 ≤ (R.filter fun u => L ≤ c u).card + L)
    (bottom : M*t + (L-M)*(L-1) < R.card + (M-1)*(R.filter fun u => M ≤ c u).card) :
    L*t < ∑ u ∈ R, min (c u) L := by
  have levels : R.card + (M-1)*(R.filter fun u => M ≤ c u).card +
      (L-M)*(R.filter fun u => L ≤ c u).card ≤ ∑ u ∈ R, min (c u) L := by
    calc
      _ = ∑ u ∈ R, (1 + (if M ≤ c u then M-1 else 0) +
                           (if L ≤ c u then L-M else 0)) := by
        simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul]
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro u hu
        have := pos u hu
        split_ifs <;> omega
  have adj := Nat.mul_le_mul_left (L-M) (show t ≤ (R.filter fun u => L ≤ c u).card + (L-1) by omega)
  rw [Nat.mul_add] at adj
  have e : L*t = M*t + (L-M)*t := by rw [← Nat.add_mul, Nat.add_sub_of_le ml]
  omega

-- A quadratic minorant of the capped frequency. Above the cap this is
-- precisely the nonnegativity of (n - t*x)^2, expressed over the naturals.
private lemma quadratic (n t L x : ℕ) (bound : 2*L*t ≤ n) :
    (2*L*t*n)*x ≤ n^2 * min x L + (L*t^2)*x^2 := by
  rcases le_total x L with h | h
  · rw [min_eq_left h]
    apply le_trans _ (Nat.le_add_right _ _)
    rw [pow_two]
    exact Nat.mul_le_mul_right x (Nat.mul_le_mul_right n bound)
  · rw [min_eq_right h]
    have hsq : 2*n*(t*x) ≤ n^2+(t*x)^2 := by
      have h' : 2*(n:ℤ)*(↑(t*x:ℕ)) ≤ (n:ℤ)^2 + (↑(t*x:ℕ):ℤ)^2 := by
        nlinarith [sq_nonneg ((n:ℤ) - ↑(t*x:ℕ))]
      exact_mod_cast h'
    nlinarith only [Nat.mul_le_mul_left L hsq]

private lemma collision {R : Finset ℕ} {c : ℕ → ℕ} {n t L : ℕ}
    (total : ∑ u ∈ R, c u = n) (tp : 0 < t) (lp : 0 < L)
    (bound : 2*L*t ≤ n) (second : t * (∑ u ∈ R, (c u)^2) < n^2) :
    L*t < ∑ u ∈ R, min (c u) L := by
  have a := sum_le_sum (s := R) (fun u _ => quadratic n t L (c u) bound)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, total] at a
  have strict := Nat.mul_lt_mul_of_pos_left second (Nat.mul_pos lp tp)
  by_contra! h
  nlinarith only [a, strict, Nat.mul_le_mul_left (n^2) h]

private lemma truncated {f : ℕ → ℕ} {n t L : ℕ}
    (S : Finset ℕ) (mass : L*t < ∑ u ∈ (range n).image f,
      min (((range n).filter fun k => f k = u).card) L) :
    L*t + (∑ u ∈ S, (((range n).filter fun k => f k = u).card - L)) < n := by
  let c (u : ℕ) := ((range n).filter fun k => f k = u).card
  let R := (range n).image f
  let U := R ∪ S
  have total : ∑ u ∈ U, c u = n := by
    simpa only [card_range] using (card_eq_sum_card_fiberwise
      (show ((range n : Finset ℕ) : Set ℕ).MapsTo f U from
        fun k hk => mem_union_left _ (mem_image_of_mem f hk))).symm
  have le := sum_le_sum_of_subset (show R ⊆ U from subset_union_left (s₂ := S))
    (f := fun u => min (c u) L)
  have le' := sum_le_sum_of_subset (show S ⊆ U from subset_union_right (s₁ := R))
    (f := fun u => c u - L)
  have split : (∑ u ∈ U, min (c u) L) + (∑ u ∈ U, (c u - L)) = n := by
    rw [← sum_add_distrib, ← total]
    apply sum_congr rfl
    intro i _
    omega
  exact (Nat.add_lt_add_of_lt_of_le (mass.trans_le le) le').trans_eq split

/-- There are at least t − (L − 1) different counts occurring L times or more. -/
def H1 : Prop :=
  ∀ n : ℕ, 145 < n → n ≤ 10000 →
    let f (k : ℕ) := Nat.primeCounting ((k+1)*n) - Nat.primeCounting (k*n)
    let t := (n-2).sqrt
    let L := max 2 (t/4)
    let c (u : ℕ) := ((range n).filter fun k => f k = u).card
    t + 1 ≤ (((range n).image f).filter fun u => L ≤ c u).card + L

/-- The first and middle levels pay for the missing upper levels. -/
def H2 : Prop :=
  ∀ n : ℕ, 145 < n → n ≤ 10000 →
    let f (k : ℕ) := Nat.primeCounting ((k+1)*n) - Nat.primeCounting (k*n)
    let R := (range n).image f
    let t := (n-2).sqrt
    let L := max 2 (t/4)
    let M := (L+1)/2
    let c (u : ℕ) := ((range n).filter fun k => f k = u).card
    M*t + (L-M)*(L-1) < R.card + (M-1)*(R.filter fun u => M ≤ c u).card

/-- A single second moment bound, with no quantification over sets of counts. -/
def H3 : Prop :=
  ∀ n : ℕ, 10000 < n →
    let f (k : ℕ) := Nat.primeCounting ((k+1)*n) - Nat.primeCounting (k*n)
    let c (u : ℕ) := ((range n).filter fun k => f k = u).card
    (n-2).sqrt * (∑ u ∈ (range n).image f, (c u)^2) < n^2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a230022_R1_H1_R1.H2 := by
  intro high low tail n hn S
  let f (k : ℕ) := Nat.primeCounting ((k+1)*n) - Nat.primeCounting (k*n)
  let R := (range n).image f
  let t := (n-2).sqrt
  let L := max 2 (t/4)
  let c (u : ℕ) := ((range n).filter fun k => f k = u).card
  have ht : 8 ≤ t := Nat.le_sqrt.mpr (by omega)
  have hl : 2 ≤ L := le_max_left _ _
  apply truncated (f := f) (n := n) (t := t) (L := L)
  by_cases init : n ≤ 145
  · exact initial n hn init
  by_cases small : n ≤ 10000
  · have hp : ∀ u ∈ R, 1 ≤ c u := by
      intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      exact card_pos.mpr ⟨i, mem_filter.mpr ⟨hi,rfl⟩⟩
    exact tiers (M := (L+1)/2) hp (by omega) (by omega) (high n (by omega) small)
      (low n (by omega) small)
  · have total : ∑ u ∈ R, c u = n := by
      simpa only [card_range] using (card_eq_sum_card_fiberwise
        (show ((range n : Finset ℕ) : Set ℕ).MapsTo f R from
          fun k hk => mem_image_of_mem f hk)).symm
    have b : 2*L*t ≤ n := by
      have hs : t*t ≤ n-2 := Nat.le_sqrt.mp (show t ≤ (n-2).sqrt from le_rfl)
      exact (Nat.mul_le_mul_right t (show 2*L ≤ t by unfold L; omega)).trans (by omega)
    exact collision total (by omega) (by omega) b (tail n (by omega))

end OMA.R_oeis_a230022_R1_H1_R1_H2_R1
