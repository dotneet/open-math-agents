import OMAReductions.R_oeis_a360633_R1_H2_R1_H2_R1

-- Step oeis-a360633.R1.H2.R1.H2.R1.H1
-- Credit: @dotneet
-- We use the right-hand discrepancy argument of @Valdemar1703.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6c5fe9f9496fd173cbfa293128f97908ff1a9867/reductions/oeis-a360633.R1.H2.R1.lean
--
-- Sweep the labels 2 through 90, allowing either choice for an
-- uncovered composite whenever the products remain distinct. Beyond
-- 90 the known products and the prime rule alone give enough control
-- of the excess of U over V. All cutoffs from 2 to 300 are checked.

namespace PrimeGreedy

open Nat Finset

-- Bit t of a row denotes the presence of product t. We retain products
-- beyond the current cutoff, since global injectivity applies to them too.
private def addRow (a : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: t => (1 <<< (a*b)) ||| addRow a t

-- A bit table for the primes below 300, checked by trial division below.
private def primeAt (n : ℕ) : Bool :=
  (15934017845547527751939463349734315575032128066792749677883109155917229132242220982347948 : ℕ).testBit n

-- A lower bound for the number of primes in [n,2n).
private def quota (n : ℕ) : ℕ :=
  if n ≤ 7 then 1 else if n ≤ 9 then 2 else if n ≤ 16 then 3 else
  if n ≤ 19 then 4 else if n ≤ 26 then 3 else if n ≤ 59 then 5 else
  if n ≤ 97 then 6 else if n ≤ 139 then 11 else if n ≤ 185 then 17 else
  if n ≤ 214 then 26 else if n ≤ 229 then 33 else if n ≤ 256 then 34 else
  if n ≤ 277 then 39 else if n ≤ 283 then 41 else if n ≤ 291 then 42 else
  if n ≤ 295 then 44 else if n ≤ 298 then 45 else 46

private def tail : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, n, _, d => decide (d ≤ quota n)
  | k+1, n, p, d =>
    decide (d ≤ quota n) &&
    tail k (n+1) p (if primeAt n then max 1 (d-1) else if p.testBit n then d else d+1)

-- At 54, separate the states into 16 groups by a function of U alone.
-- The partition controls memory. Each group is verified independently.
private def sweep (shard : ℕ) : ℕ → ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, n, u, v, p => tail (300-n) n p (u.length-v.length)
  | k+1, n, u, v, p =>
    (n == 54 && (u.map (fun a => a^3)).sum / 4 % 16 != shard) ||
    decide (u.length ≤ v.length + quota n) &&
    if p.testBit n then sweep shard k (n+1) u v p
    else
      let a := addRow n v
      let b := addRow n u
      let f := (p &&& a != 0) || sweep shard k (n+1) (n::u) v (p ||| a)
      let g := (p &&& b != 0) || sweep shard k (n+1) u (n::v) (p ||| b)
      if primeAt n then (if u.length ≤ v.length then f else g) else f && g

set_option maxRecDepth 12000 in
private theorem check0 : sweep 0 89 2 [1] [1] 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem check1 : sweep 1 89 2 [1] [1] 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem check2 : sweep 2 89 2 [1] [1] 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem check3 : sweep 3 89 2 [1] [1] 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem check4 : sweep 4 89 2 [1] [1] 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem check5 : sweep 5 89 2 [1] [1] 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem check6 : sweep 6 89 2 [1] [1] 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem check7 : sweep 7 89 2 [1] [1] 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem check8 : sweep 8 89 2 [1] [1] 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem check9 : sweep 9 89 2 [1] [1] 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem check10 : sweep 10 89 2 [1] [1] 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem check11 : sweep 11 89 2 [1] [1] 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem check12 : sweep 12 89 2 [1] [1] 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem check13 : sweep 13 89 2 [1] [1] 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem check14 : sweep 14 89 2 [1] [1] 2 = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem check15 : sweep 15 89 2 [1] [1] 2 = true := by decide +kernel

private theorem all_cases (q : ℕ) (hq : q < 16) : sweep q 89 2 [1] [1] 2 = true := by
  interval_cases q
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15

private def trial (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 25).all fun j =>
    (decide (j < 2 ∨ n < j^2)) || n % j != 0

private theorem trial_iff {n : ℕ} (hn : n < 600) : trial n = true ↔ n.Prime := by
  simp only [trial,Bool.and_eq_true,List.all_eq_true, List.mem_range,Bool.or_eq_true,
    decide_eq_true_eq,bne_iff_ne,Nat.prime_def_le_sqrt,Nat.le_sqrt',Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h,hj⟩
    refine ⟨h,fun j hj₂ hj' => ?_⟩
    have h₀ : j < 25 := by nlinarith
    exact (hj j h₀).resolve_left (by omega)
  · rintro ⟨h,hj⟩
    refine ⟨h,fun j _ => ?_⟩
    by_cases he : j < 2 ∨ n < j^2
    · exact Or.inl he
    · exact Or.inr (hj j (by omega) (by omega))

private theorem primeAt_iff {n : ℕ} (hn : n < 300) : primeAt n = true ↔ Nat.Prime n := by
  have h : ∀ t : Fin 300, primeAt t.val = trial t.val := by decide +kernel
  rw [← trial_iff (by omega : n < 600),h ⟨n,hn⟩]

-- For a ≤ n ≤ b use just the primes in [b,2a).
private def intervals : List (ℕ × ℕ × ℕ) :=
  [(2,3,1),(4,7,1),(8,9,2),(10,13,3),(14,16,3),(17,19,4),
    (20,26,3),(27,37,5),(38,59,5),(60,97,6),(98,139,11),(140,185,17),
    (186,214,26),(215,229,33),(230,256,34),(257,277,39),(278,283,41),(284,291,42),
    (292,295,44),(296,298,45),(299,300,46)]

set_option maxRecDepth 4096 in
private theorem interval_primes : intervals.all (fun abc =>
    decide (abc.2.2 ≤ ((Ico abc.2.1 (2*abc.1)).filter (fun n => trial n)).card)) := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem quota_bound {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 300) :
    quota n ≤ ((Ico n (2*n)).filter Nat.Prime).card := by
  have cert : ∀ t : Fin 301, 2 ≤ t.val → intervals.any (fun abc =>
      decide (abc.1 ≤ t.val ∧ t.val ≤ abc.2.1 ∧ quota t.val ≤ abc.2.2)) := by
    decide +kernel
  obtain ⟨⟨a,b,c⟩,hi,h⟩ := List.any_eq_true.mp (cert ⟨n,by omega⟩ hn)
  obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true h
  have hc := of_decide_eq_true (List.all_eq_true.mp interval_primes _ hi)
  refine h₃.trans (hc.trans (Finset.card_le_card ?_))
  intro p hp
  obtain ⟨hp,ht⟩ := mem_filter.mp hp
  have hm : p ∈ Ico n (2*n) := Ico_subset_Ico h₂ (Nat.mul_le_mul_left 2 h₁) hp
  have hpn := (mem_Ico.mp hm).2
  exact mem_filter.mpr ⟨hm,(trial_iff (by omega : p < 600)).mp ht⟩

/-- The information about the two axes used in the finite count. -/
private structure Direct (m : ℕ) (U V : Finset ℕ) : Prop where
  oneU : 1 ∈ U
  oneV : 1 ∈ V
  cov : ∀ n ∈ Ico 1 (2*m), ∃ a ∈ U, ∃ b ∈ V, a*b = n
  uniq : ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ U, ∀ e ∈ V, a*b = c*e → a = c ∧ b = e
  rule : ∀ p : ℕ, p.Prime → p < 2*m →
    (p ∈ U ↔ (U.filter (· < p)).card ≤ (V.filter (· < p)).card)

private def num (X : Finset ℕ) (n : ℕ) : ℕ := (X.filter (· < n)).card

variable {m n d p k : ℕ} {U V : Finset ℕ} {u v : List ℕ}

private theorem num_next (X : Finset ℕ) (n : ℕ) :
    num X (n+1) = num X n + if n ∈ X then 1 else 0 := by
  unfold num
  by_cases h : n ∈ X
  · have he : X.filter (· < n+1) = insert n (X.filter (· < n)) := by
      ext t
      simp only [mem_filter,mem_insert]
      by_cases e : t = n
      · simp [e,h]
      · rw [or_iff_right e]
        exact and_congr_right fun _ => by omega
    rw [he, if_pos h, card_insert_of_notMem (by simp)]
  · rw [if_neg h, Nat.add_zero]
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro t ht
    have : t ≠ n := by rintro rfl; contradiction
    omega

private theorem prime_in (D : Direct m U V) {q : ℕ} (h : q.Prime) (hq : q < 2*m) :
    q ∈ U ∨ q ∈ V := by
  obtain ⟨a,ha,b,hb,he⟩ := D.cov q (mem_Ico.mpr ⟨h.pos,hq⟩)
  have hdiv : a ∣ q := ⟨b,he.symm⟩
  rcases (Nat.dvd_prime h).mp hdiv with h₁|h₂
  · rw [h₁,Nat.one_mul] at he
    exact Or.inr (he ▸ hb)
  · exact Or.inl (h₂ ▸ ha)

private theorem missing (D : Direct m U V) (hn : 2 ≤ n) (hnU : n ∈ U) : n ∉ V := by
  intro hv
  have h := D.uniq n hnU 1 D.oneV 1 D.oneU n hv (by simp)
  omega

-- If the desired inequality failed, all the primes in [m,2m)
-- would be placed in V, contradicting the assumed discrepancy bound.
private theorem quota_suffices (D : Direct m U V)
    (h : num U m ≤ num V m + ((Ico m (2*m)).filter Nat.Prime).card) :
    num U m ≤ V.card := by
  by_contra! hbad
  let X := V.filter (· < m)
  let Y := (Ico m (2*m)).filter Nat.Prime
  have dis : Disjoint X Y := by
    refine disjoint_left.mpr ?_
    intro t hx hy
    exact (mem_filter.mp hx).2.not_ge (mem_Ico.mp (mem_filter.mp hy).1).1
  apply hbad.not_ge
  apply h.trans
  change X.card + Y.card ≤ V.card
  rw [← card_union_of_disjoint dis]
  apply Finset.card_le_card
  intro t ht
  rcases mem_union.mp ht with hx|hy
  · exact (mem_filter.mp hx).1
  obtain ⟨hi,hp⟩ := mem_filter.mp hy
  obtain ⟨hmt,htm⟩ := mem_Ico.mp hi
  rcases prime_in D hp htm with hu|hv
  · have hlow : num U m ≤ num U t :=
      card_le_card fun _ hh => mem_filter.mpr
        ⟨(mem_filter.mp hh).1, ((mem_filter.mp hh).2).trans_le hmt⟩
    exact (hbad.not_ge (hlow.trans (((D.rule t hp htm).mp hu).trans (card_filter_le _ _)))).elim
  · exact hv

private structure Axis (n : ℕ) (X : Finset ℕ) (xs : List ℕ) : Prop where
  nodup : xs.Nodup
  eq : xs.toFinset = X.filter (· < n)

private theorem Axis.mem {a : ℕ} (A : Axis n U u) : a ∈ u ↔ a ∈ U ∧ a < n := by
  rw [← List.mem_toFinset,A.eq,mem_filter]

private theorem Axis.card (A : Axis n U u) : num U n = u.length := by
  rw [num,← A.eq,List.toFinset_card_of_nodup A.nodup]

private theorem Axis.init (h₁ : 1 ∈ U) (h₂ : U ⊆ Ico 1 (2*m)) : Axis 2 U [1] := by
  refine ⟨by simp,?_⟩
  ext a
  simp only [List.mem_toFinset,List.mem_singleton,mem_filter]
  exact ⟨by rintro rfl; exact ⟨h₁,by decide⟩,fun h => by
    have := (mem_Ico.mp (h₂ h.1)).1
    omega⟩

private theorem Axis.add (A : Axis n U u) (h : n ∈ U) : Axis (n+1) U (n::u) := by
  refine ⟨List.nodup_cons.mpr ⟨fun hn => (A.mem.mp hn).2.false, A.nodup⟩,?_⟩
  ext t
  simp only [List.mem_toFinset,List.mem_cons,A.mem,mem_filter]
  by_cases e : t = n
  · simp [e,h]
  · rw [or_iff_right e]
    exact and_congr_right fun _ => by omega

private theorem Axis.skip (A : Axis n U u) (h : n ∉ U) : Axis (n+1) U u := by
  refine ⟨A.nodup, A.eq.trans (Finset.filter_congr ?_)⟩
  intro t ht
  have : t ≠ n := by rintro rfl; contradiction
  omega

private def Records (p : ℕ) (u v : List ℕ) : Prop :=
  ∀ t, p.testBit t = true ↔ ∃ a ∈ u, ∃ b ∈ v, a*b = t

private theorem Records.flip (R : Records p u v) : Records p v u := by
  intro t
  rw [R]
  constructor
  · rintro ⟨a,ha,b,hb,e⟩
    exact ⟨b,hb,a,ha,(Nat.mul_comm b a).trans e⟩
  · rintro ⟨b,hb,a,ha,e⟩
    exact ⟨a,ha,b,hb,(Nat.mul_comm a b).trans e⟩

private theorem row_iff {a t : ℕ} : (addRow a v).testBit t = true ↔ ∃ b ∈ v, a*b = t := by
  induction v with
  | nil => simp [addRow]
  | cons b v ih =>
    simp only [addRow, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft,
      Nat.testBit_two_pow, decide_eq_true_eq, ih, List.mem_cons]
    aesop

private theorem Records.add (R : Records p u v) (n : ℕ) :
    Records (p ||| addRow n v) (n::u) v := by
  intro t
  rw [Nat.testBit_or,Bool.or_eq_true,R,row_iff]
  simp only [List.mem_cons]
  constructor
  · rintro (⟨a,ha,hb⟩ | hb)
    · exact ⟨a,Or.inr ha,hb⟩
    · exact ⟨n,Or.inl rfl,hb⟩
  · rintro ⟨a,rfl|ha,hb⟩
    · exact Or.inr hb
    · exact Or.inl ⟨a,ha,hb⟩

private def InjectivePairs (U V : Finset ℕ) : Prop :=
  ∀ a ∈ U, ∀ b ∈ V, ∀ c ∈ U, ∀ e ∈ V, a*b = c*e → a = c ∧ b = e

private theorem InjectivePairs.flip (H : InjectivePairs U V) : InjectivePairs V U := by
  intro b hb a ha e he c hc h
  exact (H a ha b hb c hc e he ((Nat.mul_comm a b).trans (h.trans (Nat.mul_comm e c)))).symm

private theorem disjoint_row (H : InjectivePairs U V)
    (A : Axis n U u) (B : Axis n V v) (R : Records p u v) (h : n ∈ U) :
    p &&& addRow n v = 0 := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and,Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro hbad
  obtain ⟨hp,hr⟩ := Bool.and_eq_true _ _ |>.mp hbad
  obtain ⟨a,ha,b,hb,hab⟩ := (R t).mp hp
  obtain ⟨c,hc,hc'⟩ := row_iff.mp hr
  have h₁ := A.mem.mp ha
  have h₂ := H a h₁.1 b (B.mem.mp hb).1 n h c (B.mem.mp hc).1 (hab.trans hc'.symm)
  omega

private theorem occupied (D : Direct m U V) (A : Axis n U u) (B : Axis n V v)
    (R : Records p u v) {t : ℕ} (ht : n ≤ t) (hp : p.testBit t = true) :
    t ∉ U ∧ t ∉ V := by
  obtain ⟨a,ha,b,hb,hab⟩ := (R t).mp hp
  obtain ⟨ha,ha'⟩ := A.mem.mp ha
  obtain ⟨hb,hb'⟩ := B.mem.mp hb
  constructor
  · intro hu
    have := D.uniq a ha b hb t hu 1 D.oneV (by simpa using hab)
    omega
  · intro hv
    have := D.uniq a ha b hb 1 D.oneU t hv (by simpa using hab)
    omega

private theorem fresh (D : Direct m U V) (A : Axis n U u) (B : Axis n V v)
    (R : Records p u v) (hn : 2 ≤ n) (hn' : n < 2*m) (hp : p.testBit n ≠ true) :
    n ∈ U ∨ n ∈ V := by
  obtain ⟨a,ha,b,hb,he⟩ := D.cov n (mem_Ico.mpr ⟨by omega,hn'⟩)
  have ha' : a ≤ n := Nat.le_of_dvd (by omega) ⟨b,he.symm⟩
  have hb' : b ≤ n := Nat.le_of_dvd (by omega) ⟨a,(Nat.mul_comm b a |>.trans he).symm⟩
  by_cases h₁ : a = n
  · exact Or.inl (h₁ ▸ ha)
  by_cases h₂ : b = n
  · exact Or.inr (h₂ ▸ hb)
  exact (hp ((R n).mpr ⟨a,A.mem.mpr ⟨ha,by omega⟩,b,B.mem.mpr ⟨hb,by omega⟩,he⟩)).elim

private theorem at_cut (D : Direct m U V) (hm : 2 ≤ m) (hm' : m ≤ 300)
    (h : num U m ≤ num V m + quota m) : num U m ≤ V.card :=
  quota_suffices D (h.trans (Nat.add_le_add_left (quota_bound hm hm') _))

/-- After the exact sweep, bound the positive part of the discrepancy.
A prime takes the smaller side, a known product cannot be a label,
and any remaining composite can increase the excess by at most one. -/
private theorem tail_sound (D : Direct m U V) (hm : m ≤ 300)
    (hn : 2 ≤ n) (h₁ : n ≤ m) (h₂ : m ≤ n+k)
    (bound : num U n ≤ num V n + d)
    (blocked : ∀ a, n ≤ a → p.testBit a = true → a ∉ U)
    (cert : tail k n p d = true) : num U m ≤ V.card := by
  induction k generalizing n d with
  | zero =>
    rw [tail] at cert
    obtain rfl : n = m := by omega
    exact at_cut D hn hm (bound.trans (Nat.add_le_add_left (of_decide_eq_true cert) _))
  | succ k ih =>
    rw [tail,Bool.and_eq_true] at cert
    rcases h₁.eq_or_lt with h₁|h₁
    · subst n
      exact at_cut D hn hm (bound.trans (Nat.add_le_add_left (of_decide_eq_true cert.1) _))
    apply ih (n := n+1) (by omega) (by omega) (by omega) _
      (fun a ha => blocked a (by omega)) cert.2
    rw [num_next,num_next]
    by_cases hp : primeAt n = true
    · rw [if_pos hp]
      have hn' : n < 2*m := by omega
      have hprime := (primeAt_iff (by omega : n < 300)).mp hp
      by_cases hu : n ∈ U
      · have hle : num U n ≤ num V n := (D.rule n hprime hn').mp hu
        rw [if_pos hu]
        omega
      · have hv := (prime_in D hprime hn').resolve_left hu
        rw [if_neg hu, if_pos hv]
        omega
    · rw [if_neg hp]
      by_cases h : p.testBit n = true
      · rw [if_pos h, if_neg (blocked n le_rfl h)]
        omega
      · rw [if_neg h]
        split_ifs <;> omega

private def group (U : Finset ℕ) : ℕ :=
  ((U.filter (· < 54)).sum (fun a => a^3)) / 4 % 16

private theorem sweep_sound (D : Direct m U V) (hm : m ≤ 300) (hn : 2 ≤ n) (h₁ : n ≤ m)
    (A : Axis n U u) (B : Axis n V v) (R : Records p u v)
    (cert : sweep (group U) k n u v p = true) : num U m ≤ V.card := by
  induction k generalizing n u v p with
  | zero =>
    rw [sweep] at cert
    exact tail_sound D hm hn h₁ (by omega : m ≤ n+(300-n))
      (by rw [A.card,B.card]; omega) (fun _ ht hp => (occupied D A B R ht hp).1) cert
  | succ k ih =>
    have hguard : (n == 54 && (u.map (fun a => a^3)).sum / 4 % 16 != group U) = false := by
      by_cases he : n = 54
      · subst n
        rw [group,← A.eq,List.sum_toFinset _ A.nodup]
        simp
      · simp [he]
    rw [sweep,hguard,Bool.false_or,Bool.and_eq_true] at cert
    rcases h₁.eq_or_lt with he | he
    · subst n
      apply at_cut D hn hm
      rw [A.card,B.card]
      exact of_decide_eq_true cert.1
    have hnext := cert.2
    by_cases hp : p.testBit n = true
    · rw [if_pos hp] at hnext
      obtain ⟨hu,hv⟩ := occupied D A B R (le_refl n) hp
      exact ih (by omega) (by omega) (A.skip hu) (B.skip hv) R hnext
    rw [if_neg hp] at hnext
    have hprime (h : primeAt n = true) : n ∈ U ↔ u.length ≤ v.length := by
      rw [← A.card,← B.card]
      exact D.rule n ((primeAt_iff (by omega : n < 300)).mp h) (by omega)
    rcases fresh D A B R hn (by omega) hp with hu | hv
    · have hv := missing D hn hu
      have hc : ((p &&& addRow n v != 0) ||
          sweep (group U) k (n+1) (n::u) v (p ||| addRow n v)) = true := by
        by_cases h : primeAt n = true
        · simpa only [if_pos h, if_pos ((hprime h).mp hu)] using hnext
        · rw [if_neg h,Bool.and_eq_true] at hnext
          exact hnext.1
      rw [disjoint_row D.uniq A B R hu] at hc
      exact ih (by omega) (by omega) (A.add hu) (B.skip hv) (R.add n) (by simpa using hc)
    · have hu : n ∉ U := fun hu => missing D hn hu hv
      have hc : ((p &&& addRow n u != 0) ||
          sweep (group U) k (n+1) u (n::v) (p ||| addRow n u)) = true := by
        by_cases h : primeAt n = true
        · simpa only [if_pos h, if_neg (mt (hprime h).mpr hu)] using hnext
        · rw [if_neg h,Bool.and_eq_true] at hnext
          exact hnext.2
      rw [disjoint_row (InjectivePairs.flip D.uniq) B A R.flip hv] at hc
      exact ih (by omega) (by omega) (A.skip hu) (B.add hv) (R.flip.add n).flip (by simpa using hc)

private theorem result (m : ℕ) (hm : m ≤ 300) (U V : Finset ℕ)
    (hm' : 2 ≤ m) (hU : U ⊆ Ico 1 (2*m)) (hV : V ⊆ Ico 1 (2*m))
    (D : Direct m U V) : num U m ≤ V.card := by
  have start : Records 2 [1] [1] := by
    intro t
    rw [show 2 = (2:ℕ)^1 by rfl, Nat.testBit_two_pow]
    simp
  exact sweep_sound D hm (by decide : 2 ≤ 2) hm' (Axis.init D.oneU hU) (Axis.init D.oneV hV)
    start (all_cases (group U) (Nat.mod_lt _ (by decide)))

end PrimeGreedy

theorem OMA.solution : OMA.R_oeis_a360633_R1_H2_R1_H2_R1.H1 := by
  intro m hm U V hm' hU hV cover uniq rule
  obtain ⟨a,ha,b,hb,he⟩ := cover 1 (Finset.mem_Ico.mpr ⟨le_refl _,by omega⟩)
  have ha' : a = 1 := Nat.eq_one_of_mul_eq_one_left ((Nat.mul_comm b a).trans he)
  have hb' : b = 1 := Nat.eq_one_of_mul_eq_one_left he
  exact PrimeGreedy.result m hm U V hm' hU hV ⟨ha' ▸ ha,hb' ▸ hb,cover,uniq,rule⟩
