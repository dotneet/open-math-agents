import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
A unitary perfect number with twelve distinct prime factors must equal Wall's
known example. The proof orders its prime powers by value. At each prefix it
bounds the least remaining component, enumerates the possibilities, and
eliminates every continuation except the next component of Wall's number.

The product formula for unitary divisors comes from the merged Erdős 1052 R2
proof by @adammcarter and @ubuwaits. The residual obstruction modulo three
extends the parity argument for simple factors 3 and 5 used by @adammcarter
and @Denyven in the earlier ten-factor work (PRs 15968 and 73186).
-/

namespace TwelveEulerProduct
-- The following unitary-divisor product formula and prime-power factorization
-- lemmas are from @adammcarter's accepted reduction R1 for this problem.
-- Membership in the set of all unitary divisors of n (n itself included).
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm


end TwelveEulerProduct

section

namespace TenSearch

structure St where
  A : ℕ
  B : ℕ
  lo : ℕ
  used : ℕ
deriving DecidableEq, Repr

def next (s : St) (p y : ℕ) : St :=
  let a := s.A * (y+1)
  let b := s.B * y
  let g := a.gcd b
  ⟨a/g,b/g,y+1,s.used*p⟩

def forced (s : St) : Finset ℕ :=
  if 2 ∣ s.used then s.A.primeFactors else insert 2 s.A.primeFactors

def blocked (k : ℕ) (s : St) : Bool :=
  decide (s.B ≤ s.A ∨ s.A.gcd s.used ≠ 1 ∨ k < (forced s).card ∨
    (2 ∣ s.used ∧ ¬ 2 ^ k ∣ s.B))

end TenSearch

end

section

namespace TenSearch

abbrev val (v : ℕ × ℕ) : ℕ := v.1 ^ v.2

structure Possible (s : St) (xs : List (ℕ × ℕ)) : Prop where
  posA : 0 < s.A
  posB : 0 < s.B
  cop : s.A.Coprime s.B
  entries : ∀ u ∈ xs, u.1.Prime ∧ 0 < u.2 ∧ (u.1 = 2 → 8 ≤ u.2)
  sorted : xs.Pairwise (fun u v => val u < val v)
  nodup : (xs.map Prod.fst).Nodup
  lower : ∀ u ∈ xs, s.lo ≤ val u
  unused : ∀ u ∈ xs, ¬ u.1 ∣ s.used
  binary : ¬ 2 ∣ s.used → 2 ∈ xs.map Prod.fst
  balance : s.A * (xs.map (fun u => val u + 1)).prod = s.B * (xs.map val).prod

end TenSearch

end

section

open Finset

/- Extract the ordered prime-power components of every unitary perfect number with at least ten distinct prime factors. -/

namespace ComponentData
open TwelveEulerProduct
abbrev odds (n : ℕ) := n.primeFactors.erase 2
abbrev weight (n t p : ℕ) := (1+p^n.factorization p).factorization t

lemma balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p^n.factorization p) = 2*n := by
  rw [← sum_udiv_eq_prod hn.2.ne']
  exact (sum_udiv_of_isUnitaryPerfect hn).2

lemma val_sum {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (t : ℕ) :
    ∑ p ∈ n.primeFactors, weight n t p = (2:ℕ).factorization t + n.factorization t := by
  have h := congrArg (fun x : ℕ => x.factorization t) (balance hn)
  simpa only [Nat.factorization_prod (fun p (_ : p ∈ n.primeFactors) => by positivity :
    ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0), Finsupp.finsetSum_apply,
      Nat.factorization_mul two_ne_zero hn.2.ne',Finsupp.add_apply] using h

lemma odd_entry {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ odds n) :
    p.Prime ∧ 3 ≤ p ∧ 1 ≤ n.factorization p := by
  obtain ⟨hne,hm⟩ := mem_erase.mp hp
  have pp := Nat.prime_of_mem_primeFactors hm
  have := pp.two_le
  exact ⟨pp,by omega, pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)⟩

lemma weight_pos {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ odds n) :
    1 ≤ weight n 2 p := by
  obtain ⟨pp,p3,_⟩ := odd_entry hn hp
  apply Nat.prime_two.factorization_pos_of_dvd (by positivity)
  obtain ⟨s,h⟩ := (pp.odd_of_ne_two (by omega)).pow (n:=n.factorization p)
  exact ⟨s+1,by omega⟩

theorem binary_exponent_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card ≤ n.factorization 2 + 2 := by
  have hc : n.primeFactors.card ≤ (odds n).card+1 := by
    by_cases h : 2 ∈ n.primeFactors
    · rw [odds,card_erase_of_mem h]
      omega
    · simp [odds,erase_eq_of_notMem h]
  have v := val_sum hn 2
  rw [Nat.prime_two.factorization_self] at v
  have lb := Finset.sum_le_sum (s:=odds n) (f:=fun _ => 1) (g:=weight n 2) fun q hq => weight_pos hn hq
  simp only [sum_const,smul_eq_mul,mul_one] at lb
  have ub : (∑ q ∈ odds n,weight n 2 q) ≤ ∑q ∈ n.primeFactors,weight n 2 q :=
    Finset.sum_le_sum_of_subset (Finset.erase_subset ..)
  omega

theorem sorted_components_exact {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hten : 10 ≤ n.primeFactors.card) :
    ∃ xs : List (ℕ × ℕ), xs.length = n.primeFactors.card ∧
      xs.Pairwise (fun u v => u.1^u.2 < v.1^v.2) ∧
      (xs.map Prod.fst).Nodup ∧
      (∀ u ∈ xs, u.1.Prime ∧ 0 < u.2 ∧ (u.1 = 2 → 8 ≤ u.2)) ∧
      2 ∈ xs.map Prod.fst ∧ (xs.map (fun v => v.1^v.2 + 1)).prod =
        2 * (xs.map (fun v => v.1^v.2)).prod ∧
        (∀ u ∈ xs, n.factorization u.1 = u.2) ∧
        (∀ p ∈ n.primeFactors, (p,n.factorization p) ∈ xs) := by
  classical
  let c (p : ℕ) := p ^ n.factorization p
  let B := n.primeFactors.image c
  let ys := B.sort (· ≤ ·)
  let pair (y : ℕ) := (y.minFac,n.factorization y.minFac)
  let xs := ys.map pair
  have he {p : ℕ} (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have fac {p : ℕ} (hp : p ∈ n.primeFactors) : (c p).minFac = p :=
    (Nat.prime_of_mem_primeFactors hp).pow_minFac (he hp).ne'
  have hcinj : Set.InjOn c (n.primeFactors : Set ℕ) := by
    intro p hp q hq h
    exact (fac hp).symm.trans ((congrArg Nat.minFac h).trans (fac hq))
  have source {y : ℕ} (hy : y ∈ ys) : ∃ p ∈ n.primeFactors, c p = y := by
    exact mem_image.mp ((B.mem_sort _).mp hy)
  have restore {y : ℕ} (hy : y ∈ ys) : (pair y).1 ^ (pair y).2 = y := by
    obtain ⟨p,hp,rfl⟩ := source hy
    simp [pair,fac hp,c]
  have unmap : xs.map (fun u => u.1^u.2) = ys := by
    change (ys.map pair).map _ = ys
    rw [List.map_map]
    exact (List.map_congr_left (g:=id) (fun _ hy => restore hy)).trans (List.map_id ys)
  have hlen : xs.length = n.primeFactors.card := by simp [xs,ys,B,card_image_of_injOn hcinj]
  have hmono : xs.Pairwise (fun u v => u.1 ^ u.2 < v.1 ^ v.2) := by
    have h : (xs.map (fun u => u.1^u.2)).Pairwise (· < ·) := by
      rw [unmap]
      exact B.sortedLT_sort.pairwise
    exact List.pairwise_map.mp h
  have hbase {u : ℕ × ℕ} (hu : u ∈ xs) : u.1 ∈ n.primeFactors ∧ n.factorization u.1=u.2 := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
    obtain ⟨p,hp,rfl⟩ := source hy
    simpa [pair, fac hp] using hp
  have hnodup : (xs.map Prod.fst).Nodup := by
    change (xs.map Prod.fst).Pairwise (· ≠ ·)
    apply List.pairwise_map.mpr
    apply hmono.imp_of_mem
    intro u v hu hv h refusal
    obtain ⟨_,eu⟩ := hbase hu
    obtain ⟨_,ev⟩ := hbase hv
    change u.1=v.1 at refusal
    rw [← eu,← ev,refusal] at h
    exact (lt_irrefl _ h)
  have a8 : 8 ≤ n.factorization 2 := by
    have bound := binary_exponent_bound hn
    omega
  have two : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have two_pair : pair (c 2) ∈ xs :=
    List.mem_map.mpr ⟨c 2,(B.mem_sort _).mpr (mem_image_of_mem _ two),rfl⟩
  refine ⟨xs,hlen,hmono,hnodup,?_,?_,?_,fun u hu => (hbase hu).2,?_⟩
  · intro u hu
    obtain ⟨hp,eu⟩ := hbase hu
    exact ⟨Nat.prime_of_mem_primeFactors hp,eu ▸ he hp,fun two' => by
      rw [← eu,two']; exact a8⟩
  · exact List.mem_map.mpr ⟨_,two_pair,show (c 2).minFac=2 from fac two⟩
  · have hs (g : ℕ → ℕ) : (ys.map g).prod = ∏p∈n.primeFactors,g (c p) := by
      rw [← List.prod_toFinset g (B.sort_nodup _)]
      simp only [sort_toFinset]
      exact prod_image hcinj
    have hplus : xs.map (fun v => v.1^v.2+1) = ys.map (fun y => y+1) := by
      exact (List.map_map (f:=fun u : ℕ × ℕ => u.1^u.2) (g:=fun y => y+1)).symm.trans (congrArg (List.map (fun y => y+1)) unmap)
    rw [hplus,unmap,hs]
    have hp : ys.prod = n := by
      have hh := hs id
      simpa [c,prod_primeFactors_pow_self hn.2.ne'] using hh
    rw [hp]
    simpa [c,add_comm] using ComponentData.balance hn
  · intro p hp
    exact List.mem_map.mpr ⟨c p,(B.mem_sort _).mpr (mem_image_of_mem _ hp), by simp [pair,fac hp]⟩

end ComponentData

namespace TenSearch

theorem components_of_card_ge {n:ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hten : 10 ≤ n.primeFactors.card) :
    ∃ xs : List (ℕ×ℕ), xs.length=n.primeFactors.card ∧ Possible ⟨1,2,2,1⟩ xs ∧
      (∀ u ∈ xs, n.factorization u.1 = u.2) ∧
      (∀ p ∈ n.primeFactors, (p,n.factorization p) ∈ xs) := by
  obtain ⟨xs,len,sorted,nodup,entries,two,bal,exps,cover⟩ := ComponentData.sorted_components_exact hn hten
  refine ⟨xs,len,⟨by decide,by decide,by decide,entries,sorted,nodup,?_,?_,fun _ => two,?_⟩,exps,cover⟩
  · intro u hu
    obtain ⟨pp,ep,_⟩ := entries u hu
    exact (pp.two_le.trans (Nat.le_of_dvd (pow_pos pp.pos _) (dvd_pow_self u.1 ep.ne')))
  · intro u hu
    exact (entries u hu).1.not_dvd_one
  · simpa only [one_mul] using bal

end TenSearch

end

section

/- Search certificates that admit only a specified list of prime-power components. -/

namespace TenSearch

def ComponentPath (gate : ℕ → St → (ℕ × ℕ) → Prop) (s : St) : List (ℕ × ℕ) → Prop
  | [] => True
  | py :: tail => gate tail.length s py ∧ ComponentPath gate (next s py.1 py.2) tail

end TenSearch

end

section

namespace TenSearch

theorem possible_next {s : St} {p e : ℕ} {xs : List (ℕ × ℕ)}
    (h : Possible s ((p,e)::xs)) : Possible (next s p (p^e)) xs := by
  let a := s.A * (p^e + 1)
  let b := s.B * p^e
  let g := a.gcd b
  have pp := (h.entries (p,e) (by simp)).1
  have pv : 0 < p^e := pow_pos pp.pos e
  have hA : 0 < a := Nat.mul_pos h.posA (Nat.zero_lt_succ _)
  have hB : 0 < b := Nat.mul_pos h.posB pv
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b hA
  have ha : a/g*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb : b/g*g=b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hm := List.pairwise_cons.mp h.sorted
  have hn := List.nodup_cons.mp h.nodup
  constructor
  · change 0 < a/g
    exact Nat.div_pos (Nat.le_of_dvd hA (Nat.gcd_dvd_left a b)) hg
  · change 0 < b/g
    exact Nat.div_pos (Nat.le_of_dvd hB (Nat.gcd_dvd_right a b)) hg
  · change (a/g).Coprime (b/g)
    exact Nat.coprime_div_gcd_div_gcd hg
  · intro u hu
    exact h.entries u (List.mem_cons_of_mem _ hu)
  · exact hm.2
  · exact hn.2
  · intro u hu
    exact hm.1 u hu
  · intro u hu hd
    change u.1 ∣ s.used*p at hd
    have qpr := (h.entries u (List.mem_cons_of_mem _ hu)).1
    rcases qpr.dvd_mul.mp hd with hq | hq
    · exact h.unused u (List.mem_cons_of_mem _ hu) hq
    · have eq := (Nat.prime_dvd_prime_iff_eq qpr pp).mp hq
      exact hn.1 (eq ▸ List.mem_map_of_mem (f := Prod.fst) hu)
  · intro hnone
    change ¬ 2 ∣ s.used * p at hnone
    have noOld : ¬2 ∣ s.used := fun hd => hnone (dvd_mul_of_dvd_left hd _)
    have hmemb := h.binary noOld
    simp only [List.map_cons, List.mem_cons] at hmemb
    rcases hmemb with eq | hmemb
    · exact False.elim (hnone (dvd_mul_of_dvd_right (show 2 ∣ p by rw [← eq]) _))
    · exact hmemb
  · change (a/g) * (xs.map (fun u => val u+1)).prod = (b/g) * (xs.map val).prod
    apply Nat.eq_of_mul_eq_mul_right hg
    have eq := h.balance
    simp only [List.map_cons,List.prod_cons] at eq
    calc
      a / g * (xs.map (fun u => val u+1)).prod * g = a * (xs.map (fun u => val u+1)).prod := by rw [Nat.mul_right_comm,ha]
      _ = b * (xs.map val).prod := by simpa only [a,b,val,Nat.mul_assoc] using eq
      _ = b / g * (xs.map val).prod * g := by rw [Nat.mul_right_comm (b / g) _ g,hb]

theorem excludes {check guard : ℕ → St → Bool} {choices : ℕ → St → List (ℕ × ℕ)}
    (zero : ∀ s, check 0 s = true → s.A ≠ s.B)
    (step : ∀ k s, check (k+1) s = true → blocked (k+1) s = false →
       ∀ py ∈ choices (k+1) s, check k (next s py.1 py.2) = true)
    (guarded : ∀ k s, check (k+1) s = true → blocked (k+1) s = false → guard (k+1) s = true)
    (live : ∀ {k s xs}, Possible s xs → xs.length = k+1 → blocked (k+1) s = false)
    (cover : ∀ {k s p e xs}, Possible s ((p,e)::xs) → xs.length=k →
       blocked (k+1) s = false → guard (k+1) s = true → (p,p^e) ∈ choices (k+1) s)
    {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs) (hn : check xs.length s = true) : False := by
  induction xs generalizing s with
  | nil =>
    exact zero s hn (by simpa using h.balance)
  | cons row xs ih =>
    obtain ⟨p,e⟩ := row
    have hb := live h (k:=xs.length) rfl
    have hm := cover h (k:=xs.length) rfl hb (guarded xs.length s hn hb)
    exact ih (possible_next h) (step xs.length s hn hb (p,p^e) hm)

end TenSearch

end

section

namespace TenSearch

def admissible (s : St) (p y : ℕ) : Bool :=
  decide (s.lo ≤ y ∧ 2 ≤ y ∧ ¬ p ∣ s.used ∧ (p ≠ 2 ∨ 256 ≤ y))

def candidateAt (s : St) (y : ℕ) : List (ℕ × ℕ) :=
  let p := y.minFac
  if admissible s p y && p ^ Nat.log p y == y then [(p,y)] else []

def forcedPowers (s : St) (hi : ℕ) (p : ℕ) : List (ℕ × ℕ) :=
  ((List.range (Nat.log p hi + 1)).filterMap fun e =>
    let y := p ^ e
    if admissible s p y && y ≤ hi then some (p,y) else none)

def enumerate (smooth : List ℕ → ℕ → List ℕ) (k hi : ℕ) (s : St) : List (ℕ × ℕ) :=
  let f := forced s
  let ps := f.sort (· ≤ ·)
  let fixed := ps.flatMap (forcedPowers s hi)
  if k ≤ f.card then fixed
  else if k = f.card+1 then
    let sup := (f ∪ s.B.primeFactors).sort (· ≤ ·)
    fixed ++ (smooth sup (hi+1)).flatMap (fun z => candidateAt s (z-1))
  else
    (List.range' s.lo (hi+1-s.lo)).flatMap (candidateAt s)

end TenSearch

end

section

namespace USmooth

def products : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | p :: ps, b => (List.range (Nat.log p b + 1)).flatMap fun e =>
      let a := p^e
      (products ps (b/a)).map (a * ·)

theorem mem_products {ps : List ℕ} {b z : ℕ} (hz : 0 < z) (hb : z ≤ b)
    (hp : ∀ p ∈ ps, Nat.Prime p) (hs : ∀ q : ℕ, q.Prime → q ∣ z → q ∈ ps) :
    z ∈ products ps b := by
  induction ps generalizing z b with
  | nil =>
    have he : z = 1 := by
      by_contra hn
      obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hn
      simpa using hs q hq hd
    simp [he, products]
  | cons p ps ih =>
    have hprime : p.Prime := hp p (by simp)
    let a := p ^ z.factorization p
    let r := z / a
    have ha : 0 < a := pow_pos hprime.pos _
    have hprod : a * r = z := Nat.ordProj_mul_ordCompl_eq_self z p
    have hr : 0 < r := Nat.ordCompl_pos p hz.ne'
    have hra : r ≤ b / a := (Nat.le_div_iff_mul_le ha).mpr (by simpa [Nat.mul_comm r a, hprod] using hb)
    have hrem : r ∈ products ps (b/a) := by
      apply ih hr hra (fun q hq => hp q (by simp [hq]))
      intro q hq hd
      have hdz : q ∣ z := hd.trans (Nat.ordCompl_dvd z p)
      rcases List.mem_cons.mp (hs q hq hdz) with he | ht
      · subst q
        exact ((Nat.not_dvd_ordCompl hprime hz.ne') hd).elim
      · exact ht
    have he : z.factorization p < Nat.log p b + 1 := by
      apply Nat.lt_succ_of_le
      apply Nat.le_log_of_pow_le hprime.one_lt
      exact (Nat.le_of_dvd hz (Nat.ordProj_dvd z p)).trans hb
    apply List.mem_flatMap.mpr
    exact ⟨z.factorization p, List.mem_range.mpr he, List.mem_map.mpr ⟨r,hrem,hprod⟩⟩

end USmooth

end

section

namespace TenSearch

def floorVal (p e lo : ℕ) := p ^ max e (Nat.clog p lo)

def upperVals (req : List (ℕ × ℕ)) (free lo : ℕ) :=
  req.map (fun v => floorVal v.1 v.2 lo) ++ List.replicate free lo

end TenSearch

end

section

namespace TenSearch

def req (s : St) := ((forced s).sort (· ≤ ·)).map (fun p =>
  (p, max (if p = 2 then 8 else 1) (s.A.factorization p)))

def boundAllows (f : List (ℕ × ℕ)) (free x : ℕ) (s : St) : Bool :=
  let vs := upperVals f free x
  decide (s.B * vs.prod ≤ s.A * (vs.map (·+1)).prod)

def upperOK (k hi : ℕ) (s : St) : Bool :=
  !boundAllows (req s) (k-(req s).length) (hi+1) s

def bisect (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel+1, lo, hi =>
    if hi ≤ lo then hi
    else
      let m := (lo+hi+1)/2
      if test m then bisect test fuel m hi else bisect test fuel lo (m-1)

def upper (k : ℕ) (s : St) : ℕ :=
  let f := req s
  let test := fun x => boundAllows f (k-f.length) x s
  if !test s.lo then s.lo-1
  else
    let cap := max s.lo ((2^k-1)*s.A/(s.B-s.A)+1)
    bisect test (Nat.log2 cap+2) s.lo cap

end TenSearch

end

section

namespace TenSearch

def choices (k : ℕ) (s : St) : List (ℕ × ℕ) :=
  if k = 1 then candidateAt s (s.A/(s.B-s.A))
  else enumerate USmooth.products k (upper k s) s

def guard (k : ℕ) (s : St) : Bool := k == 1 || upperOK k (upper k s) s

def run : ℕ → St → Bool
  | 0,s => s.A != s.B
  | k+1,s => blocked (k+1) s || (guard (k+1) s &&
      (choices (k+1) s).all (fun py => run k (next s py.1 py.2)))

def initial : St := ⟨1,2,2,1⟩

end TenSearch

end

section

/- Recover the original unitary perfect number when all components are forced along a path. -/

namespace TenSearch

theorem path_matches {gate : ℕ → St → (ℕ × ℕ) → Prop}
    (cover : ∀ {s p e xs py}, Possible s ((p,e)::xs) → gate xs.length s py → (p,p^e)=py)
    {path xs : List (ℕ × ℕ)} {s : St} (hp : ComponentPath gate s path)
    (h : Possible s xs) (len : xs.length=path.length) :
    xs.map (fun u => (u.1,val u)) = path := by
  induction path generalizing s xs with
  | nil => simpa using List.length_eq_zero_iff.mp len
  | cons py path ih =>
    cases xs with
    | nil => simp at len
    | cons row xs =>
      obtain ⟨p,e⟩ := row
      have ltail : xs.length=path.length := by simpa using len
      have step := cover h (ltail ▸ hp.1)
      subst py
      simp only [List.map_cons, val, List.cons.injEq, true_and]
      exact ih hp.2 (possible_next h) ltail

theorem component_product {s : St} {n : ℕ} {xs : List (ℕ × ℕ)}
    (hn : Erdos1052.IsUnitaryPerfect n) (h : Possible s xs)
    (exps : ∀ u∈xs, n.factorization u.1 = u.2)
    (complete : ∀ p∈n.primeFactors, (p,n.factorization p)∈xs) :
    (xs.map val).prod = n := by
  have eq : (xs.map Prod.fst).toFinset = n.primeFactors := by
    ext p
    constructor
    · intro hp
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, exps u hu]
      exact (h.entries u hu).2.1.ne'
    · intro hp
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,complete _ hp,rfl⟩)
  have rep : (xs.map val) = (xs.map Prod.fst).map (fun p => p^n.factorization p) := by
    rw [List.map_map]
    exact List.map_congr_left fun u hu => by simp [val,exps u hu]
  rw [rep, ← List.prod_toFinset _ h.nodup, eq]
  exact (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm

theorem number_of_path {gate : ℕ → St → (ℕ × ℕ) → Prop}
    (cover : ∀ {s p e xs py}, Possible s ((p,e)::xs) → gate xs.length s py → (p,p^e)=py)
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hge : 10 ≤ n.primeFactors.card)
    {path : List (ℕ × ℕ)} (hlen : n.primeFactors.card = path.length)
    (certificate : ComponentPath gate initial path) : n = (path.map Prod.snd).prod := by
  obtain ⟨xs,len,h,exps,complete⟩ := components_of_card_ge hn hge
  have hmatch := path_matches cover certificate h (len.trans hlen)
  rw [← hmatch, List.map_map]
  exact (component_product hn h exps complete).symm

end TenSearch

end

section

namespace TwelveUPN
def path : List (ℕ × ℕ) :=
  [(3,3),(7,7),(11,11),(13,13),(19,19),(37,37),(79,79),(109,109),
   (157,157),(313,313),(5,625),(2,262144)]
end TwelveUPN

end

section

/- Evaluation of the product on Wall's complete twelve-component path. -/

namespace TwelveUPN
open TenSearch

theorem known_of_path {gate : ℕ → St → (ℕ × ℕ) → Prop}
    (cover : ∀ {s p e xs py}, Possible s ((p,e)::xs) → gate xs.length s py → (p,p^e)=py)
    (cert : ComponentPath gate initial path) {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hc : n.primeFactors.card = 12) :
    n = 146361946186458562560000 := by
  have len : n.primeFactors.card = path.length := hc.trans (by decide)
  have ep : (path.map Prod.snd).prod = 146361946186458562560000 := by decide +kernel
  exact (number_of_path cover hn (by omega) len cert).trans ep

end TwelveUPN

end

section

namespace TenSearch.Fast

def minFacAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel+1, k =>
    if n < k*k then n
    else if n % k = 0 then k
    else minFacAux n fuel (k+2)

def minFac (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 else minFacAux n n 3

theorem minFacAux_eq (n fuel k : ℕ) (bound : n < k+fuel) :
    minFacAux n fuel k = n.minFacAux k := by
  induction fuel generalizing k with
  | zero =>
    have hk : 0 < k := by omega
    have hn : n < k*k := lt_of_lt_of_le (by omega : n < k) (Nat.le_mul_of_pos_right _ hk)
    rw [Nat.minFacAux]
    simp [minFacAux,hn]
  | succ fuel ih =>
    rw [Nat.minFacAux]
    simp only [minFacAux, ← Nat.dvd_iff_mod_eq_zero]
    split
    · rfl
    · split
      · rfl
      · exact ih (k+2) (by omega)

@[simp] theorem minFac_eq (n : ℕ) : minFac n = n.minFac := by
  rw [minFac,Nat.minFac_eq]
  simp only [← Nat.dvd_iff_mod_eq_zero]
  split
  · rfl
  · exact minFacAux_eq n n 3 (by omega)

end TenSearch.Fast

end

section

namespace TenSearch.Fast

def trialPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,
  67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,
  167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257]

private theorem trial_covers : ∀ j : Fin 258, 2 ≤ j.val → minFac j.val = j.val →
    j.val ∈ trialPrimes := by decide +kernel

def trial (n : ℕ) : List ℕ → ℕ
  | [] => minFac n
  | p::ps =>
    if p*p > n then n else if n%p = 0 then p else trial n ps

private theorem trial_correct (n : ℕ) (hn : 2 ≤ n) (ps : List ℕ)
    (hs : ps.Pairwise (· < ·)) (ht : ∀ p ∈ ps, 2 ≤ p)
    (hc : n.minFac ∈ ps ∨ (∀ p ∈ ps, p < n.minFac)) :
    trial n ps = n.minFac := by
  induction ps with
  | nil => simp [trial]
  | cons p ps ih =>
    obtain ⟨ord, tailOrd⟩ := List.pairwise_cons.mp hs
    have hlo : p ≤ n.minFac := by
      rcases hc with h|h
      · rcases List.mem_cons.mp h with eq|mem
        · omega
        · exact (ord _ mem).le
      · exact le_of_lt (h _ List.mem_cons_self)
    simp only [trial]
    split
    · by_cases h : n.Prime
      · exact h.minFac_eq.symm
      · have b := Nat.minFac_sq_le_self (by omega : 0 < n) h
        have a := Nat.mul_le_mul hlo hlo
        rw [sq] at b
        omega
    · split
      · rename_i hd
        exact Nat.le_antisymm hlo (Nat.minFac_le_of_dvd (ht _ List.mem_cons_self)
          (Nat.dvd_iff_mod_eq_zero.mpr hd))
      · rename_i hd
        refine ih tailOrd (fun q hq => ht q (List.mem_cons_of_mem _ hq)) ?_
        rcases hc with h|h
        · rcases List.mem_cons.mp h with hh|hh
          · exact False.elim (hd (Nat.dvd_iff_mod_eq_zero.mp (hh ▸ Nat.minFac_dvd n)))
          · exact Or.inl hh
        · exact Or.inr (fun q hq => h q (List.mem_cons_of_mem _ hq))

def minFacTable (n : ℕ) : ℕ :=
  if n < 2 then minFac n else trial n trialPrimes

@[simp] theorem minFacTable_eq (n : ℕ) : minFacTable n = n.minFac := by
  rw [minFacTable]
  split
  · exact minFac_eq _
  · rename_i hn
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    apply trial_correct n (by omega)
    · decide +kernel
    · decide +kernel
    · by_cases h : n.minFac < 258
      · exact Or.inl (trial_covers ⟨_,h⟩ hp.two_le ((minFac_eq _).trans hp.minFac_eq))
      · have hmax : ∀ q ∈ trialPrimes, q < 258 := by decide +kernel
        exact Or.inr (fun q hq => (hmax q hq).trans_le (by omega))

end TenSearch.Fast

end

section

namespace TenSearch.Fast

/- Each 9-bit record encodes one odd number. A zero marks the number itself;
the high bit marks a proper prime power, and the low byte holds a small factor. -/
def factorWord : Nat := 0x183426030381406000000c0a07019b41a030f84406000280c9e2b018141603000a406e90380c22050182c86030287406000000c0e1f018000a031d81c06050000c000b018012a030001406070880c0a000185c0e034b800060d0280c00830181546030380006000580cca050184dbe030293c060b0000c00530181c0a037880006050380c1a1101800da030001406610e80c0a0d0180000030581c06000280c2e47018146a030016406071280c2605018340e0302800063d6280c00710182c0a030384c06050000c00070180000030001406110b80c0a0b0181c00030680006350280c16000181400030003406130000c0e050180000030281c06000580c4a97018ec0a030007c06050000c2243018000e030e81406c10680c0a000180000030382c064f0280c00070181400030580006670880c1a050181d6a03028ac06000380d4e0d018440a03001ac06053280c0e000182c3a030001406000000c0a8b018345e031480006070280c000b018140e0300000061d0000c1605018949e030280006000980c7a070185c0a0306bc406050580c6a000181c000372814060b0380c0a000190c22030000006d30280c0eef0181400030f81c060d2480c00050199452030284c06070680c763d018000a035180006052c80c2e1f0180016030381406470000c0a070182c00030000006130280c220d01814fe03129b406000380c00050180026030280006000b80c0e00018340a030001c06050880c00000187c1a030001406070580c0a00018440e0309ba4060b0280c5ead01814e20303a5406000f80df605018d400030282c06001d80c00110181c0a030585c06050380c922b01800000308814060d0000c0a000184c16030b81c06250280c521d0181400030011c06070980c3e05018000e0302800063b5f80c1a0b01a2c0a0303b9406051280c1607018002e030001406830000c0a490181cd6030000006710280dde3501814000300044060b0000c0e0501acc1a030281c062f1480c22e3018000a030002c06050000d2a0001a740e030581406131580c0a1701800000303834061d0280c00070181416032980006000000c2e050181c3e03028ec060d0380c0025019840a031e80006050680c0e0b019ac00030981406004580c0a110193c00030007406070280c1a13018140e030880006000580c560501924000302800060b0000c3a07018000a032c8f406053680d12000181c22031781406a70380c0a1f018001a03058ac06110280c0e0001814c2031481c06002780c000501800160302ad406070e80d827f0182c0a030b83406050000c26000180086030381406000000c0a0701874a6030004c060d0280c16000181400030020c06000380dc605018002e0302800062b0580c0e000199c0a031281c06050000c1a0001844ca030001406070000c0a0d018000e030002c06000280c00000181456030389406290000c0005018340003028d406000000c3e170181c0a030880006050380ce2000182c00030001406000000c0a130180000030681c06000280d2e0b0181422030003406073380c1605018000e030280006110000d16000184c0a03038a406050580c0007018015a0300014060b0680c0a000181c00030004406170280cd6430181400030002c06e54480c0e050180000030281c06005180c260d018000a030000006057880c7a00019fc0e030001406000880c0a000182c00030398406000280c0007018141a030b80006000000c3a050181c000302a9c06130380c1600018000a0306a5c06051480c0e11018ac26030001406000580c0a25018d42e0308afc06070280c001f018140e0300000060d0e80d66050185c00030282c06b50680ca60701a240a030580006057480cce130181c00030001406110380c0a0001b7c16030016406000280c0e0d018158e030001c06001d80c00050184c00030284406072180c2e0b018340a030000006050980c161d018f41a030381407fb2480c0a070180000030000006470280c0000018149e0306a74060b0380c2605019c400030283406000000c0e00018440a031a81c06050000c3e00019b47a030581406077180c0a00018000e031280006ef0280c00110181416030387c06132980c00050182c00030285c066b5a80c1a000181c0a030009406050380c860b0180052030b81406003080c0a0001a0c22030001c062b0280c0095018140003098ec06070580c9205018000e030291c060b0000c001301ba40a030387406056f80c0007018003e030681406250000c0a000181c00030583406000280c22890181400031d80006350000c0e050180016030281c060d0980c00490182c0a032380006050680c0017018000e030f81406673280c0a0b0184400030380006000280c16070181400031580006005980c00050181c00030284c06c50380c5211018740a034aa8c06050000c0e000183516030881406000b80c0a2b019641a030002c06070280cc22f018140e03059fc06170000c00050187c22030294c069d0000c0007019940a030003406050000c00000181d4e0363814063d0380c0a00019248e030985c060d0280c0e0b0181486033681c06000680c1605018ac00030280006070000c2200018940a030000006050580c1a610193c000303814060b1e80c0a070184c3a030000006000280c0000018142e030002c06b30380d5a050183400030287c061d1780c0e000185c0a030001c06051a80dca000180016030001406070000c0a110182c0e03069b406000280c003b01814000303834062f0000c000501800000302874061f0000c16000181c0a031480006050380c2ef10180022030001406130580c0a65018003e033381c060b0280c76c7018142603000ac06070000c1a05018000e030282c067f0b80c000d018000a030384406056980c000701800e2030981406170e80c0a3d0181c16030f80006a30280dbe13018141a034b80006250000c0e0501874d6030281c06000880c000b018000a030685c06050000c1667018440e030001406001280c0a000194c000303b1406000280c00070181400031a800060b0000c00050181c56030280006000380c00e50187c0a030882c06050000c0e8b0190c2e030581406000000c0a00018f400030004c06070280c4a0d018140e030038c06890000c00050182cb2030280006110000c0007018340a030000006050000c520b0181c1a031581406000380c0a17018bc26037784406000280c0e000181400030681c061d0580c22050180000030283406073680c002b018000a030987c06050000c005301800000303814060d0880c0a0701894ca03058ec06000280c00a70181400037487406470380d8a050180016030280006172480c0e2f0182c0a030001c06050000c3a0d018a400033081406070980c0a0b018ac0e0308b0406830280c1600018143e030385c06000000c5e05018001a03029c406000580c26000181c0a030b8d406050380c006b01b1c00030681406113380c0a9d01ab49e037181c06000280c00290181400030590c06070000c000501a2c0e0302844060d0000c6a0001ad40a030391c06050680c22070182c26031481406001780c0a000181c76030025406000280c1a0b0181400030000006000880c0e050180000030281c06000000cd617018440a030e80006050580c0013018340e0323814060b2980c0a7f018ec1a0303800063d0280c00070181452035182c06000f80cb2050181c00030280006430380c0000018000a032783406050980c0e000180016030001406290000c0a6d0182c22030019406070280d1200018140e03000bc06110680c260501800000302a0c06000000c1607018000a030004c06050000c1a000181c00030001406000380c0a0d01800560317874060b0280c0e25018148e030b81c06134b80d7e050183400030282c06070000c3a00019240a030580006050880cca0001801e20303814061f6280c0a070184416030699c06000280c7a000181400030983406df0380c00050185c3e030280006c10e80c0e0b018000a034181c06050000c16ad0180092030881406070680c0a00018740e030014c06000280c001701815660303800060b1480c1a05018bc22030280006000980c2e0d0181c0a030002c06050380c000001964000305814066b1d80c0a1d01835ca030001c06000280c26000181416031284406070b80d16050182c0e030284c06000000c2200018ac0a030380006054480c0007018013a0300014063b2780c0a2f0181c00030000006130280c000001814000324800060d0580c0e050184426030281c060b0680cc200018000a035680006056080c5e00018000e030b814061d0000c0a1101bbdbe030380006250280c0007018147a030880006a70000d2e050181c16030292406000380c3e000182c0a035aa2c06051280c0e59019941a030001406e90000c0a0b0184d06030007c06070280c1661018140e03068d406000980c3a0501a8c52030283406000580c9e07018000a030004406055f80c00170181c00031d814060d0380c0a0001a5400030002c061f0280c0e000181400030581c06d30e80c000501b8c00030280006070880c1a250194c0a030000006050000c000d0182c00030381406130b80c0a070180000033680006000280c000b018142603358f406170380c1605018001a03028a406470000c0e00018000a030881c06050580c001d0189476030681406071a80c0a00018000e034e83406000280c52130181422030382c06000000c0005019844a0302800060d0000c00000181c0a033390c06050380c00000184c16030001406bf0000c0a000182c00031581c06000280c1a00018142e030000006070000c2205018000e0302800064f1480c16890185c0a03039fc06050f80c260701835a6033281406000580c0a000181c1a030004c060b0280d82b30181400030009406001e80c0e050180000030281c06000000c9235018000a030583406050000c2e11018bc0e030001406430000c0a9501800160303800060d0280c3a070181400030007c06000680c00050181ce2030280006250380c000b018000a030980006050000c0e490180001034481406111580c0a0d0180086030000006070280c0000018140e0314800060b0000c7a0501834000302844066d0000c00070184c0a035382c06050000c22000181c3e030581406000380c0a000180000030680006000280c0e000181416033081c06710880c4a050182c8e0302b9406072980c261d018440a030016406051d80d060b0199c2e0303814067f0680c0a070180000030e8ac06350280c00110181400032180006290380c1a05018012e0302800060b0000c0e0d0191c0a030001c06051780c004f0180026030001406070000c0a17018340e030580006000280cb2df018141a0303afc06110000c2e050187c160302800061d3380c00000181c0a03068a406050380c0013018004a0300014069d0f80c0a0b01800fe030001c06000280c166b01814560345a8c06070000c52050184c0e030287406170580dd200018000a03038ec06050880c6a070180000036981406000000c0a470181c00031282c06000280c000d0181400030585c06000000c0e050193c00030281c06000000c0011018340a030b84c06051480dc6000182c0e030881406000e80c0a00018018e0303ab406610280c8e07018154e030699406130000c16050181c220302834061f0380c008b018000a030000006050580c0e000185c000300014060b0000c0a00018003e032992406070280c0000018140e030982c06000000c0005018d45e03028f406001280c1a07019640a030000006053080c000d0181c16030e81407f10380c0a000182c00030f80006000280c0e000181400033f81c06830000c0005018441a030280006070980c161f018ec0a030019c06050b80c4a00018003a030381406950580c0a0701a9c000300034060b0280c263501814000308800061d0380c9e050180000030282c060d3580c0e000187c0a030581c06050680c002f0180022030001406070000c0a97018000e031a90c06110280c1a000181400030387406000000c00050180026030280006291e80c5e0b0181c0a030004406050380c16000183400030001406c50000c0a00018001a030981c06000280c3e00018144a030022406073280c00050185c0e030280006000880c7600018000a030382c06050e80d3a07018446a030581406007780c0a000181c00032c91c060d0280c00170181416030000006430680c0e050182d46030281c06000000c2e61019c40a0308a0c06050000c1a0b018000e0300014062f7280c0a0d0199400030389406000280c92070181422032384c064f0580c00050181c860302800060b0380d123d018000a030e80006050000c0eb501800ce030001406131480c0a530180000030584406070280c0000018140e030f83406256f80c22050180016030285c063b0000c00070182c0a030000006055680c001f0181c00030981406000380c0a0b01a5cb20300000061d0280c0e130181400031781c06000000c1a0501b4c00030280006070580c000d018f40a032180006050000c00110184c00030381407ef0000c0a070183400030882c06000280c4a00018141a030580006000380d2a05018ac0003028ec06590000c0e00018000a030681c06053f80c26170182c5e033681406070000c0a00018000e030004c06e30280c2e0b01814000303800060d0000c160501800c2030284406000680c00000181c0a030000006050380c220001800000351814060b0b80c0a000187426033281c06000280d160d0181400033882c06070880c0005018000e030280006000000c564f018340a03039b406050000c000701800160300014061f6980c0a130181c00035985c06000280c0011018150603068ac06000000c0e05018003e030281c06530000c16000184c0a03000f406050000c003501ad40e0312814060d0580c0a00018002203038a4060b0280c0007018142e030000006110000c8e050181c3a030282c06000380c1aa30185c0a0305b0406050000c0e0d01800000300014061d0000c0a1f0180016030000006070280c2200018140e030000006004a80c000501a0c1a030280006131780c0007018000a030012406050880c16000181c26030681406000380c0a0001844e2030003406000280c0e00018153a030001c060b1280c3a050199c6a030280006070b80d2e1101b1c0a030002c06050680c0013018a56a030381406175380c0a07018000003001fc06650280c1a000181416030000006350380c76050182c22030290c06000000c0e2b018000a032981c06050980c000b0183400030001406072c80c0ae9018000e030b87c06490280c00250181400030384406000580c260501800000302800060b0000c22000181c0a031783406050380c7a1d018002e031481406000000c0a89018ad66030581c060d0280c9e000181400030e80006070680c0005018440e0302b7c06610000d7e6b0182c0a030380006051580c1a070180000030001406006380c0a0b0181c4a030000006000280c1600018143a030891c063b0000c0e0501834a6030281c06000580c0013018000a030f80006050000c0000018000e030001406290000c0a00018bc00030382c06110280c560701814000305834067f6280cd6050181d16030280006170380cce00018000a030004406051a80c0e000182c00037481406000680c0a0001acc00030000006070280c260b018140e030005c06000000c16050180000030284c06000880c0007018d40a030b80006050580c00950181c7a035a814060b0380c0a490183400032180006130280c0e00018141a031d81c062b0000c5e0501800260302b4c06070000ce26d018740a030680006051280c3e000185c16030381406000000c0a070182c560309a7406970280c00430181422030007c060d0380cc205018009e030280006110680c0e1701b140a030001c06050000c00000180000031e81406070580c0a000184c0e030e844060b0280c000d01814760303a9c061f0980c22050192400030282c06003280c00250181c0a030580006050380c0000018001a030001406000880c0a6101b9416034581c06170280c002b0181400030684c06074180c00050190c0e0302834061d0000d8e0b018000a030380006050000c160701894b2030f814060d0000c0a000181c6a030880006000280c00000181426030b8bc060b3880c0e05018004a030281c06002180c1a00018ac0a033f82c06050000c000d018000e030581406110000c0ab3018002e030380006890280d46070181416030000006591580c00050181c1a030284406830380c8e00018000a031280006052980c0e0b0184c00030681406ad0e80c0a0001800da032483406070280c7617018140e0300094069d0580c000501874000302800060b0000c2e07018440a03000d406050680c267f0181dca030001406000380c0a0001801c6030584c06530280c0e11018152a030001c06000b80c0005018bc16030287c06070000c6a650182c0a030000006050000d820001834c2030381406002380c0a070193c1a030000006000280c16c50181400030016406110380c00050180000030285c061f0580c0e00018000a030981c06050000c0000018003a030b81406074e80c0a13018000e033582c060d0280c220001814000303800061d0680c4a050180000030280006001480c00000181c0a0336a2406050380c1a000182c00030001406000980c0a0d0184400030f81c06430280c000b0181400030007406070000c1605018340e030280007e90000c2611018000a030380006050580c3a0701b8c000308814060b2480c0ac10181da603068ec06000280c2e970181486032982c06001780c0e050180022030281c06130000c00290187c0a03002b406050e80c002b018000e033881406000680c0a350182c7a0303800062f0280c00070181400031484406174580c1a050181c000302afc06000380c160d018000a032398406052c80c0e130180000031a81406000580c0a000183400031285c06070280c3e1d018140e030013c06a30000c92050184400030282c06c70000c0007018000a030587c06050980c00000181c00030001406000380c0a110199c16031e80006000280c0e00018142e030881c060d0000c2605019ac00030280006070680d5a0b0185c0a030004c06050000c16000180022030381406250000c0a07018ec8e036f8f406110280c000d018143e0300000060b0380c56050194c00030280006351280c0e00018340a035f81c06053380c2e00018001a030581406070000c0a00018000e030007406000280c00000181416030380006000000c52050182d06030283406000880c3a130181c0a030000006050380c4a0b018458e0300014060d3680c0a3b0192400030001c063d0280d2a59018149e03000d406070580cfe0501b040e0302800060b0980c1a00018000a030385c06051480c00070187c00030001406002180c0a6b0181d8a030580006000280c26530181422030039406000f80c0e05018a416030281c06110000c00470182c0a032c80006054b80c00df01a240e030681406000000c0a0b0180000030383406130280c1607018144a030022c06000000c22050181c2603029fc060d0380ca600018000a031580006050680c0e290180000032781406000880c0a170180000030982c06070280c1a00018140e030580006005680c2e05018003a030280006000000cda07018000a032480006051780cc2110181c000300014061d0380c0ab50184c1a030889406000280c0e0b0181400030001c06c50980c1605018003e030280006070000c00d3018000a030003406050580d4e00018ac520303814060b0000c0a0701a757e0300000060d0280dc6000181400030002c06250380c3a050180000030284406291580c0e35018000a030b81c06053280c1a000180016030001406071280c0a0d0182c0e03000bc06590280ce2000181426030380006470880c0005018342e030280006430000c16000181c0a030000006050380d2e000185c000309814068b0580c0a000187c00030681c060b0280c4a11018147a030003406070000c0005019940e030282c06000f80c521701a540a03038ac06050000c00070184c00030001406000680c0a000181c160300000066b0280d0600018146a030e80006110000c0e05018005e030281c06002480c3e0b019840a034491c06050b80c1600018000e035981407e51480c0a0001834ce030384c06170280c2207018141a031ea5c060b0000c00050181c00030294c06000380c0000018a40a030682c06050880c0ec7018ec56030581406003880c0a000184426036080006070280c0000018140e030b8f4060d5380c00050182c00030280006000680cb207018000a030987406050000c9e0b0181cda030881406000380c0a13018002e030000006000280c0e0d0181400031581c06000580c00050185c22030289406070000c5e00018340a030f9ac06050000c6a3b019c41a030381406000980c0a070180000030593c06000280c0017018148e0306844063d0380c00050180016030283406004180c0e950182c0a030001c06057180c76000180000034e81406076f80c0a0b018000e033f80006a70280c160001815120303b0406000b80c00050184400030280006130580c1a1d0181c0a030000006050380c000d01800260345814062f0000c0a110180000030e81c06000280d8a670181400030580006072180c0005018d40e030285c06000000c4abf019240a030380006051d80c3e070182c22030681406000000c0a000181c3a034a83406110280c000b0181400030007c06005180c0e050184c00030281c060d0000c5671018000a030004406050580c5247018000e0300014060b0000c0a000185c9e030380006000280c1a070181400031782c061f0000c26050181c00030287407e30380c8600018000a030004c06050000c0e170183416030001406000000c0a000182c1a031a80006070280c2e00018140e030000006130000c00050180000030280006650000c16070199c0a030883406050000d7e530181c5e030f81406000380c0a5901800000300000060b0280c0e000181422030981c06170680c00050187456030282c06070000c0013018bc0a0305a9c06050000c1a00019ac6a030381406000000c0a070180016035a84406000280ca6290181400030000006000380c2205018347a030292406000980c0e0b018000a030001c06056380c16000180000030e81406070880c0a4f018000e0306a2406250280c262f018142e0303834060b0000dbe050180000030284c06470000c002b0181c0a030002c06050380d461101a2c3a030581406000680c0a000180086030881c06130280c00000181416034180006070000c1a050182c0e030287c06003f80c000d018ec0a030380006053680c2e070180000034b81406112980c0a000181c000309ad406000280da600018141a030007406000580c0e0501800b2030281c060b0b80cca250193c0a030680006051580c2200018000e030001406176080c0a000184c3e030380006710280cc207018140003218a4060d0880c00050181c160302a8c06ad0380c003b0182c0a030005c06050e80c0eb301c9400030001406592780c0a0b01b1400030bb7c06070280c160d018140e030004c06000000c0005018004a030299c063d0580c7607018340a030000006050000c00610181c1a030001406130380c0a00018d422030002c06000280c0e1d0181426030581c06111480cda050180000030283406071e80c92000187c0a030eb4c06050000cfe000182c000303814060d3280c0a07018a400030014c06000280c220b01814000300094062b0380c1605018008e030280006001d80c0e000190c0a030001c06050580d660d0184c00030001406074480c0a00018440e0300000061d0280c3e6d018145e030382c06bf0000c0005018001a0302a5406170000c7a110181c0a031a87c06050380c260001a0c16030681406670000c0a000182c00031481c06b50280c00000181400030005c06070000cb205018000e0302800060d0000c163d018000a030380006050680ce2070180000030001406a30580c0a000181c260300000060b0280c1a2b018143e030004406000000c0e0501a5c2e030281c066b0e80c222f018000a0305b1c06050000c0000018340e030001406000000c0a1301874160303a2c06290280c000701814a6030f80006350000c5e050181c920302800064f0380c000b0184c0a030003406050000c0e1f019b400030001406000980c0a110180000030010c06070280c8e9d018140e0308800060b0680c0005018000003028a407df0000c26070194c0a030002c06050b80c1a000181c22030581406000380c0a0d018000003000d406110280c0e830181416030001c06000f80c00050182c3a030280006073880c00c1018000a033284406055980c560b01964260303814061d0000c0a07018000003069ac06000280c00000181400030b83406430380c3e05018ec0003028ac060b0880c0e00018000a031e81c06050000c00130184400036281406070680c0a00018000e030592406000280c000001814fe03038bc06000000c1a050184c16030298406000000c000d0181c0a03088f406050380c006701800000335814061f4a80c0a0b0183400031781c06000280c1617018141a030000006070e80c2605018000e030280006110580c2e29018d40a030384c06050000ca6070187400030001406000000c0a000181cca034482c06000280c000001815a60305800060d0b80c0e0501a7400030281c06490680c0000018000a032180006050000c4a1d0182c0e035f81406000880c0a1f0180116030391c06000280d6a070181400030980006000000c16050181c00030285c06000380c0013018340a030000006050580c0e11018001a030b814060b5680c0a000187c0003089b406070280d4e71018140e030682c06291d80c00050193cd6030283406000980c0007018940a030000006054180c00000181c160300014060d0380c0a2f0182d3a030000006000280c0e00018144a030001c063b3080c00050180000030284406070000c1600018000a030007406052780c220d0180000030381406530580c0a070190c6a033887c060b0280c2eb501814b2030000006000380c5205018001a030282c06000000c0e7f018440a030581c06050000c003d01ab400030681406070b80c0a00018000e0309834061f0280c0011018140003038ec06171780c560501800000302800060d0000c000b0181c0a0345acc06050380c16000191c00030001406000000c0a000184c22030001c062f0280c1a000181582031d80006070980c9e05018a40e030280006000000cc21d018000a030382c06050000cca070183400030581406891280c0a000181c1a030e80006000280c221f0181416036984c06000000c0e050182c00030281c062b3680c6a000185c0a030003406050880c000b019240e030001406130000c0a8b018443a0303800060d0280c4a070181426034e80006000580c00050181c00030290c060b0380c0011018000a035996406050f80c0e25019fc00030881406000000c0a0d0180092030599c06070280c0013018140e030020c06001a80c8e050183416030287406000b80cd6070182c0a031580006050000c3e000181c52031e81406170380c0a0b018945e030680006000280c0e000181400036381c064f0000c000501afc00030280006070580c22ad018000a030005c06050000c26d3018bca6030381406000680c0a07018012e030b82c06000280cda3b01814000305800061f0380c1a0501844000302a2406000000c0e0d018000a030001c06052380c00000182c2e031281406075180c0a11018340e030000006000280c760b018141a030380006000000c16050180000030289406671580c52000181c0a030692406050380c00000180022030e814060b0000c0a1301800c2030001c06110280c5e00018156a030002c06070000c2e05018000e03029c406000680c00c70184c0a030384406050000d12070180016030001406000980c0a000181c00032180006000280c000d01814ce0327b14061d1280c0e050187c00030281c06170880c1600018340a03000ac06051780c0000018440e0300014066b0580c0a5301800000303800060b0280cfe070181400030685c06000000ce2050181c00030282c06130380c4a4f018000a030580006050000c0e0001800260300014060d0000c0a290180016034ba9c06070280c0025018140e033080006952480ca605018002e030287c06110000c1a07019b40a031480006050e80c160d0181c56033281406000380c0a3d0180000030004406000280c0e000181400030001c060b0000c22050184c1a030280006070000d8a1701acc0a033382c06050980c000001b4c00030381406000880c0a0701a0c3e031d83406000280c6a1d0181416031580006000380c26050182cda03029ac060d2180c0e97018000a030e81c06050680c920b018008e035381406070000c0a2b018f40e030880006170280c1a00018155a030380006130580c0005018005e0302800060b2780d161f0181c0a030000006050380c00000183400030001406111a80c0a490191c1a030581c061d0280c000001814ca030980006070000c0005018ac0e030284406530000c00130182c0a030383406050000c2207018d400030001406000000c0a0b0181c2e0300074060d0280c16000181400030025406000680c0e050185c00030281c067f0580c3a00018440a030000006051280c1a2f018000e030001406650000c0a0d01800b2030382c06ad0280c260701814000305ad406c10000c00050181c00030284c06000380c2e35018000a030007c06053080c0e000182c00030001406000000c0a3b018742203068f406070280c000b018140e030003406110b80c16050180026030293c06596380c8e0701a5c0a030000006050580d2a000181cd60300014060b0380c0a1d0180000030980006430280c0e29018143e030001c06000000c1a05018014e030285c06073380d060d018000a032980006050880c007101894160303814062f0000c0a070182c000300000063d0280c0089018141a030f99406000380c0005018003a030280006a36080c0e11019ac0a030681c06050000c001f0180000030881406070580c0a000185c0e0324800060b0280c00000181452030384c060d5f80c00050180022030282c068b0680d669d0181c0a030580006050380c00170187c00031581406130000c0a000180016030001c06470280c2e0d0181426031784406070f80c3a0501b140e0302800066d0000c220b018340a030380006050000c1607018001a030981406000b80c0a000181c00030000006000280c7a13018154603068a4060b0e80c0e050184400030281c06250000c0043018000a030002c06054a80c6a000184c0e0305814060d4180c0a11018ac00030385c06000280c00070181416030880006003680c00050181c00030291c06bf0380c1a00018bc0a030019c06051580c0e0b0180022031d814061f0000c0a7f0180000032784c06070280d8e00018140e030e80006000580c4a05018001a0302800060b1a80c00070185c0a032384406050000d5a000181c00030681406000380c0a25018a426030583406830280c0e2f018143a030001c06005a80c0005018d416030280006070880c00530182c0a030980006050680c2e000184476030381406002180c0a070199512030000006000280c1600018147a030000006710380c000501964c2030280006000580c0e000184c0a030881c06050000c00a7018344a030001406070980c0a000187c0e031482c06670280c3a3501814220303800062b0000c920501800000302b1c06110f80c26000181c0a035183406050380c00000182c00030001406000000c0ac50193c56030b81c060d0280c860b0181400031e80006070680c1605018000e030280006133580c3e49018740a030389406050580c1a0701800260300014060b0880c0a0d0181c00030007c06290280c00c10181400030002c06002780c0e050183400030281c06b30000d4e1d018000a033080006052980c7611018000e030001406250000c0a170182c0003039c4061f0280c000701814000300034066b3f80c2e050181c0003028a406000380c1647018000a031780006050980c0e000180000032c81406110580c0a00019243a033280006070280c5200018140e0362984063d0000c1a050180000030282c06170000c0007018ac0a030584c06051d80c22000181c00030001406000380c0a000183416030000006000280c0e1f018141a033381c06130880c0005019b400030287406071480c000b018440a030680006050000c16000180000030381407d30000c0a07018bc00035f80006000280c00110181400030993c060b0380c6a0501ab42e030280006000680c0e13018940a034e81c06050f80c56000185cb2030581406070e80c0a67018000e030000006c70280c000d0181416030380006110000c7a050182cca03028ac06610980cfe170181c0a03248ec06050380c3e0b018001a032181406000000c0a000180000030001c06000280c2200018152e030687c06070580c5e05018000e0302834060b0000c000001b040a030380006050880c000701a8c00030e814060d0000c0a430181d06030589406130280c000001814000300274061f0000c0e050180016030281c06000000c1a110182c0a03001fc06054580c000d018000e030881406001780c0a0b0180000030380006000280c1607018149e030b800061d0000c00050181c1a030280006000380c0000019c40a030011c06050000c0e35018018a030681406a71280c0a000184c2e031582c06070280c0000018140e030584406490980c00050185c7a0302800060d5180c2207018ec0a031a8a406050680c3a2b0181d82032381406000380c0a000180000030000006000280c0e0b01814d6030001c06002180c1605018457e030299406072480c2e00018000a03001b406050580cb22501834000303814060b0f80c0a07018001a031780006950280c00000181426030882c06000380c000501ad46a030280006000000c0e3b018000a030001c06051480c00000180016030981406071580c0a610182c0e0300000060d0280cca13018148e030380006350680d1605018a400030285c069d0000c16000181c0a030e84406050380c1a000184c00030b81406000580c0a0d01a2400035681c060b0280c00530181400030000006070000c5605018340e030282c061f0880cce8301afc0a030390c06052c80c26070184400031281406000000c0a000181c16030684c061d0280c004901814000338834066d0000c0e05018016a030281c063d1d80ca60b018000a0308a2c06050000c16170193c0e030001406000680c0a2f0180026030387406000280c2e070181422030019c060b0000c1a050181d66030280006110380c3a0d018000a030982c06050000c0e470180052030581406430b80c0a130183400030004406070280c0000018140e036080006171280c22050182c00030280006290e80c00070184c0a030680006051a80c000b0181cc2030001406000380c0a000187486030005c06000280c0e000181400035381c060d0580cd605018000003028ec06070680c2689018d40a0315a8c06050000c00110180092030381406000000c0a0701800e20305800062f0280c3e0d018142e033f80006000380c000501acc16030280006130000c0e3d0182c0a030001c06050000c9e0001a5c1a030001406070000c0a0b018000e030000006000280c160001814000303800068b2380c0005018943a030283406000580c00000181c0a032c8bc06050380c2213018ac000344814060d1480c0abf018004a033081c06000280c0000018143e030580006070880d3a050184c0e030280006470b80c1a65018440a030380006050980c00070182c00030001406173580c0a000181c00030000006000280c000b0181400030f80006004b80c0e05018ec1a030281c06000000c006d018000a030004c06050580c001f018000e0306814060b0000c0a290180022030383406000280c00070181400033282c06110e80c00050181c000302800060d0380c00000190c0a03148ac06050680c0e000187416032981406350000c0a9d0182c00030000006070280c1a00018140e030980006000f80c000501800000302ad406004a80c1607018000a031e9c406050880c001d0181c00033381406490380c0a17018441a0323800060b0280c0e000181400030e81c06000000c2e050180112030282c06070980c0011019fc0a030583406050000c00000180056030381406610000c0a0701b1c160300000060d0280c2600018143a030000006000380c00050180022030284c06170000c0e0b01a9c0a030001c06050000c16000180146030001406070000c0a0d01a540e03000a406130280c000001814000303844060b1d80d2e050183426030280006003080c22000181c0a030b82c06050380c52000189400030581406000000c0a2b0194cda030681c06000280c3a000181416030003406071a80d66050182c0e0302ab4062f0000c92000191c0a030380006051e80c00070185c00030001406000680c0a110181c00033580006000280c00000181400030880006000580c0e05018ac00030281c060b6280cb20d018740a031280006050000c0049018a40e034181406000000c0a00018340003038bc06110280c0007018141a030004c06433880c00050181c16030280006b50380c001d0182c0a030684406050b80c0e530180000031781406130000c0a0b0180000030e80006070280c1629018140e031d800060d0000d5a050180086030280006250580c3e070193c0a033699406053380c003d0181d3a030981406000380c0a95018003a030002c06000280c0e0d0181400030581c06000000c0005018005e030280006072c80c0000018340a030880006050000c00000182c1a030381406002780c0a07018002e0300000061f0280c000b0181422030680006000380c16050185c92030283406115a80c0e00018000a032181c06050580c2600018f400030001406070000c0a25019640e030004406000280c00170181506030382c06005980c2205019ac56030280006352380c1a000181c0a030f80006050380c000d0180016030001406970880c0aa30182c26030001c06000280cce1f018140003000a406070b80c0005018740e030280006000000c1600019840a030380006050000c0007018004a030681406000580c0a130181c000308834060b0280c003b018140003000d406530000c0e0501a0c00030281c060d4580d822b0184c0a030580006050680c0000018000e030b81406110980c0a590190c160303924066d0280c1a0701814c2030000006b31480c00050181d2e030284406000380c260b018000a030009406050000c0e00018343a0338814062f0000c0a6b0185c1a030011c06070280c0000018140e030007c060b0880c00050199400030280006130000c0007018440a030002c06051580c00170181c26030581406250380c0a000180000030014c060d0280c0e110181416032381c061f0680c00050182d2a03028bc06071280d6a00018000a030027406050000c1a0b018d43e0303814063d0b80c0a0701ab4220314afc063b0280c56000181400031780006110380c860501834fe0302800060b5380c0e00018000a030001c06050980c4a83018009e030f81406071e80c0a00018000e030585c06000280c22000181400030383406000000c260501a2416030290c06000000c00350181c0a030004c06050380c0065018005e030001406950680c0a0b01844ce030001c06290280c161d018142e030000006070000c1a050187c0e030280006000580cda0d0185c0a030380006050000c00070191c00030881406590f80c0a000181c56031d82c06000280c9200018141a0305acc06a73580c0e050180022030281c06710000c0013018000a030680006050000c2e000182c0e030001406000000c0a3d01800000303800061d0280c5207018146a0300044060d0000c16050181c00030287c06000380c22000194c0a033f80006050580c0e4f01800860300014060b0000c0a970180076030007406070280c260d018140e030002c06610000c00050184400030284c061f1480c3a07018340a030005c06050000c00ad0181c16030001407c70380c0a110182c3e030b80006130280c0e000181400030681c06250000c8e050180026030283406070e80c1600018ac0a030000006050000c007f01924220303814060d0580c0a07018747a0309800060b0280c0067018140003001c4062f0380cb2050193c00030282c06004e80c0e1f018000a030581c06050000c6a0d0180000030001406070000c0a170184c0e0300000068b0280c4a430181400030380006000980c2e05018001a030280006650880d460b0181c0a03569ac06050380c16250184400030681406000000c0a000180000031e81c06000280ce200018158a030004c06070000d2a05018000e03028ac060d1a80c0000018000a030382c06050680c000701800da030581406130000c0a000181c0003000f406000280c1a000181416030005c06292c80c0e050182d16030281c06110000c00000199c0a030b87c06050000c000b018340e0309814062b1d80c0a00019fc1a030384406000280c0007018145e030028c06000580c22050181c2e0302800060b0380c0000018000a035383406050000c0e610184c000312814063b0880c0a00018bc00030580006070280c0035018140e030011c06000680c52050180016030289407c54b80c00070182c0a030013c06050000c1a110181d12030001406530380c0a0b0180000030884c06000280c0e000181400030f81c06000000c00050183400030280006070580cca2f018000a030000006050b80c861d0180000030381406110000c0a070180026030682c06170280c00000181400030583406000380c5e05018a55a030284406000000c0e00018000a030981c06050000c22590182c6a031d81406070680c0a13019840e034580006890280c7a0b018143a03039b4064f0880c16050180000030280006000000c4a0d0181c0a030014c06050380cce29019ac8e0360814060b0980c0a00018342e034181c06000280c0011018141a032c82c06070000c3e050185c0e030280006000000c2600018000a030387406050000c000701a5416030001406003280c0a000181c22032980006430280c3a17018154e0300000060d0000c0e050189400030281c06130680c1600018000a035a80006050000c9200018ec0e0300014061f0580c0a00018004a03038ac060b0280c2207018148603000bc06000b80c6a050181c3e030282c06290380c0071018340a030580006050880c0e13018001a0300014066d0000c0a4901844160317b0406070280c00bf018140e030680006000000c00050184d460302834062b0000c0007018000a030022406050980c163b0181ca60308814060d0380c0a1f01a9c00030ea5c06000280c0e000181456030001c060b0000c26050180022030280006070000c1a4f01a740a030002c06053680c760d0180000030381406670000c0a070185c3a030000006250280cd6b30181416031e84406130380c00050182c1a0302984061d0f80c0e43018000a031581c06051280c000b0180000030681406071480c0a6501a2c0e030003406000280c2e00018140003038f406000580d7e0501844000302874060b0000c3e130181c0a030000006050380c00350180000030001406000b80c0a110180000030581c06000280c1a00018153a030880006070000c0005018000e030280006000980c00250182c0a030396406050000c5e070183422030001406000e80c0a0b0181c1a030005c06110280c160001814e2034a800063d4580c0e050187400030281c06000580c0000018000a031483406053580c0000018940e035181406002180c0a000180000030382c060d0280cb207018142e030580006000680ca6050181c26030280007c10380c00a70185c0a030f8ec06050000c0e000182cfe030e81406000000c0a0d0180052030980006070280c000b018140e030012406353080c16050183400030291c066b4480c0007018000a03088ac06050580c2e000181c3a0300014060b0380c0a830184cca030680006000280c0e000181422030001c061d0980c7a050180000030280006070b80c00a3018000a03238bc06050f80c00670180016030381406170680c0a070182c000300044062b0280c00000181400030004c06000380c1a050180000030293c06250000c0e0d018000a030001c06055f80c3a0001a2456030001406070580c0a00018340e030b800060b0280d0600018141a030387c06000000c00050180000030282c06530000cc2000181c0a030580006050380c0011019b42e030981406002480c0a000180016030881c06000280c00130181400031580006070000c4a05018f40e030280006430680c000b018000a030380006051a80c16070184c3e030001406110000c0a170181c000300274064f0280c000d0181400030022c060b0000c0e05018007a030281c06000000c003b018340a030e82c06055680c2200018000e030581407bf0000c0a000180000030384c06000280c00070181416030694c06000880c92050181c9e030283406170380c7659018440a034b80006050000c0e0b018004a0314814060d3380c0a0001a8c26030000006070280c5e11018140e030005c06000580c00050187c000302800060b4180c1a07018000a030980006050000cca0d0181c00032181406000380c0a130180022030587406000280c0e000181452031a81c06110000c0005019841603028f406071d80c3a000182c0a030009406051780c8e000185c00030381406290980c0a070180000032783406000280c1697018140003368ac06000380c000501800d6030287c060d0580c0e17018000a034481c06050680d6a000180000030001406070000c0a00018440e030002c06000280c1a00018140003038a4069d0000cce05019fca6030280006131280c00110181c0a030025406050380c00000182c26030881406350000c0a1d018001a030001c06170280c000b0181492030000006070000c1605019c40e03028ec06001e80c0000018000a030383406050580c4a070194c000317814060b0000c0a000181c00030f99c060d0280c00000181516030b82c06470680c0e050184c3a030281c06593f80c221f018000a03000d406050980c1ab5019940e0315814061d4e80c0a0d0182c2e0303acc06000280d2a070181400033080006000000c26050181c5e030280006000380c162b0187c0a032484c06050000c0e000180000030001406000580c0a1101800000306a0c06070280c0017018140e030883406132780c3a050180076030282c06000000c2e07018000a030591c06050000c006b0181c22030001406000380c0a00018ac16031480006110280c0e710181400030981c06000b80c1a05018ec00030296406070000c000b018000a030004406051580c162f0187400030381406000000c0a070183400035989406000280c0065018141a0341a9c060b0380c00050180052030285c06890880c0e00018f40a030681c06054b80cfe1d0184400030581406070000c0a00018000e033880006290280c260001814160303800060d0000c00050182c00030284c06000680c00000181c0a030880006050380c000b0180000033281406431280c0a350185c00030001c06130280d3a0d0181422030f93c06070580c7605018000e03028a4060b2480c0000018340a030380006052980c000701ad41a031a814062f0000c0a000181c86030584406000280c2e8b01814000306800062b0000c0e050191c16030281c06000000c00000182c0a031e87406053080c00250187c0e0300014060d0880c0a0b0184c56030380006530280c16070181400030000006170980c00050181c0003028bc06000380c1a0001a540a03338f406050000c0e0d01800e20300014064f0000c0a000189400030882c06070280c0000018140e030584c063b0000c3e05019641a030280006350000c0007018740a030000006050000d2e470181d6a030681406110380c0a6d0180166030003406000280c0e0b0181426030001c06000000c16050180000030284406070000c001d0185c0a030000006050580c220001a0c5e0303814060b0000c0a07018015a030e800067f0280c1a130181400031482c06a30380d1205018003e030289406000000c0e00018440a030001c06051e80c2e000183416030001406070000c0a000182c0e030000006000280c6a1101814000303a5c06001580c000501800000302800061d0b80c16610181c0a030003406050380c26000180000032781406170580c0a1f01acc22030001c060b0280c002f01814fe030000006070680c0005018000e030282c06000000c0095019b40a030385c06052180c1a070199c92032c81406ad1a80c0a0d0181c16030b80006000280c224f0181476030019406000000c0e050183400030281c06470f80c4a0b018000a03098a406050880c163d018d40e030001406000e80c0a1301844a6030380006000280c000701814000335834060b0000c52050181cda030280006000380c3e110184c0a030002c06050000c0e0001984000305814062b0680c0a170180000034a87c06070280c0000018140e0324800062f0000c1a050182c22030280006000000c2607018000a030000006051480c000b0181cb2030e81406000380c0a00018344a030010c061f0280c0e3b018141a030001c06970580d0605018a4c2030292406070000c2200018000a030680006050000c00000180026030381406000000c0a070180000030580006000280c76000181400031285c060d0380c00050184416030280006000680c0e000182c0a030b81c06050000d161301800d6030001406070000c0a0b018000e033680006000280c160d018146a030387406433280c00050184c2e030280006000580c007f0181c0a03002b406050380c3a000185c1a031e81406490000c0a000180000030001c06110280c0000018145e030580006070000c2605018000e030283406000000ca617019ac0a030384406050e80c9e070182c520300014060d1580c0aa70181d2a030022c063b0280c000b0181400030016406130000c0e050180000030281c06290880c1a000191c0a030000006050580c3e0d018440e034e814060b0000c0a00019c400030393c06170280c00070181400030982c06000000c56050181c1a030280006000380d5a13018000a030880006050000c0e8901800160306814063d0000c0a000182c00030003406070280c0000018140e030b800061f2980c5e0501800000302800060d0980c1607018000a030000006050680d4e430181c3e030001406830380c0a47018002e031d844060b0280c0e6b0181400030001c06000000c22050185c4a030282c06071a80c0000018000a030580006050000c00490183400030381407b50880c0a070180016034487406130280c8e170181456030000006000380c0005018d426030280006610000c0e0b018a40a031281c06052c80c161101800ce030001406073f80c0a000190c0e0308800060d0280c000001814000303894060b0680c00050187c00030280006000e80c00000181c0a031582c06050380c1a000180000030581406110f80c0a0d0184c00030001c06000280c0035018141603000bc06070980c00050182c0e030284406252380c000001a8c0a030380006050000c22070180000030b81406005980c0a1d0181d16030680006000280c00000181400030003406000580c0e050180092030281c060b0000c0000018440a032780006050000c0000018ac0e032981406130680c0a3b0185c52030380006000280c00070181426033380006005380c1a050181c160302800061f0380c000d0182c0a030000006050000c0e17018006a0309814061d0000c0a0b0183422030000006070280c1613018140e030000006115180cc205018bc00030290c06000580c0007018000a030680006050000c00000181c00032481407b30380c0a670180000030f82c06650280c0e000181400030581c060d0000c3a0501800e2030280006070680c001f018000a032c8ac06050880c266d0182c4a030381406891d80c0a070184400031e84c06a70280c000b018140003239fc06000380c160501a5c0003028d406000000c0e11018340a034581c06050580c5e00018741a030881406070000c0a000194c0e03128f4062b0280c0000018142e030382c06710000c6a050180022030283406000000c00000181c0a030989406050380c001d018a4160300014060d2780c0a130182c00030001c06000280c3e000181400030e84406071780c00050199c0e030299406490000c16000184c0a030387c06050000c2e070180106030001406250580c0a8b0181c000300000060b0280c0029018143a031580006000000c0e05018441a030281c06000b80c2600018000a030580006052480d46530191c0e030681406174a80c0a11018d416030383406590280cca07018143e030880006000000c00050181c000302a24060d0380c9e0b018000a033585c06050680c0e000180022030001406000000c0aad01a0c00030b9c406070280c1a43018140e030f800060b0000c0005018ac00030280006000000d3a07018000a030002c06050000c00130181c2e030581406290380c0a00018001a030000006000280c0e470181416030001c06000000c00050182c000302a8c06070880c0000018740a031a83406050980d120b0184400030381406000000c0a07018005e0300164060d0280c003d018144a03000a406000380c26050190c000302800060b3280c0e1d01a2c0a030881c06050000c1a00018bc00035681406072980c0a0d018000e030580006000280c009d018142203038ac06130000c3e050183416030280006112180cb2000181c0a030000006050380c003b0180000033681406000000c0a0b018003a030681c06000280c16000181400030983406071480c2205018000e0302800061d0580c0013018000a030398406052380c7607019249e0300014061f0680c0a000181c00030002c06000280c5e00018147a030580006250000c0e05018002e030281c06000980c000d018000a03001b406053880c86110182c0e033f81406471280c0a00018349203038d406000280c2607018141a030000006004480c16050181c00030284c06000380d0617018000a030680006050580c0e0001800000315814060b0e80c0a1f0180000031494c06070280c4a00018140e031e82c060d0000c000501874260302844062f0680c0007019c40a030000006050b80c22250181c16030001406610380c0a7f0182c00030980006170280c0e0d0181400030001c06000880c000501a7452030280006070f80c166b018340a030000006051a80c004f018001a030381406000580c0a070184d4e03000bc060b0280c001101814000306800066d0380c000501800ce030282c06003080c0e00018d40a030581c06051580c0000018003a031781406070000c0a00018000e030007c06000280c00000181486030384c06110000cd6050185c0003028a406970000c1a0b0181c0a031d80006050380c160d0180000031281406134180c0a59018013a030001c061f0280c22170181426030007406071e80c00050193c0e030289407ad0000c2e00018000a030382c06050880c3a0701a9c8e030581406000000c0a000181c00030003406490280c00130181416031a80006000b80c0e050182c00030281c060d1480c00110194c0a038f80006050680cc20b0184c0e030881406000000c0a000191d2e030380006830280c1a0701814000338800062b0580c7a050181c22030285c060b0380c0043018ec0a030000006050000c0e2f018352a030b81406003580c0a00018001a030584c06070280c001d018140e030004406653f80c00050180016030280006000000c22070182c0a030e83406050f80cda000181c00030001406350380c0a0b0185c260351800060d0280c0e250181400031481c06000680c9e0501844b2030280006070580c003b018000a030980006050000c1a170190c00030381406000000c0a070180000030002c061d0280c2e2b0181400030587c06950380c000501834000302800068b0000c0e6d0184c0a030001c06050000ca6000182c22030001406070980c0a49018000e030687406110280c000b0181400030383406170000c1605018007a0302a0c06000000c26000181c0a030004406050380c00a3018003e0300014060b0680c0a000199c00034b81c06000280c00000181400031282c06071580c1a05018000e03028bc06130880cfe0d018000a03038a406050000c00070184416030f81406712380c0a000181c00030000006000280c8600018141a03179ac064f1a80c0e050192400030281c063b2980c16000185c0a030680006053380c5613018000e030001406000580c0a1d01801120303800060b0280d4e070181422030010c060d0000c00050181c00030282c06110380c0097018000a03059fc06050980c0e00018005e030001406530f80c0a000180016033584406070280c000d018140e030025406000000c2205018a43a03028ec06000b80c0007018340a030004c06050000c16000181c1a030001406170380c0a3501800da030000006000280c0e000181400030681c060b0000c00050180000030283406070000c0025018000a030002c06053280c001101800000303814070d0000c0a070180000030880006000280cce2f0181416030980006000380c3a050182c000302800061f1e80c0e13018000a032381c06050000d2a0b018942e030001406070000c0a00018000e0315984069d0280c00000181400030392406000580c0005019941a0302844060b0980ce24f0181c0a030000006050380c222b01874520306814067f0000c0a170180000030581c06000280c26000181400030000006070880c2e05018ec0e030284c060d1780c7a1f0182c0a030380006050680c00070196400032181406005180c0a0b0181c8e030000006130280c16110181400030e894062f0000c0e05019ac26030281c06170580c003d0187c0a030000006054e80c0000018340e030001406001580c0a43018001a030382c06000280c0007018143a030585c06110000c00050181c0003029b406250380c5200018000a030b83406050000c0e650182ca6030001406002480c0a000184c00030000006070280c220b018140e030000006670680c1605018002e030280007a72780c0007018f40a031787406050580c1a590181c000300014060b0380c0a0d018440003000ac06000280c0e000181400030001c06000000c4a050183400030280006070000c0011018a40a030000006050000c00000180016030381406131a80c0a070182cce030680006000280c00000181426032c83406000380c920501a2c220302800062b0000c0e83018740a030001c06050b80c8e00018d400030981406070580c0a29018bc0e0300000060b0280c9e1301814560303844063b0000c1a050180000030282c06000000c220d0181c0a030580006050380cd61f0184c4a030001406000000c0a530183416030e81c06000280cc200018141a030b80006070000c0005018440e030293c06000000c860b018000a03038f406054580c16070187cca030001406003680c0a110181c2e031284c06000280d2e0001814b203088ec060b0f80c0e050185c00030281c061d0680c0000018000a030002c06054480c0061018000e030581406000000c0a7101924260303a8c06110280c00070181416031d80006470000c3e050181c00030287406650380c2e9d018340a030984406050000c0e0b018ac1a030001406251780c0a13018000003000a406070280c0067018140e030680006000580c000501800000302834060b0880c00070184c0a030025c06051e80c52000181c000338814060d0380c0a0001a2400030580006350280c0e950181476030001c06000000c00050187416030285c06070000c1a000182c0a030891c06050000c4a0d0180000030381406000000c0a0701984860300000066b0280c1600018142203000bc06000380d1605018001a030280006110580c0e00019fc0a032481c06050000c7a00018a426030681406070000c0a1f0185c0e031782c06000280c00000181400030380006000000c220501800000302800060d0000c00000181c0a034a80006050380c6a130182c3a030001406000880c0a000187c00032781c062b0280c1a0b018144a032180006070000c16050184c0e030280007a30f80cca00018000a0303a2c06050580c000701834560314814060b0b80c0a000181c1a030880006000280c7600018148e030002c06173380c0e05018bc00030281c06001a80c3e89018000a030003406050000c3a00018f40e030001406110000c0a000182c00030385c060d0280c00070181452031580006130680c00050181c00030284406710380c1600018000a032980006050e80c0e00018007a033081406290580c0a0d019b400030000006070280c0000018140e030980006250880c0005018353a030282c06002480c0007018440a030580006050000c5e000181c00034481406000380c0a000193c160306800063b0280c0e11018152e030001c06000000c0005018ac00030298406070980c000b019640a030ea0c06052180c164701800da030381406000680c0a070180022031a80006000280c261f01814000300000060b0380c1a0501800a6030284c06000b80c0e0d019940a030001c06050000c00250180000030581406070000c0a00018340e03000ec06130280c2200018141603039c406001480c00050182c26030299c06000000c56000181c0a030685c06050380c000b0194c6a034181406000000c0a0001844d6030981c06950280c0049018140003000ac06070580c0005018000e0302800060b0680c3a11018000a03038bc06050000c3e07018002e0308814063d0000c0a000181c00030590c06000280ce20d0181400030007c06000980c0e050180016030281c06000e80c00000182c0a034e80006050000c0000019ac0e031281406001e80c0a0b0187476030380006000280c160701814000306844061f3080c2e050181c56030283406470380c2253019240a030000006050000c0e00018003e0300014060d0000c0a1d018ec5e030002c06070280c0000018140e03059b406430000c6a050184452030280006170000c1a07018000a033280006050000c000d0181c92030981406000380c0a110180000030000006290280c0e0b0181506030881c067f1280c1605018001a030280006070000c002b018000a030b80006050580c00970184c220303814060b3880c0a0701800b2030003406110280c00000181400034582c06000380c00050187c2e03028a4060d0000c0e00018000a030001c06050680c26000185c16030001406070f80c0a000182c0e032384c06000280c1a25018149e030380006000000c3a0501a0cfe030280006590880c16170181c0a032180006050380c000001834000300014066d0580c0a00018f41a030001c060b0280cd6610181400030000006070e80c0005018940e030282c06001480d2a8b018000a030383406050b80c00070187400030001406001d80c0a130181c160333800060d0280c56000181422030022406000680c0e05018008e030281c06110000c000b0184c0a031a80006053680c161d018000e0327814063b0980c0a0d018003e030384406000280c00070181400030b800060b0000c22050181c000302964079d0380c26290191c0a030002c06050000c0e6701a5c00030581406490880c0a000190c2e03068bc06070280c004f018140e0314834062b0000c00050182c6a030280006130000d1207018000a033f80006053580c000b0181c26031781406000380c0a00018005603088f406250280c0e170181400030001c06350580c1a050180000030280006070000c2e0d0187c0a030047406051280c00130180000030381406110000c0a0701834c2030599406000280c3a00018141a032980006290380cda050184c160302844066b4a80c0e000182c0a030681c06050980c227f0193c00030001406070000c0a0b018000e03000d4063d0280c162b01814000303800060d0880c26050180000030285c06000580c92250181c0a030004c06050380cca000180076030b81406002c80c0a000180000030001c06000280c000d0181400030580006070000c5205018000e030290c06004580c001d018340a030380006050000c00070182c1a030001406003380c0a000181c22030e80006000280c000b018143e030680006111580c0e05019644a030281c06002380c5e13018000a030000006050580c0017018000e0300014060b0000c0a00018003a03039ac06000280c220701814e2030f82c06000000c00050181c000302800061d0380c1a00018d40a031280006050880c0e0d0180016030001406000b80c0a000182c00030000006070280c263d018140e030009406174180d2e0501a241a030284c06000000c1607018000a030000006050000c76290181c860306814062f0380c0a0001800000300034060b0280c0e000181400030001c06000f80cce050180022030282c06070000c0000018000a030580006050680c000001994000303814062b0e80c0a070180016030991c06000280c1a53018142e031a84406000380c3e05018740003028bc06830000c0e0b0185c0a030001c06051d80c16000183452032c81406070000c0a950184c0e032199c06610280c0000018147a0303800060b0980c4a050184400030280006290000ca6000181c0a030002c06050380c2e0001800000305814061f0000c0a11018006a031581c060d0280c00430181416030884c06070680c00050182c0e0302a2c06000b80c0000018000a030380006053080c1a070180022030001406130000c0a0d0181c9e030012406110280c00650181426031e800061d0580c0e050183400030281c060b0000c5200018bc0a030004406050000c0000018000e030981406000000c0a1f0180000030380006000280c00070181400033683406002980cfe050181c16030280006670380c00000182c0a031d8d406050000c0e00018442e033281406000680c0a0b0187c00031280006070280c162f018140e034480006590000c1a050180000030280006490580c6a07018a40a030889406050e80c26000181c00030001407970380c0a170183400030002c06000280c0e00018141a030581c063d0000c2e05018000003029fc06070000c3e00018000a030680006052480c00000182c00030381406250000c0a0701800260341844068b0280c000b01814000300000060d0380c16050180000030280006170680c0e61018ec0a030981c06050580c866b0180000030001406070880c0a13018000e0300000061f0280c000d01814ca030382c062f0000c8e05018012a030294c062b3880c00000181c0a030b80006050380c4a110180016030001406000980c0a000182c52030881c061d0280c92000181456030680006070000c7a05018000e030283406000000c163b0193c0a030380006050000cb2070185d120329814060d0580c0a350181c000300074060b0280c001f0181400030000006000000c0e05019c400030281c06130000c1a17018940a030580006052380c220d019840e031a81407952780c0a00018001603038a406430280c0007018144a030000006000880c00050181c1a030280006000380c000b018440a030000006050b80c0e130180000030681406470000c0a000187400030003406070280c0011018140e0300000060b0000c00050184cc20302800060d1d80c0007018000a030002c06050680c3e000181cfe030581406000380c0a1d018bc22030009406000280c0e000181416030b81c06110000c26050182c7a030280006071580c9e0001a0c0a030004c06050000c000b0183400030381406000000c0a070194c1a034580006000280c22710181400030011c06130380c00050185c3a0302800060b0000c0e2f018000a030001c06050880c00000199c3e030001406071280c0a00018440e0305800060d0280cda17018140003038d406000680c5e05018001603028ec06000000c2e110181c0a03308ac06050380c1a000180000030881406000000c0a0b0180000033881c06000280c16000181400030000006070b80c3a05018340e03028f406000580c0000018000a0303a2406050000c00070180000030001406001780c0a6d0181c00030682c062b0280c26590181452030583406000e80c0e050187c00030281c064f0000c2200018000a030012406050000c00000182c0e030b81406290680c0a830189400030380006130280ca6070181400030000006003280c16050181c2603029ac063d0380c000d018000a032c80006050580c0e1d018d49e0300014060b2180c0a110183400030980006070280c007f018140e030882c06000000c0005018ec00030287c06001e80c0007018000a030680006050000c00170181c16031281406000380c0a2b0182c00031780006110280c0e00018143a033581c060d0980c00050180000030289406070680c1635019b40a030004406050000c00000180000030381406000580c0a0701a2c3e0300000060b0280c860d0181400030004c06170380c0005018ac00030282c06000880c0e00018340a030581c06050000c0000018441a030001406070000c0a00018a40e030f85c06000280c3a000181426030390c06531280c7605018bcda030283406000000c8e0b0181c0a030880006050380c164f01800000309814060d0000c0a000180000030001c06590280c00130181422030000006074580c0005019fc0e030280006114480c1a000185c0a030382c06050000c92070184cd6030581406000000c0a2f0181c00031484406350280c0025018141603000ac06001d80c0e050182c1a030281c06434180c001d018f40a030000006050000c260b018000e030681406000880c0a490180000030383406670280c3e0701814000300000063b0580cc2050181c5203029c4060b0380c0000019ac0a030007c06050680c0e1101a2400030001406170000c0a000180026030596406070280c1a00018140e030000006001780c000501800160302800061d0000c00070182c0a030985c06052780c6a000181cce030001406110380c0a0b018001a030b800062f0280c0e00018143e031281c06000000ce2050192400030284406070580cb2000184c0a031e83406050000c2200018002e030381406000980c0a070180000030002c060d0280c52000181400030580006000380c000501800ca030291c06001a80c0e2b018440a030001c06050000c1a1f0182c00030001406070e80c0a0d018000e030000006250280c000b01814a6030380006000000c16050183400030280006131480c00000181c0a032380006050380cfe000187c260300014060b0000c0a00018ac22030681c06650280c00000181476033382c06070f80c0005018000e030280006172c80c00000194c0a030393c06051580c00070180016030e81406000680c0a000181c5e0324a0c06000280c22350181400030005c06000000c0e050184c00030281c066d0000c160d018000a030b80006050880c0000018bc0e030001606000580c0a67018348e0303800060b0280c5607018141a0314924061d2180c26050181c2e030282c06000380c0011018000a030584c06050000c0e000185c000308814061f0000c0a00019c416030000006070280c003b018140e0341874060d3680c00050180022030299406000680c0007018000a030000006050000c16000181c6a030001406000380c0a000180000030000006000280c0e0d0181400030981c060b0000c00050180000030280006073580c2213018340a031282c06050b80ca63d018001a0303814078b0000c0a070180056033080006170280cca000181416030689406000380c00050182c00030283406000980c0e47018000a030001c06051780c000b0180000030001406072480c0a110187c0e0300000067f0280c261d01814000303800066b0580c52050180000030284c060b0f80c1a000181c0a030e98406050380c8e0d018f422030001406000000c0a00018002e030581c06110280c002b0181512032780006070000c6a050185c0e030280006002980c3e000182c0a030384406051480c0007018007a030681406430000c0a0b0181c000309834061d0280c161701814fe030000006000000c0e05018a400030281c060d0580c2e4f018ac0a033880006050680c006d018440e031781406530000c0a250184c86030382c061f0280c1a070181400030580006000980c00050181cb2030280007890380c3a49018000a030880006050000c0e290182c00031e81406610000c0a00018d41a031d80006070280c000b018140e030004c06470000c1605018005e030285c06110e80cce07018000a030f83406050580c56000181c4a030b814060b0380c0a0001874000300044060d0280c0e1f0181426032181c06000680c2205018000003028ac06073080c0000018000a033594c06050000c1a350180016030381406000880c0a070182c76031280006000280c00130181400030019c06000380c000501834e2030280006292780c0e00018000a031a81c06050f80c00110184c00030001406070580c0a00018ec0e0306800060b0280c2e000181492030383406000000c0005018003a030282c06000000c5e650181c0a030580006050380c26000180000032381406110680c0a000180016030001c06000280c008301814da030007c06070000c1a05018000e030284406001280c520b0190c0a030380006050000c16070180000030001406000000c0a3b0181c26031585c06000280c9e00018141a0332800060b0880c0e050180000030281c06000000c0000018440a030682c06052180c4a2b018000e0305814062f1480c0a130180000030380006000280c000701814160300000060d0e80d06050181c00030293c06000380c00000184c0a030000006050000c0e0b0187400030f81406000980c0a3d019ac2203000d406070280c000d018140e030000006110580c00050191cce03028bc060b0000c2607018340a030000006050000c2e1d0181c1a033681406000380c0a29018000003059c406000280c0e00018144a030681c06002c80c00050187c16030283406070b80c00000182c0a031480006050880c0000019fc260303814060d0f80c0a070184400030010c064f0280c1600018143a030000006490380c56050180000030280006000580c0e11019840a030001c06051a80c000d019645e030881406070000c0a53018000e030b82c06000280c00000181400030380006650000c00050184c1a030287c06002480c006b0181c0a030007406050380c00000182c2e030681406003f80c0a000180000030001c06000280c3a0b01814c2030004406070000c1605018000e0302800060d0000c2200018000a030384c06050580c00070180000031d814060b1280c0a170181c3e031e8a406000280c1a2f0181456030002c06130000c0e050184486030281c06000000c0067018740a030000006050000c5259018340e030001407830000c0a110182c1a03038f406000280c4a0701814000308800066d2380c00050181c00030280006170380c1613018000a031583406053880c0e250180022030001406000580c0a000180000030e80006070280c0049018140e032c85c06000680c00050180000030282c06470980c00070187c0a030584406050000c1a000181c00030001406000380c0a0d01894160300000063d0280c0e000181400030001c062f0000cca05018342e030284c06070880c000b019c40a030000006050000c16430184400038381406353580c0a070199c00030698406130280c3e2901814000300034060b0380c00050180026030287406001580c0e17019240a030881c06050000c003b0180000030581406070680c0a000193c0e030980006000280c0000018141603039fc06000000c1a050182c00030289406110000c000d0181c0a03178d406050380c760b0180092030001406000e80c0a000183400032381c06170280c7a00018141a030014c06070580c2205018740e0302800060b0000c6a00018000a03038ac06053280cda070180000030001406290880c0a000181c00030580006000280c003d018145e030b84c060d1280c0e050180016030281c06000680c00000182c0a032980006051d80c0011018000e030e81406130000c0a0b018bc2e0303800062b0280c1607018142603248a406001a80c00050181c8e030280006000380c4a6d018340a030000006050000c0e000187c1a030981406113080c0a000180000030002c06070280cce13018140e03059ac061d0f80c860501800000302834077f0000c2e070191c0a030016406050000c22000181c000300014060d0380c0a000180000030000006000280c0e0b018147a031581c06000880c160501894a6030290c06070000c1a00018440a03000ec06050580c260d01800000303814060b0000c0a07018a44a033584c06000280cb2110181400030002c06000380c0005018001a030285c06000000c0e00018000a031d81c06050e80c00650194c16030681406071780c0a470182c0e030003406000280cc2000181400030380006110000c0005018ac3e0302800060d0000c16000181c0a030980006050380c000001800000300014064f0580c0a130185ce2031481c060b0280c1a1d018140003000f406070000c0005018000e030282c06000000c00000184c0a030380007050880c00070183486030001406000980c0a1f0181c16030000006250280c2e00018149e03000bc06670000c0e050180052030281c06350000c260b018ec0a030003406051280c1600018000e030881406710b80c0a000187c000303800060d0280c0007018140003000ac060b0680c00050181c22030280006130380c9200019640a030002c06050000c0e000180026030581406000000c0a0d01800ce032185c06070280c0000018140e030004406001e80c00050182c0003028a406000000c2207018000a030000006050000c000b0181cca032781406000380c0a000198400030687c06000280c0e43018142e030001c06000580c00050184456030280006070e80c76000185c0a033680006050980c00000189400030381406000680c0a0701874000305800061f0280c004f0181400030880006000380c1a050180016030280006651480c0e0d0182c0a030001c06052980c2e000180022031581406071a80c0a0b018340e030011c06110280c1600018141a030380006130000c00050190c0003029b406000580c002b0181c0a030684406050380c5e00018d400030001406170000c0a6b0180000032c81c06530280c001f0181400030589406070000c0005018000e0302800063b0680ce213018000a030385c06050000c00070182c000300014061d0000c0a000181c00030b80006000280c000b0181400031480006001780c0e05018f400030281c06250980c0035018340a030880006050580cd600018000e0330814070b0000c0a0001800000303800062f0280c26070181422030682c06000000c3a050181c7a030283406110380c0000018000a030000006050000c0e0001800160324814060d0000c0a170182cb2030004406070280c5600018140e030007c06290e80c22050180026030298406000000c1607018000a03000bc06050000c000d0181c00030001406000380c0a2501800000309924060b0280c0e00018146a032981c061f3880c0005018001a030282c06070000c00000199c0a03058a406050000c9e11018003e030381406003680c0a070184c16030883406350280c00000181400030e85c062b0380c5205018007603028f4060d0000c0e0b018000a030b81c06050680c1600018004a030f81406070000c0a00018000e030013c06430280c1a47018143a030384c060b3380c0005018ec2e030284406490000c00000181c0a030002c06050380c22000183400030581406133280c0a00018001a031281c066b0280c00000181416030000006070880c8e050182c0e0302964063d0000c0017018440a030383406052480c6a070180000030981406000f80c0a000181c000300000060d0280c3a110181400030000006000580c0e050194c00030281c060b1e80cda00019940a030000006050b80c1a290184c0e030001406250000c0a0d0180022030380006170280c5e070181400030000006110000c76050181c16030287c06000380c00000182c0a030000006052380c0e000180000030001406000000c0a0b018009e030684c06070280c1600018140e030b83406001580c0005018d4000302800061f0580c7a07018000a03001ac06050880c4a000181c52030001406470380c0a000184426030e82c06000280c0e530181400030581c06001d80c1a050185c00030299c06070000cc20d018000a030980006050000c56000182c00030381406002c80c0a07018343a030f80006000280c000b018141a0300000063b0380c1605018002203028ac061d0000c0e1f0184c0a030681c06050580c00000190c00030001406070980c0a00018000e031a8bc06000280c0061018144a030382c060d0b80c00050196400030287406000680c22000181c0a033280006050380c000001924160317814062b2180c0a4f0182c00030001c06000280c000d018140003000ec06070000c0005018440e030285c06130000c1600018340a030380006050000c0007018001a030b81406670580c0a110181c920300094060b0280c3e000181400030680006002980c0e05018745e030281c06000000c0000018a40a030587c06050000c0013018000e0300014060d0000c0a000185c16030380006110280c86070181400030000006250000c00050181c00030280006000380c1a0b0193c0a031e84406050980c0e0d018008e030e81406001280c0a2901800ca030000006070280c2e00018140e030010c060b0000c2605018001a03028d407710880c0007018000a031482c06050000c002f0181c3a030581406000380c0a000191cc2030003406000280c0e000181416030f81c06130000c6a050182c00030280006070000c5e00018000a030892406050680c000b0180000030381406001580c0a070180052030005c06000280c1a000181422030987406000380c00050180000030294c060b0000c0e13018000a030001c06050000c3a000183400030001406070000c0a00018940e030584406000280c003b018142e030380006000f80c22050180016030280006000980c9e000181c0a030003406050380c000001800b20329814062f0880c0a0b018d400030001c060d0280c1600018140003309b406070680c3e05018000e030284c06000580c8e00018000a030380006050000c1a070180000031281406000000c0a0d0181c00030882c06130280c001d0181400030580006592480c0e050183426030281c062b8b80c0000018000a030e80006050000c7a350182c0e032181406110000c0a000180000030380006000280cd6070181456031783406000000c16050181c3e030284406000380c0000018000a031a85c06050580c0e3d018a4000300014060b0680c0a430184c00030b80006070280c0000018140e030002c06000880c1a0501800000302800064f0000c0007018440a031580006050000c92000181c160300014076d0380c0a1f0182c00030007406470280c0e11018141a030001c06000000c0005018006a030280006070000c1600018bc0a030680006050000c0000018f49e030381406130580c0a070187c2203000ec060b0280c002501814260300000060d0380c2e050180000030282c06000680c0e00018000a030581c06053580cb200018ac7a030981406073380c0a00018740e031d80006000280c220d0181452030380006002180c00050189400030291c06171580c3e0b0181c0a030000006050380c16530184c1a030001406290000c0a1d018444a030001c06000280c00000181400030685c06070000c0005019240e0302834076b0000c0011018000a030382c06050000c260701994000305814060d0000c0a000181c76030004c061f0280ca600018141603128a406000000c0e050182c22030281c06001780c1a00018000a03000ac06052c80c000b0185c0e0300014061d0000c0a00018ec26030380006000280c000701814000300044062f0580cce050181c1a0302800060b0380c2217018000a030990c06051a80c0e000180000030681406000000c0a13018008e030583406070280c001f018140e030000006001480c3a0501844160302800060d0000c00070182c0a030000006050680c00000181c560300014063d0380c0a0b018a400032499c06170280c0e650181400030881c06000e80c00050193c00030280006070580c2661018000a031780006050f80c00000183422030381406431e80c0a07018001a030002c06110280c00000181400030592406530380c00050180000030280006130000c0e25018000a030001c06052780c3e1d0182c26033281406070000c0a2b018000e0314800060d0280c000b018145e030387c06000680c16050185c00030280006000880c00470181c0a030000006050380c1a1301844000300014060b1d80c0a0d018bc00030001c06000280c0017018143a030002c06070000c0005018340e030280007670000c2e00018000a030380006050980c8e0701984160300014063b0000c0a3d0181c6a030694c06290280c00000181422032183406000b80c0e050180000030281c06110000c162f018000a031284c06050000c0000018000e030f81406350580c0a0001800000303844060b0280c3a0701814ca030009406130000c1a050181cc2030282c06000380c560d018000a030593c06050000c0e000180000030b81406000880c0a000183416030000006070280c5200018140e03098ac06000000c00050187c00030280006250000c0007018740a03068d406050000c16110181c00031d81407650380c0a000185c7a030880006000280c0e000181400030001c060b0000c92050180000030280006070680c6a1d0190c0a030002c06050000c00170180000030381406110000c0a070180000030e80006590280c260d01814160300000064f0380c4a050182c56030284406000000c0e49018340a033081c06052180c220b018001a030001406070b80c0a25018000e031e80006130280c0000018140003038bc06170580c000501800260302834060b0000c00290181c0a030011c06050380c0000018ec000315814060d0000c0a00018003e030581c06000280c00110181400031498406070000c0005018000e030287406000000c1a2b0182c0a030380006050000c0007018004a032381406000000c0a0b0181c22030f96406000280c1600018142e030000006110980c0e05018001a030281c06000580c001f0185c0a030000006050000c003b018000e030681406000e80c0a35018ac00030382c063d0280c22070181492030584c06290000c00050181c000302800060d0380cb2000187c0a030009406050680c0e000182c00031a81406130000c0a000184400030000006070280c1a0b018140e030000006000000c16050180000030280007610b80c0007018000a03000a406050580ca6000181c000308814060b0380c0a2f018001a030000006000280c0e130181400030001c06430000c52050191c22030280006071280c0000018000a032483406051d80c5e000184c16030381406000000c0a070182c00030b800060d0280c7a0001814000300044061d0380c00050180086030280006352c80c0e00018000a030001c06051480c1a00018002e030001406070580c0a0d018000e030004c060b0280c003d018143e0303874062b1780c00050183400030282c06002980c00000181c0a030580006050380c3a470180000030001406000000c0a110196416030681c062f0280c00000181400030883406070000c2e05018000e030280006002780c000b018940a03038ec06050e80c16070180022030001406530680c0a130181c00030000006110280c6a00018144a0300000060b0000c0e050180000030281c06170000c000d0184c0a031d82c06050000c00430187c0e030581406000980c0a000183400030380006000280c00070181416030005c06000f80c00050181c00030280006000380c2600018000a030680006050000c0e0b0184452030001406001a80c0a590180000030009406070280c9e00018140e0300000060d0580c3e05018002e0302800060b0680c0007018ac0a030894c06050000c00000181c26030001406000380c0a000190c5e0305800061d0280c0e0d0181422031e81c06251580c00050180016030293c06070000c00170182c0a030000006050000c0013018bc1a0303814061f1280c0a070180000032984406000280c1600018140003068f406000380c22050184c3e030283406000580c0e35018000a030001c06050980c56000180000030001406070880c0a00018000e030002c06170280c4a490181400030380006000000c2605018000003028ac06000e80c1a3b0181c0a030004c06050380c000d0182c00030001406001480c0a1f0187400030881c064f0280c5e0b0181400030b80006070000c1605018000e030280006000000c7600018a40a030380006050580c000701800a60306814060b0000c0a1d0181c2e032383406000280c0000018146a030982c06001e80c0e050185c9e030281c060d0f80c0013019240a030000006050680c2200018000e030001407590000c0a290182c00030380006350280c1a070181400030000006000880c00050181c3a0302800062f0380c1600018440a031480006050000c0e0001834920312814061d0580c0a00018001a031587c06070280c2611018140e030000006000b80c7a05018008e030282c063b0000c0007018000a030583406050000c002b0181c00030001406000380c0a00018001603278bc060d0280c0e000181400030001c06110680c3a050180026030285c06070000c000b0191c0a030000006050000c16000180086030381406000000c0a070180000030980006000280c220001814000324800060b0380c0005018340003028ec06000000c0e00018000a030f81c06050880c00000187400030581406071580c0a00018440e03068a406000280c001f0181416030383406000980ca6050182c5e030292406001a80c4a110181c0a030000006050380c520b0180000030881406000680c0a470180000032181c06000280c2e250181400030e84c06070580c1a05018d40e0302800060b0000c000d018000a030380006050f80c00070180000030001406130b80c0a000181c0003058ac06000280c8e43018141a030004406170000c0e050189416030281c06000000c22000182c0a030680006050000c3e2f018a40e030981406490000c0a0b018004a030385c06000280c16070181400030007c060d2780c00050181c000302800062b0380c5e00018000a030007406050000c0e000184c00030001406000000c0a110180000031a82c06070280c3a0d018140e0305800061f0000c00050190c0003028f407532380c0007018340a030000006050000e26000181c1a031481406000380c0a000180000030004c06110280c0e0b0181400030681c06000000c16050180000030283406072180c0000018740a031584406050580c2e00018006a0303814060b0000c0a070180026030000006250280c00000181452030002c06000380c760501800000302800063d0880c0e1d018000a030981c06051280c000d0184416030001406070000c0a130182c0e030e80006000280c00000181401030393c06000000c00050187c1a03028bc06001e80c16000181c0a030885c06050380c8649018ac00030681406000580c0a00018003a030b81c060b0280c0000018142203178a406071d80c0005018000e030282c060d1580c2625018000a030380006050680c0007018002e030001406000000c0a000181c16030004406000280c1a0001814000323800063b0000c0e050180000030281c06130000c7a0b018000a030000006050000c1600018340e0300014074f0880c0a17018001a030380006000280c000701814000300000060b1480c2e050181c4a0302800061f0380c003d018bc0a030002c06050000c0e110180000030581406000e80c0a00018a43e030880006070280c0000018140e03000ec06000680c00050182c92030280006170000c0007018000a031280006050980c1a0b0181c00030001406110380c0a0d018d400030f800062b0280c0e2f0181486031d81c06000580c26050183400030284406070000c001f018f40a030b84c06050000c22000191c56030381406000000c0a070180000030580006000280c00000181400030003406130380c00050180016030280006250000c0e000182c0a030001c06050000c00350185c3a032481406070680c0a0b018000e030000006000280c161101814760303800061d0000c1a050180052030280006000580c000d0181c0a031a80006050380c00000180000030001406000000c0a2b0183422030001c06290280c3e47018141a030587406070000c4a05018000e030280006000980c0043018000a030387c06050b80c3a070182c00030001406000000c0a250181c00030000006170280c220b01814000300000060d0000c0e05018ac6a030281c06000680c0000018000a03000f406050580c0000018000e0300014060b0000c0a000184400030380006130280c5207018143e030b82c06350000c00050181c26030280007490380c0011018340a031780006050000c0e000190c16030881406000000c0a000182c2e030980006070280c761d018140e030680006000000c00050185c22030283406001480c1607018000a030e80006052380c001f0181c000300014060d0380c0a000184c0003128d4060b0280c0e17018145e030001c06000980c00050180000030282c06070000c1a00018000a030589406051e80c000d0187c00030381407470000c0a07018bc160300000061d0280c00000181400030004c06000380c0005018441a030280006000000c0e0b018000a030001c06050000c16000180000030681406070000c0b11018000e0300034063b0280c860001814260303800060b0000c3e050180056030285c060d1280c3a2f0181c0a030002c06050380c7a000180022030581406000000c0a000180000030001c06110280c1a130181416030010c06070000c5e050182c0e030280006000e80c0000018d40a030384406050000c4a0701834000315814061f0000c0a000181c1a03000ec06000280c00000181400030000006290580c0e05018003e030281c060b0880c002b018000a030003406050000c2617018440e030001406001780c0a1d0180000030384c060d0280c2e070181400030000006000680c00050181c16030280007430380c00000182c0a03088a406050000c0e00018f400030001406000b80c0a0b018ac26030000006070280c1600018140e031a80006170000c5205018343a030280006110580c0007018000a030980006051580c00000181c7a0300014061d0380c0a130187c76030682c06000280c0e000181400030581c06000000c22050180000030280006070f80c00000184c0a030000006051480c00000182c00030381406000680c0a07018ec6a031789406000280c560b018142e030000006000380c1605018a400030280006000000c0e0d0185c0a030001c06050580c00110180000031e81406070000c0a00018340e030887c06000280c0000018141a030382c06250e80c00050180000030280006130000c00000181c0a030680006050380c2e290187416030001406111280c0a3b0182c00030001c061f0280c00000181400030000006070000c0005018bc0e030284406000680c1600018000a03038d406050000c22070180000030001406170580c0a000181c560300000060b0280c4a0d0181400030e80006000880c0e050184c00030281c06000000c6a00018340a030585c06050980c0025018000e0300014073d0000c0a2f0180016030380006000280c0007018143a030680006000000c26050181c00030283406290380c000b018000a030004c06050000c0e00018002e0300014060d1d80c0a000189422030000006070280c002b018140e0300000060b1a80c00050180000030280006000000c1a07018000a030002c06050f80c000d0181c000305814073b0380c0a170180000030000006000280c0e000181416030981c06001780c2e050182c1a030280006070000c5213018ac0a030000006050880c3e0b0180000030381406000000c0a0701844000300034062f0280c00000181400030007c06000380c000501800000302894060b0980c0e11018740a030001c06050680c00000180000030881406071480c0a35018000e030580006000280c1a000181400030385c061f0000c00050180016030284c06000000c001d0181c0a030b8bc06050380c5600018343e031ac1406000000c0a0b018001a030e81c06130280c16000181400030004406071280c0005018000e03028ac06000580c2200018000a030383406050000c00070185c00030f81406000000c0a290181c3a030982c060d0280c00000181400030580006000680c0e050184400030281c061d0000c4a17018000a031480006050000c1a000182c0e0300014062b0000c0a0d0184c5e030380006000280c00070181400030880006000980c16050181c00030287407350380c0000018000a030000006050580c0e00018bc220300014060b0f80c0a000180052030680006070280c0000018140e030002c06000000c00050189400030280006000000c0007018000a030004406050000c00000181c16030001406130380c0a000182c4a031580006000280c0e000181426030b81c06000000c1a050187400030287c06070880c160d018000a030000006050000c002b0184400030381406000580c0a07018342e03000a4060b0280c5e13018141a031280006000380c00050185c00030282c061f0000c0e00018000a030581c06050000c52000184c00030e81407070000c0a00018000e030000006000280c001701814220303800060d0000c00050180000030280006110680c2e0b0181c0a030000006050380c1600018003a030001406001580c0a000180000030f81c06250280c000d0181400030000006070b80c2205018000e0302800072f0000c001f01c340a030382e06051280c0007018a41a030581406000880c0a000181c26030000006000280c00000181416030687406000000c0e050182c00030281c06000000c00000187c0a030980006050000c3a0b018000e030b814060d0000c0a13018000003038ac06000280c00070181400030000006000580c00050181c000302800060b0380c1a250184c0a030000006050e80c0e0d0180000031481406110980c0a000185c00030580006070280c3e00018140e030000006000000c000501800160302844072b0000c26070182c0a030007c06050000c22170181c00030681406000380c0a0b0180000030003406000280c0e1d0181452030001c06000880c0005018004a030280006070580c0000018440a030e80006050680c00000180026030381407290b80c0a070180000030002c06000280c1a11018143e030580006170380c00050180000030280006000000c0e00018000a031281c06050000c00130182c00030001406070000c0a00018000e030005c061d0280c000b0181400030389406110000c16050184c00030280006000000c00000181c0a030003406050380c001f01800000300014060b0000c0a000180000030001c060d0280c2200018142e030002c06070680c2605018000e030280007250000c3a000185c0a030384c06050880c1a070187e16030001406000000c0a0d0181c00030000006000280c00000181400030000006130f80c0e050183400030281c06000e80c1611018000a030000006050000c2e00018000e030881406000580c0a0001874000303800060b0280c00070181400030983406000000c3e050181c22030282c06000380c0013018000a030580006050000c0e000180000030001406170680c0a1d0180016030000006070280c0000018140e030004406000000c1a050180000030280006000980c2207018000a030005c06050000c16000181c000300014071f0380c0a000183400030b80006000280c0e00018141a030001c060b0000c0005018443a030284c06070000c0000018000a030682c06050000c0000018002e0303814071d0000c0a070180000030000006130280c000001814160308800060d0380c00050182c26030280006000680c0e00018000a030001c06050000c000b0180023030001406070000c0a17018000e030980006110280c000d0181400030380006000580c2e0501800000302800060b0000c00000181c0a030004407050380c0000018001a030001406000000c0a000184c00030581c06000280c00000181400030680006070980c0005018000e030283407170880c00000182c0a030380006050000c000701844000300014060d0000c0a0b0181c00030000006000280c16000181400030004c06000000c0e050180000030281c06000580c1a00018000a030880006050000c000d018000e030001407130000c0a000180000038382c06000280c00070181422030580006000000c00050181c1a030280007110380c0000018000a030000006050000c0e000182c00030681606000000c0a000180000030003406070280c000b018140e030000006000000c160501800000302800070d0000c0007018000a030000006050580c00000181c000300414070b0380c0a000180000030000006000280c0e000181401030001c06000000c00050180000030280007070000c0000018000a030000207050000c0000018000103000000000

def oddCode (i : Nat) : Nat :=
  (factorWord >>> (9 * i)) % 512

def decodeMin (n code : Nat) := if code = 0 then n else code % 256

def decodePower (n code : Nat) : Option Nat :=
  if code = 0 then some n else if 256 ≤ code then some (code % 256) else none

def testPower (p n : Nat) : Option Nat := if p ^ Nat.log p n = n then some p else none

def validateOdd (i : Nat) : Bool :=
  let n := 2*i+1
  let p := minFacTable n
  let code := oddCode i
  decodeMin n code == p && decodePower n code == testPower p n

def allBlock (test : Nat → Bool) : Nat → Nat → Bool
  | 0, pos => test pos
  | bits+1,pos => allBlock test bits pos && allBlock test bits (pos+2^bits)

theorem block_covers {test : Nat → Bool} {i pos bits : Nat}
    (ok : allBlock test bits pos = true)
    (lo : pos ≤ i) (hi : i < pos+2^bits) : test i = true := by
  induction bits generalizing pos with
  | zero =>
    simp only [pow_zero] at hi
    obtain rfl : pos = i := by omega
    exact ok
  | succ bits ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    by_cases h : i < pos+2^bits
    · exact ih left lo h
    · exact ih right (by omega) (by rw [pow_succ] at hi; omega)

private theorem codes_ok_join {test : Nat → Bool} {bits pos : Nat}
    (left : allBlock test bits pos = true)
    (right : allBlock test bits (pos + 2^bits) = true) :
    allBlock test (bits+1) pos = true :=
  Bool.and_eq_true_iff.mpr ⟨left,right⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part0 : allBlock validateOdd 8 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part1 : allBlock validateOdd 8 256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part2 : allBlock validateOdd 8 512 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part3 : allBlock validateOdd 8 768 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part4 : allBlock validateOdd 8 1024 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part5 : allBlock validateOdd 8 1280 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part6 : allBlock validateOdd 8 1536 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part7 : allBlock validateOdd 8 1792 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part8 : allBlock validateOdd 8 2048 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part9 : allBlock validateOdd 8 2304 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part10 : allBlock validateOdd 8 2560 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part11 : allBlock validateOdd 8 2816 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part12 : allBlock validateOdd 8 3072 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part13 : allBlock validateOdd 8 3328 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part14 : allBlock validateOdd 8 3584 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part15 : allBlock validateOdd 8 3840 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part16 : allBlock validateOdd 8 4096 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part17 : allBlock validateOdd 8 4352 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part18 : allBlock validateOdd 8 4608 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part19 : allBlock validateOdd 8 4864 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part20 : allBlock validateOdd 8 5120 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part21 : allBlock validateOdd 8 5376 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part22 : allBlock validateOdd 8 5632 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part23 : allBlock validateOdd 8 5888 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part24 : allBlock validateOdd 8 6144 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part25 : allBlock validateOdd 8 6400 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part26 : allBlock validateOdd 8 6656 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part27 : allBlock validateOdd 8 6912 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part28 : allBlock validateOdd 8 7168 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part29 : allBlock validateOdd 8 7424 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part30 : allBlock validateOdd 8 7680 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part31 : allBlock validateOdd 8 7936 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part32 : allBlock validateOdd 8 8192 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part33 : allBlock validateOdd 8 8448 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part34 : allBlock validateOdd 8 8704 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part35 : allBlock validateOdd 8 8960 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part36 : allBlock validateOdd 8 9216 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part37 : allBlock validateOdd 8 9472 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part38 : allBlock validateOdd 8 9728 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part39 : allBlock validateOdd 8 9984 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part40 : allBlock validateOdd 8 10240 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part41 : allBlock validateOdd 8 10496 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part42 : allBlock validateOdd 8 10752 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part43 : allBlock validateOdd 8 11008 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part44 : allBlock validateOdd 8 11264 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part45 : allBlock validateOdd 8 11520 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part46 : allBlock validateOdd 8 11776 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part47 : allBlock validateOdd 8 12032 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part48 : allBlock validateOdd 8 12288 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part49 : allBlock validateOdd 8 12544 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part50 : allBlock validateOdd 8 12800 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part51 : allBlock validateOdd 8 13056 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part52 : allBlock validateOdd 8 13312 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part53 : allBlock validateOdd 8 13568 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part54 : allBlock validateOdd 8 13824 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part55 : allBlock validateOdd 8 14080 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part56 : allBlock validateOdd 8 14336 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part57 : allBlock validateOdd 8 14592 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part58 : allBlock validateOdd 8 14848 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part59 : allBlock validateOdd 8 15104 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part60 : allBlock validateOdd 8 15360 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part61 : allBlock validateOdd 8 15616 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part62 : allBlock validateOdd 8 15872 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part63 : allBlock validateOdd 8 16128 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part64 : allBlock validateOdd 8 16384 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part65 : allBlock validateOdd 8 16640 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part66 : allBlock validateOdd 8 16896 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part67 : allBlock validateOdd 8 17152 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part68 : allBlock validateOdd 8 17408 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part69 : allBlock validateOdd 8 17664 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part70 : allBlock validateOdd 8 17920 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part71 : allBlock validateOdd 8 18176 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part72 : allBlock validateOdd 8 18432 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part73 : allBlock validateOdd 8 18688 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part74 : allBlock validateOdd 8 18944 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part75 : allBlock validateOdd 8 19200 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part76 : allBlock validateOdd 8 19456 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part77 : allBlock validateOdd 8 19712 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part78 : allBlock validateOdd 8 19968 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part79 : allBlock validateOdd 8 20224 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part80 : allBlock validateOdd 8 20480 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part81 : allBlock validateOdd 8 20736 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part82 : allBlock validateOdd 8 20992 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part83 : allBlock validateOdd 8 21248 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part84 : allBlock validateOdd 8 21504 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part85 : allBlock validateOdd 8 21760 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part86 : allBlock validateOdd 8 22016 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part87 : allBlock validateOdd 8 22272 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part88 : allBlock validateOdd 8 22528 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part89 : allBlock validateOdd 8 22784 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part90 : allBlock validateOdd 8 23040 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part91 : allBlock validateOdd 8 23296 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part92 : allBlock validateOdd 8 23552 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part93 : allBlock validateOdd 8 23808 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part94 : allBlock validateOdd 8 24064 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part95 : allBlock validateOdd 8 24320 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part96 : allBlock validateOdd 8 24576 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part97 : allBlock validateOdd 8 24832 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part98 : allBlock validateOdd 8 25088 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part99 : allBlock validateOdd 8 25344 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part100 : allBlock validateOdd 8 25600 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part101 : allBlock validateOdd 8 25856 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part102 : allBlock validateOdd 8 26112 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part103 : allBlock validateOdd 8 26368 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part104 : allBlock validateOdd 8 26624 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part105 : allBlock validateOdd 8 26880 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part106 : allBlock validateOdd 8 27136 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part107 : allBlock validateOdd 8 27392 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part108 : allBlock validateOdd 8 27648 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part109 : allBlock validateOdd 8 27904 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part110 : allBlock validateOdd 8 28160 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part111 : allBlock validateOdd 8 28416 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part112 : allBlock validateOdd 8 28672 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part113 : allBlock validateOdd 8 28928 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part114 : allBlock validateOdd 8 29184 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part115 : allBlock validateOdd 8 29440 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part116 : allBlock validateOdd 8 29696 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part117 : allBlock validateOdd 8 29952 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part118 : allBlock validateOdd 8 30208 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part119 : allBlock validateOdd 8 30464 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part120 : allBlock validateOdd 8 30720 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part121 : allBlock validateOdd 8 30976 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part122 : allBlock validateOdd 8 31232 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part123 : allBlock validateOdd 8 31488 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part124 : allBlock validateOdd 8 31744 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part125 : allBlock validateOdd 8 32000 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part126 : allBlock validateOdd 8 32256 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def codes_ok_part127 : allBlock validateOdd 8 32512 = true := by decide +kernel

private def codes_ok_level9_0 : allBlock validateOdd 9 0 = true :=
  codes_ok_join (bits := 8) (pos := 0) codes_ok_part0 codes_ok_part1

private def codes_ok_level9_1 : allBlock validateOdd 9 512 = true :=
  codes_ok_join (bits := 8) (pos := 512) codes_ok_part2 codes_ok_part3

private def codes_ok_level9_2 : allBlock validateOdd 9 1024 = true :=
  codes_ok_join (bits := 8) (pos := 1024) codes_ok_part4 codes_ok_part5

private def codes_ok_level9_3 : allBlock validateOdd 9 1536 = true :=
  codes_ok_join (bits := 8) (pos := 1536) codes_ok_part6 codes_ok_part7

private def codes_ok_level9_4 : allBlock validateOdd 9 2048 = true :=
  codes_ok_join (bits := 8) (pos := 2048) codes_ok_part8 codes_ok_part9

private def codes_ok_level9_5 : allBlock validateOdd 9 2560 = true :=
  codes_ok_join (bits := 8) (pos := 2560) codes_ok_part10 codes_ok_part11

private def codes_ok_level9_6 : allBlock validateOdd 9 3072 = true :=
  codes_ok_join (bits := 8) (pos := 3072) codes_ok_part12 codes_ok_part13

private def codes_ok_level9_7 : allBlock validateOdd 9 3584 = true :=
  codes_ok_join (bits := 8) (pos := 3584) codes_ok_part14 codes_ok_part15

private def codes_ok_level9_8 : allBlock validateOdd 9 4096 = true :=
  codes_ok_join (bits := 8) (pos := 4096) codes_ok_part16 codes_ok_part17

private def codes_ok_level9_9 : allBlock validateOdd 9 4608 = true :=
  codes_ok_join (bits := 8) (pos := 4608) codes_ok_part18 codes_ok_part19

private def codes_ok_level9_10 : allBlock validateOdd 9 5120 = true :=
  codes_ok_join (bits := 8) (pos := 5120) codes_ok_part20 codes_ok_part21

private def codes_ok_level9_11 : allBlock validateOdd 9 5632 = true :=
  codes_ok_join (bits := 8) (pos := 5632) codes_ok_part22 codes_ok_part23

private def codes_ok_level9_12 : allBlock validateOdd 9 6144 = true :=
  codes_ok_join (bits := 8) (pos := 6144) codes_ok_part24 codes_ok_part25

private def codes_ok_level9_13 : allBlock validateOdd 9 6656 = true :=
  codes_ok_join (bits := 8) (pos := 6656) codes_ok_part26 codes_ok_part27

private def codes_ok_level9_14 : allBlock validateOdd 9 7168 = true :=
  codes_ok_join (bits := 8) (pos := 7168) codes_ok_part28 codes_ok_part29

private def codes_ok_level9_15 : allBlock validateOdd 9 7680 = true :=
  codes_ok_join (bits := 8) (pos := 7680) codes_ok_part30 codes_ok_part31

private def codes_ok_level9_16 : allBlock validateOdd 9 8192 = true :=
  codes_ok_join (bits := 8) (pos := 8192) codes_ok_part32 codes_ok_part33

private def codes_ok_level9_17 : allBlock validateOdd 9 8704 = true :=
  codes_ok_join (bits := 8) (pos := 8704) codes_ok_part34 codes_ok_part35

private def codes_ok_level9_18 : allBlock validateOdd 9 9216 = true :=
  codes_ok_join (bits := 8) (pos := 9216) codes_ok_part36 codes_ok_part37

private def codes_ok_level9_19 : allBlock validateOdd 9 9728 = true :=
  codes_ok_join (bits := 8) (pos := 9728) codes_ok_part38 codes_ok_part39

private def codes_ok_level9_20 : allBlock validateOdd 9 10240 = true :=
  codes_ok_join (bits := 8) (pos := 10240) codes_ok_part40 codes_ok_part41

private def codes_ok_level9_21 : allBlock validateOdd 9 10752 = true :=
  codes_ok_join (bits := 8) (pos := 10752) codes_ok_part42 codes_ok_part43

private def codes_ok_level9_22 : allBlock validateOdd 9 11264 = true :=
  codes_ok_join (bits := 8) (pos := 11264) codes_ok_part44 codes_ok_part45

private def codes_ok_level9_23 : allBlock validateOdd 9 11776 = true :=
  codes_ok_join (bits := 8) (pos := 11776) codes_ok_part46 codes_ok_part47

private def codes_ok_level9_24 : allBlock validateOdd 9 12288 = true :=
  codes_ok_join (bits := 8) (pos := 12288) codes_ok_part48 codes_ok_part49

private def codes_ok_level9_25 : allBlock validateOdd 9 12800 = true :=
  codes_ok_join (bits := 8) (pos := 12800) codes_ok_part50 codes_ok_part51

private def codes_ok_level9_26 : allBlock validateOdd 9 13312 = true :=
  codes_ok_join (bits := 8) (pos := 13312) codes_ok_part52 codes_ok_part53

private def codes_ok_level9_27 : allBlock validateOdd 9 13824 = true :=
  codes_ok_join (bits := 8) (pos := 13824) codes_ok_part54 codes_ok_part55

private def codes_ok_level9_28 : allBlock validateOdd 9 14336 = true :=
  codes_ok_join (bits := 8) (pos := 14336) codes_ok_part56 codes_ok_part57

private def codes_ok_level9_29 : allBlock validateOdd 9 14848 = true :=
  codes_ok_join (bits := 8) (pos := 14848) codes_ok_part58 codes_ok_part59

private def codes_ok_level9_30 : allBlock validateOdd 9 15360 = true :=
  codes_ok_join (bits := 8) (pos := 15360) codes_ok_part60 codes_ok_part61

private def codes_ok_level9_31 : allBlock validateOdd 9 15872 = true :=
  codes_ok_join (bits := 8) (pos := 15872) codes_ok_part62 codes_ok_part63

private def codes_ok_level9_32 : allBlock validateOdd 9 16384 = true :=
  codes_ok_join (bits := 8) (pos := 16384) codes_ok_part64 codes_ok_part65

private def codes_ok_level9_33 : allBlock validateOdd 9 16896 = true :=
  codes_ok_join (bits := 8) (pos := 16896) codes_ok_part66 codes_ok_part67

private def codes_ok_level9_34 : allBlock validateOdd 9 17408 = true :=
  codes_ok_join (bits := 8) (pos := 17408) codes_ok_part68 codes_ok_part69

private def codes_ok_level9_35 : allBlock validateOdd 9 17920 = true :=
  codes_ok_join (bits := 8) (pos := 17920) codes_ok_part70 codes_ok_part71

private def codes_ok_level9_36 : allBlock validateOdd 9 18432 = true :=
  codes_ok_join (bits := 8) (pos := 18432) codes_ok_part72 codes_ok_part73

private def codes_ok_level9_37 : allBlock validateOdd 9 18944 = true :=
  codes_ok_join (bits := 8) (pos := 18944) codes_ok_part74 codes_ok_part75

private def codes_ok_level9_38 : allBlock validateOdd 9 19456 = true :=
  codes_ok_join (bits := 8) (pos := 19456) codes_ok_part76 codes_ok_part77

private def codes_ok_level9_39 : allBlock validateOdd 9 19968 = true :=
  codes_ok_join (bits := 8) (pos := 19968) codes_ok_part78 codes_ok_part79

private def codes_ok_level9_40 : allBlock validateOdd 9 20480 = true :=
  codes_ok_join (bits := 8) (pos := 20480) codes_ok_part80 codes_ok_part81

private def codes_ok_level9_41 : allBlock validateOdd 9 20992 = true :=
  codes_ok_join (bits := 8) (pos := 20992) codes_ok_part82 codes_ok_part83

private def codes_ok_level9_42 : allBlock validateOdd 9 21504 = true :=
  codes_ok_join (bits := 8) (pos := 21504) codes_ok_part84 codes_ok_part85

private def codes_ok_level9_43 : allBlock validateOdd 9 22016 = true :=
  codes_ok_join (bits := 8) (pos := 22016) codes_ok_part86 codes_ok_part87

private def codes_ok_level9_44 : allBlock validateOdd 9 22528 = true :=
  codes_ok_join (bits := 8) (pos := 22528) codes_ok_part88 codes_ok_part89

private def codes_ok_level9_45 : allBlock validateOdd 9 23040 = true :=
  codes_ok_join (bits := 8) (pos := 23040) codes_ok_part90 codes_ok_part91

private def codes_ok_level9_46 : allBlock validateOdd 9 23552 = true :=
  codes_ok_join (bits := 8) (pos := 23552) codes_ok_part92 codes_ok_part93

private def codes_ok_level9_47 : allBlock validateOdd 9 24064 = true :=
  codes_ok_join (bits := 8) (pos := 24064) codes_ok_part94 codes_ok_part95

private def codes_ok_level9_48 : allBlock validateOdd 9 24576 = true :=
  codes_ok_join (bits := 8) (pos := 24576) codes_ok_part96 codes_ok_part97

private def codes_ok_level9_49 : allBlock validateOdd 9 25088 = true :=
  codes_ok_join (bits := 8) (pos := 25088) codes_ok_part98 codes_ok_part99

private def codes_ok_level9_50 : allBlock validateOdd 9 25600 = true :=
  codes_ok_join (bits := 8) (pos := 25600) codes_ok_part100 codes_ok_part101

private def codes_ok_level9_51 : allBlock validateOdd 9 26112 = true :=
  codes_ok_join (bits := 8) (pos := 26112) codes_ok_part102 codes_ok_part103

private def codes_ok_level9_52 : allBlock validateOdd 9 26624 = true :=
  codes_ok_join (bits := 8) (pos := 26624) codes_ok_part104 codes_ok_part105

private def codes_ok_level9_53 : allBlock validateOdd 9 27136 = true :=
  codes_ok_join (bits := 8) (pos := 27136) codes_ok_part106 codes_ok_part107

private def codes_ok_level9_54 : allBlock validateOdd 9 27648 = true :=
  codes_ok_join (bits := 8) (pos := 27648) codes_ok_part108 codes_ok_part109

private def codes_ok_level9_55 : allBlock validateOdd 9 28160 = true :=
  codes_ok_join (bits := 8) (pos := 28160) codes_ok_part110 codes_ok_part111

private def codes_ok_level9_56 : allBlock validateOdd 9 28672 = true :=
  codes_ok_join (bits := 8) (pos := 28672) codes_ok_part112 codes_ok_part113

private def codes_ok_level9_57 : allBlock validateOdd 9 29184 = true :=
  codes_ok_join (bits := 8) (pos := 29184) codes_ok_part114 codes_ok_part115

private def codes_ok_level9_58 : allBlock validateOdd 9 29696 = true :=
  codes_ok_join (bits := 8) (pos := 29696) codes_ok_part116 codes_ok_part117

private def codes_ok_level9_59 : allBlock validateOdd 9 30208 = true :=
  codes_ok_join (bits := 8) (pos := 30208) codes_ok_part118 codes_ok_part119

private def codes_ok_level9_60 : allBlock validateOdd 9 30720 = true :=
  codes_ok_join (bits := 8) (pos := 30720) codes_ok_part120 codes_ok_part121

private def codes_ok_level9_61 : allBlock validateOdd 9 31232 = true :=
  codes_ok_join (bits := 8) (pos := 31232) codes_ok_part122 codes_ok_part123

private def codes_ok_level9_62 : allBlock validateOdd 9 31744 = true :=
  codes_ok_join (bits := 8) (pos := 31744) codes_ok_part124 codes_ok_part125

private def codes_ok_level9_63 : allBlock validateOdd 9 32256 = true :=
  codes_ok_join (bits := 8) (pos := 32256) codes_ok_part126 codes_ok_part127

private def codes_ok_level10_0 : allBlock validateOdd 10 0 = true :=
  codes_ok_join (bits := 9) (pos := 0) codes_ok_level9_0 codes_ok_level9_1

private def codes_ok_level10_1 : allBlock validateOdd 10 1024 = true :=
  codes_ok_join (bits := 9) (pos := 1024) codes_ok_level9_2 codes_ok_level9_3

private def codes_ok_level10_2 : allBlock validateOdd 10 2048 = true :=
  codes_ok_join (bits := 9) (pos := 2048) codes_ok_level9_4 codes_ok_level9_5

private def codes_ok_level10_3 : allBlock validateOdd 10 3072 = true :=
  codes_ok_join (bits := 9) (pos := 3072) codes_ok_level9_6 codes_ok_level9_7

private def codes_ok_level10_4 : allBlock validateOdd 10 4096 = true :=
  codes_ok_join (bits := 9) (pos := 4096) codes_ok_level9_8 codes_ok_level9_9

private def codes_ok_level10_5 : allBlock validateOdd 10 5120 = true :=
  codes_ok_join (bits := 9) (pos := 5120) codes_ok_level9_10 codes_ok_level9_11

private def codes_ok_level10_6 : allBlock validateOdd 10 6144 = true :=
  codes_ok_join (bits := 9) (pos := 6144) codes_ok_level9_12 codes_ok_level9_13

private def codes_ok_level10_7 : allBlock validateOdd 10 7168 = true :=
  codes_ok_join (bits := 9) (pos := 7168) codes_ok_level9_14 codes_ok_level9_15

private def codes_ok_level10_8 : allBlock validateOdd 10 8192 = true :=
  codes_ok_join (bits := 9) (pos := 8192) codes_ok_level9_16 codes_ok_level9_17

private def codes_ok_level10_9 : allBlock validateOdd 10 9216 = true :=
  codes_ok_join (bits := 9) (pos := 9216) codes_ok_level9_18 codes_ok_level9_19

private def codes_ok_level10_10 : allBlock validateOdd 10 10240 = true :=
  codes_ok_join (bits := 9) (pos := 10240) codes_ok_level9_20 codes_ok_level9_21

private def codes_ok_level10_11 : allBlock validateOdd 10 11264 = true :=
  codes_ok_join (bits := 9) (pos := 11264) codes_ok_level9_22 codes_ok_level9_23

private def codes_ok_level10_12 : allBlock validateOdd 10 12288 = true :=
  codes_ok_join (bits := 9) (pos := 12288) codes_ok_level9_24 codes_ok_level9_25

private def codes_ok_level10_13 : allBlock validateOdd 10 13312 = true :=
  codes_ok_join (bits := 9) (pos := 13312) codes_ok_level9_26 codes_ok_level9_27

private def codes_ok_level10_14 : allBlock validateOdd 10 14336 = true :=
  codes_ok_join (bits := 9) (pos := 14336) codes_ok_level9_28 codes_ok_level9_29

private def codes_ok_level10_15 : allBlock validateOdd 10 15360 = true :=
  codes_ok_join (bits := 9) (pos := 15360) codes_ok_level9_30 codes_ok_level9_31

private def codes_ok_level10_16 : allBlock validateOdd 10 16384 = true :=
  codes_ok_join (bits := 9) (pos := 16384) codes_ok_level9_32 codes_ok_level9_33

private def codes_ok_level10_17 : allBlock validateOdd 10 17408 = true :=
  codes_ok_join (bits := 9) (pos := 17408) codes_ok_level9_34 codes_ok_level9_35

private def codes_ok_level10_18 : allBlock validateOdd 10 18432 = true :=
  codes_ok_join (bits := 9) (pos := 18432) codes_ok_level9_36 codes_ok_level9_37

private def codes_ok_level10_19 : allBlock validateOdd 10 19456 = true :=
  codes_ok_join (bits := 9) (pos := 19456) codes_ok_level9_38 codes_ok_level9_39

private def codes_ok_level10_20 : allBlock validateOdd 10 20480 = true :=
  codes_ok_join (bits := 9) (pos := 20480) codes_ok_level9_40 codes_ok_level9_41

private def codes_ok_level10_21 : allBlock validateOdd 10 21504 = true :=
  codes_ok_join (bits := 9) (pos := 21504) codes_ok_level9_42 codes_ok_level9_43

private def codes_ok_level10_22 : allBlock validateOdd 10 22528 = true :=
  codes_ok_join (bits := 9) (pos := 22528) codes_ok_level9_44 codes_ok_level9_45

private def codes_ok_level10_23 : allBlock validateOdd 10 23552 = true :=
  codes_ok_join (bits := 9) (pos := 23552) codes_ok_level9_46 codes_ok_level9_47

private def codes_ok_level10_24 : allBlock validateOdd 10 24576 = true :=
  codes_ok_join (bits := 9) (pos := 24576) codes_ok_level9_48 codes_ok_level9_49

private def codes_ok_level10_25 : allBlock validateOdd 10 25600 = true :=
  codes_ok_join (bits := 9) (pos := 25600) codes_ok_level9_50 codes_ok_level9_51

private def codes_ok_level10_26 : allBlock validateOdd 10 26624 = true :=
  codes_ok_join (bits := 9) (pos := 26624) codes_ok_level9_52 codes_ok_level9_53

private def codes_ok_level10_27 : allBlock validateOdd 10 27648 = true :=
  codes_ok_join (bits := 9) (pos := 27648) codes_ok_level9_54 codes_ok_level9_55

private def codes_ok_level10_28 : allBlock validateOdd 10 28672 = true :=
  codes_ok_join (bits := 9) (pos := 28672) codes_ok_level9_56 codes_ok_level9_57

private def codes_ok_level10_29 : allBlock validateOdd 10 29696 = true :=
  codes_ok_join (bits := 9) (pos := 29696) codes_ok_level9_58 codes_ok_level9_59

private def codes_ok_level10_30 : allBlock validateOdd 10 30720 = true :=
  codes_ok_join (bits := 9) (pos := 30720) codes_ok_level9_60 codes_ok_level9_61

private def codes_ok_level10_31 : allBlock validateOdd 10 31744 = true :=
  codes_ok_join (bits := 9) (pos := 31744) codes_ok_level9_62 codes_ok_level9_63

private def codes_ok_level11_0 : allBlock validateOdd 11 0 = true :=
  codes_ok_join (bits := 10) (pos := 0) codes_ok_level10_0 codes_ok_level10_1

private def codes_ok_level11_1 : allBlock validateOdd 11 2048 = true :=
  codes_ok_join (bits := 10) (pos := 2048) codes_ok_level10_2 codes_ok_level10_3

private def codes_ok_level11_2 : allBlock validateOdd 11 4096 = true :=
  codes_ok_join (bits := 10) (pos := 4096) codes_ok_level10_4 codes_ok_level10_5

private def codes_ok_level11_3 : allBlock validateOdd 11 6144 = true :=
  codes_ok_join (bits := 10) (pos := 6144) codes_ok_level10_6 codes_ok_level10_7

private def codes_ok_level11_4 : allBlock validateOdd 11 8192 = true :=
  codes_ok_join (bits := 10) (pos := 8192) codes_ok_level10_8 codes_ok_level10_9

private def codes_ok_level11_5 : allBlock validateOdd 11 10240 = true :=
  codes_ok_join (bits := 10) (pos := 10240) codes_ok_level10_10 codes_ok_level10_11

private def codes_ok_level11_6 : allBlock validateOdd 11 12288 = true :=
  codes_ok_join (bits := 10) (pos := 12288) codes_ok_level10_12 codes_ok_level10_13

private def codes_ok_level11_7 : allBlock validateOdd 11 14336 = true :=
  codes_ok_join (bits := 10) (pos := 14336) codes_ok_level10_14 codes_ok_level10_15

private def codes_ok_level11_8 : allBlock validateOdd 11 16384 = true :=
  codes_ok_join (bits := 10) (pos := 16384) codes_ok_level10_16 codes_ok_level10_17

private def codes_ok_level11_9 : allBlock validateOdd 11 18432 = true :=
  codes_ok_join (bits := 10) (pos := 18432) codes_ok_level10_18 codes_ok_level10_19

private def codes_ok_level11_10 : allBlock validateOdd 11 20480 = true :=
  codes_ok_join (bits := 10) (pos := 20480) codes_ok_level10_20 codes_ok_level10_21

private def codes_ok_level11_11 : allBlock validateOdd 11 22528 = true :=
  codes_ok_join (bits := 10) (pos := 22528) codes_ok_level10_22 codes_ok_level10_23

private def codes_ok_level11_12 : allBlock validateOdd 11 24576 = true :=
  codes_ok_join (bits := 10) (pos := 24576) codes_ok_level10_24 codes_ok_level10_25

private def codes_ok_level11_13 : allBlock validateOdd 11 26624 = true :=
  codes_ok_join (bits := 10) (pos := 26624) codes_ok_level10_26 codes_ok_level10_27

private def codes_ok_level11_14 : allBlock validateOdd 11 28672 = true :=
  codes_ok_join (bits := 10) (pos := 28672) codes_ok_level10_28 codes_ok_level10_29

private def codes_ok_level11_15 : allBlock validateOdd 11 30720 = true :=
  codes_ok_join (bits := 10) (pos := 30720) codes_ok_level10_30 codes_ok_level10_31

private def codes_ok_level12_0 : allBlock validateOdd 12 0 = true :=
  codes_ok_join (bits := 11) (pos := 0) codes_ok_level11_0 codes_ok_level11_1

private def codes_ok_level12_1 : allBlock validateOdd 12 4096 = true :=
  codes_ok_join (bits := 11) (pos := 4096) codes_ok_level11_2 codes_ok_level11_3

private def codes_ok_level12_2 : allBlock validateOdd 12 8192 = true :=
  codes_ok_join (bits := 11) (pos := 8192) codes_ok_level11_4 codes_ok_level11_5

private def codes_ok_level12_3 : allBlock validateOdd 12 12288 = true :=
  codes_ok_join (bits := 11) (pos := 12288) codes_ok_level11_6 codes_ok_level11_7

private def codes_ok_level12_4 : allBlock validateOdd 12 16384 = true :=
  codes_ok_join (bits := 11) (pos := 16384) codes_ok_level11_8 codes_ok_level11_9

private def codes_ok_level12_5 : allBlock validateOdd 12 20480 = true :=
  codes_ok_join (bits := 11) (pos := 20480) codes_ok_level11_10 codes_ok_level11_11

private def codes_ok_level12_6 : allBlock validateOdd 12 24576 = true :=
  codes_ok_join (bits := 11) (pos := 24576) codes_ok_level11_12 codes_ok_level11_13

private def codes_ok_level12_7 : allBlock validateOdd 12 28672 = true :=
  codes_ok_join (bits := 11) (pos := 28672) codes_ok_level11_14 codes_ok_level11_15

private def codes_ok_level13_0 : allBlock validateOdd 13 0 = true :=
  codes_ok_join (bits := 12) (pos := 0) codes_ok_level12_0 codes_ok_level12_1

private def codes_ok_level13_1 : allBlock validateOdd 13 8192 = true :=
  codes_ok_join (bits := 12) (pos := 8192) codes_ok_level12_2 codes_ok_level12_3

private def codes_ok_level13_2 : allBlock validateOdd 13 16384 = true :=
  codes_ok_join (bits := 12) (pos := 16384) codes_ok_level12_4 codes_ok_level12_5

private def codes_ok_level13_3 : allBlock validateOdd 13 24576 = true :=
  codes_ok_join (bits := 12) (pos := 24576) codes_ok_level12_6 codes_ok_level12_7

private def codes_ok_level14_0 : allBlock validateOdd 14 0 = true :=
  codes_ok_join (bits := 13) (pos := 0) codes_ok_level13_0 codes_ok_level13_1

private def codes_ok_level14_1 : allBlock validateOdd 14 16384 = true :=
  codes_ok_join (bits := 13) (pos := 16384) codes_ok_level13_2 codes_ok_level13_3

private def codes_ok_level15_0 : allBlock validateOdd 15 0 = true :=
  codes_ok_join (bits := 14) (pos := 0) codes_ok_level14_0 codes_ok_level14_1

private theorem codes_ok : allBlock validateOdd 15 0 = true := codes_ok_level15_0

theorem decode_odd {n : Nat} (odd : n%2 = 1) (bound : n < 65536) :
    decodeMin n (oddCode (n/2)) = n.minFac ∧
    decodePower n (oddCode (n/2)) = testPower n.minFac n := by
  have h := block_covers (i := n/2) codes_ok (Nat.zero_le _) (by norm_num; omega)
  have eq : 2*(n/2)+1=n := by omega
  simpa only [validateOdd,eq,minFacTable_eq,Bool.and_eq_true,beq_iff_eq] using h

def minFacPacked (n : Nat) : Nat :=
  if n%2 = 0 then 2 else if n < 65536 then decodeMin n (oddCode (n/2)) else minFacTable n

def powerBasePacked (n : Nat) : Option Nat :=
  if n%2 = 0 then testPower 2 n
  else if n < 65536 then decodePower n (oddCode (n/2)) else testPower (minFacTable n) n

theorem even_min {n : Nat} (ev : n%2 = 0) : n.minFac = 2 := by
  rw [Nat.minFac_eq,if_pos (Nat.dvd_iff_mod_eq_zero.mpr ev)]

@[simp] theorem minFacPacked_eq (n : Nat) : minFacPacked n = n.minFac := by
  rw [minFacPacked]
  split
  · exact (even_min ‹_›).symm
  · split
    · exact (decode_odd (by omega) ‹_›).1
    · exact minFacTable_eq _

@[simp] theorem powerBasePacked_eq (n : Nat) : powerBasePacked n = testPower n.minFac n := by
  rw [powerBasePacked]
  split
  · rw [even_min ‹_›]
  · split
    · exact (decode_odd (by omega) ‹_›).2
    · rw [minFacTable_eq]

end TenSearch.Fast

end

section

namespace TenSearch

structure Numerics where
  minFac : ℕ → ℕ
  factors : ℕ → List ℕ
  sort : List ℕ → List ℕ

structure Numerics.Valid (c : Numerics) : Prop where
  mf : ∀ n, c.minFac n = n.minFac
  fac : ∀ n, c.factors n = n.primeFactorsList
  sorted : ∀ xs, c.sort xs = xs.toFinset.sort (· ≤ ·)

namespace Numerics

def forcedList (c : Numerics) (s : St) : List ℕ :=
  c.sort (if 2 ∣ s.used then c.factors s.A else 2 :: c.factors s.A)

def blocked (f : List ℕ) (k : ℕ) (s : St) : Bool :=
  decide (s.B ≤ s.A ∨ s.A.gcd s.used ≠ 1 ∨ k < f.length ∨
    (2 ∣ s.used ∧ ¬ 2^k ∣ s.B))

def candidateAt (c : Numerics) (s : St) (y : ℕ) : List (ℕ × ℕ) :=
  let p := c.minFac y
  if admissible s p y && p ^ Nat.log p y == y then [(p,y)] else []

def enumerate (c : Numerics) (f : List ℕ) (k hi : ℕ) (s : St) : List (ℕ × ℕ) :=
  let fixed := f.flatMap (forcedPowers s hi)
  if k ≤ f.length then fixed
  else if k = f.length+1 then
    let sup := c.sort (f ++ c.factors s.B)
    fixed ++ (USmooth.products sup (hi+1)).flatMap (fun z => c.candidateAt s (z-1))
  else
    (List.range' s.lo (hi+1-s.lo)).flatMap (c.candidateAt s)

def req (c : Numerics) (f : List ℕ) (s : St) : List (ℕ × ℕ) :=
  f.map (fun p => (p, max (if p = 2 then 8 else 1) ((c.factors s.A).count p)))

def upper (f : List (ℕ × ℕ)) (k : ℕ) (s : St) : ℕ :=
  let test := fun x => boundAllows f (k-f.length) x s
  if !test s.lo then s.lo-1
  else
    let cap := max s.lo ((2^k-1)*s.A/(s.B-s.A)+1)
    bisect test (Nat.log2 cap+2) s.lo cap

def run (c : Numerics) : ℕ → St → Bool
  | 0,s => s.A != s.B
  | k+1,s =>
    let f := c.forcedList s
    blocked f (k+1) s ||
      (if k = 0 then (c.candidateAt s (s.A/(s.B-s.A))).all (fun py => c.run k (next s py.1 py.2))
       else
         let r := c.req f s
         let hi := upper r (k+1) s
         !boundAllows r (k+1-r.length) (hi+1) s &&
           (c.enumerate f (k+1) hi s).all (fun py => c.run k (next s py.1 py.2)))

end Numerics
end TenSearch

end

section

namespace TenSearch
namespace Numerics

variable {c : Numerics} (hc : c.Valid)
include hc

theorem forcedList_eq (s : St) : c.forcedList s = (forced s).sort (·≤·) := by
  simp only [forcedList, hc.sorted, hc.fac, forced]
  split <;> simp only [List.toFinset_cons, Nat.primeFactors]

theorem blocked_eq (s : St) (k : ℕ) : blocked (c.forcedList s) k s = TenSearch.blocked k s := by
  simp only [Numerics.blocked, TenSearch.blocked, forcedList_eq hc, Finset.length_sort]

theorem candidateAt_eq (s : St) : c.candidateAt s = TenSearch.candidateAt s := by
  funext y
  simp [candidateAt, TenSearch.candidateAt, hc.mf]

theorem enumerate_eq (s : St) (k hi : ℕ) :
    c.enumerate (c.forcedList s) k hi s = TenSearch.enumerate USmooth.products k hi s := by
  simp only [enumerate, TenSearch.enumerate, forcedList_eq hc, Finset.length_sort,
    hc.sorted,hc.fac,candidateAt_eq hc, List.toFinset_append, Finset.sort_toFinset, Nat.primeFactors]

theorem req_eq (s : St) : c.req (c.forcedList s) s = TenSearch.req s := by
  simp only [req, TenSearch.req, forcedList_eq hc, hc.fac, Nat.primeFactorsList_count_eq]

theorem run_eq (k : ℕ) (s : St) : c.run k s = TenSearch.run k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [run, TenSearch.run, ih, blocked_eq hc, candidateAt_eq hc, enumerate_eq hc, req_eq hc]
    by_cases h : k = 0
    · subst k
      simp [TenSearch.guard, choices]
    · have h' : k+1 ≠ 1 := by omega
      have hb : (k+1 == 1) = false := beq_eq_false_iff_ne.mpr h'
      simp only [h, if_false, TenSearch.guard, hb, h', Bool.false_or, choices]
      rfl

end Numerics

end TenSearch

end

section

namespace TenSearch.Fast

/-- Structural fuel avoids executing the well-founded recursion in primeFactorsList. -/
def factorLoop (smallest : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n =>
    if n < 2 then [] else
      let p := smallest n
      p :: factorLoop smallest k (n / p)

theorem factorLoop_eq (smallest : ℕ → ℕ) (correct : ∀ n, smallest n = n.minFac)
    (fuel n : ℕ) (enough : n ≤ fuel) :
    factorLoop smallest fuel n = n.primeFactorsList := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    simp [hn, factorLoop]
  | succ k ih =>
    rcases n with _ | (_ | n)
    · simp [factorLoop]
    · simp [factorLoop]
    · have hp : 1 < (n+2).minFac := (Nat.minFac_prime (by omega : n+2 ≠ 1)).one_lt
      have dec : (n+2)/(n+2).minFac < n+2 := Nat.div_lt_self (by omega) hp
      change n+2 ≤ k+1 at enough
      have hk : (n+2)/(n+2).minFac ≤ k := by omega
      rw [factorLoop, if_neg (by omega), correct, Nat.primeFactorsList_add_two]
      exact congrArg (List.cons _) (ih _ hk)

end TenSearch.Fast

end

section

namespace TenSearch.Fast

def sorted (xs : List ℕ) : List ℕ := xs.dedup.insertionSort (· ≤ ·)

theorem sorted_eq (xs : List ℕ) : sorted xs = xs.toFinset.sort (· ≤ ·) := by
  have perm : xs.dedup.Perm (xs.toFinset.sort (· ≤ ·)) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (Finset.sort_nodup ..)).mpr
    intro x
    simp
  exact ((List.perm_insertionSort (· ≤ ·) xs.dedup).trans perm).eq_of_pairwise'
    (List.pairwise_insertionSort ..) (Finset.pairwise_sort ..)

end TenSearch.Fast

end

section

namespace TenSearch

def packedNumerics : Numerics :=
  ⟨Fast.minFacPacked, fun n => Fast.factorLoop Fast.minFacPacked n n, Fast.sorted⟩

theorem packedNumerics_valid : packedNumerics.Valid :=
  ⟨Fast.minFacPacked_eq, fun n => Fast.factorLoop_eq _ Fast.minFacPacked_eq n n (by rfl),
    Fast.sorted_eq⟩

def packedCandidate (s : St) (y : Nat) : List (Nat × Nat) :=
  match Fast.powerBasePacked y with
  | none => []
  | some p => if admissible s p y then [(p,y)] else []

theorem packedCandidate_eq (s : St) (y : Nat) :
    packedCandidate s y = candidateAt s y := by
  simp only [packedCandidate,Fast.powerBasePacked_eq,Fast.testPower,candidateAt]
  by_cases hp : y.minFac^(Nat.log y.minFac y)=y <;> simp [hp]

end TenSearch

end

section

namespace TenSearch.Dense

def pageWords : Array Nat := #[0x100fb03f300f100ef00e900e500e300df00d300c700c500c100bf00b500b300ad0da900a700a3009d00970095008b008900830280007f057d0b790071006d006b006700650061005900530351004f0049004700430240003d003b00350731002f002b002900250220001f001d031b05190017001300110210000d000b03090208000700050204000300020001,
  0x100fd00f700f300eb00e700df00d300cf00cd00c900c100bb00b700b100af00a500a300990091008d0085007f007b0075006f136900670061005d005b07570051004b003d00390037003300251121001b00190015000f000d000700010200,
  0x100f900f500ef00e700e300dd03d900d700cf00c500bd00b300ab00a500a100950093008d00870083008100770571006b00690065005f005900570051004b0041003b00390033002d0023001d1711000b00090200,
  0x100fd00fb00f500f100e500df00d700d100cb00c71fc100b900b300ad00a900a10097008f008b007700730071006d005f005b005900551d490047003d003b00370035002b0029001d001300050001,
  0x100ff00fd00eb00e100d500cf00cd00c700c100bd00b100a900a3009d0093008b0081007f00690063005d0055004f004900450043003f002d00270025001b0019000f000900070200,
  0x100fb00f300e700db00d500d100cf00cb00c900bf00b300ad00ab00a7009f009900950093008f008100770065005d2559005700510b33002f00290027001b001700150011000b00090003,
  0x100fd00fb00f700f100df00d900d300cd00c500bb00b900ad00a300a1009d299100850083007f00790065005b00550053004d004900470041003d002f002b0023001f00170011000d0007,
  0x100f700ed00eb00e100db00d300cf00cd00c900c300bb00b5009f009d008d008b00790073006d0061005700550051004f004b00452b3900370027001f00130009,
  0x100f900f500ef00e900e100dd00db00cb00c300bf00bd00ad00a52fa1009f009b0d95038b008300710069005f005d0059005300510041003f003300290027002300210015000f00050200,
  0x100fd00f700f500ef00eb00e300d900c700ad00a900a3009b008f0089008500770071006b0761005f00590055004f004d004900430035002f002b00250023001d00070005,
  0x135f900f300f100ed00e700e500d900cf00c100bd00b500ab00a9009f009900970093008b00850081007f007b0075006f00670063006100570049003d003900310021001f0013,
  0x100fb00f500e900e100dd00cf00cb00c300b900b7009b00990093008d0089007b006f0065005d005700510047003f002d00290023001b001500110003,
  0x100fb00f700f100eb00e500e300c700bb00b900b500b3009d009500910089008300770073006d0061005f005b004105350031002f00250011000b0007,
  0x100ff00fd00f300e700e500db00d500d300cd00c900c700bd00b700ab00a33b99008d008b008700850081007900690055004f003f003d002d002b0021001f0013000f00030001,
  0x100f900ef00ed00db00d500d100c300b900b700b1009b0095008f3d890087007d00750071006b005d00590057004b003b0035002f00270021001d00170009,
  0x100fd00fb00ef00e900d900d300d100bb00b500b300ad00a700a300a10095007f006b0067005b00590053004f004d004700430031002900250017000d000b0007,
  0x100fd00f300f100e700c900c100bb00b100af00a500a3009d0093009100870085007b0079007300690051003f003d0039002b00250021001f000f00030200,
  0x100fb00f500ef00e700d700d100c500c300ab00a700a500a1009b008d438900830081006f00690063005f0059004700450039002d00270015000b0005,
  0x100fd00df00d100cd00c100bf00b900b500b300af0097008f007d007900730071005f00530047004100370031002b00290023001f001d000d,
  0x100ff00f900f300ed00eb00df00d900d500c300bb47b100af009f009d00930091008b00870081007b006d00690067005d0057004f00490045004300371131002d00270019000d0007,
  0x100e700e300d549d100cb00bd00b700b100a1009f0099008d00750071006f006b0059004d0045003b0033002f0021001b,
  0x100f700d700cd00c500c100bb00b5009b00970091008f0083007f007d006b00670065005f004900430041003d0037002b00290025001f00170011000b0005,
  0x100f900f700ed00eb00e500e100db00d900d300cf00c300bd00b500af00a9009f009700930075006f006d00690055004f0045003d003900330025001b001900150013000f00090007,
  0x100ff00f500f300e900e100d500cb00c900bf00b900b300a5009f009b0095008d007b00770063005d0041003300270023000f0009,
  0x100fd00f500eb00e500df00d900d700d100c700c100b900b300ad00a7009d009b008f0085007f007d0077007100674f610055004d00490043003b00370035001d00130007,
  0x100fd00ed00db00cf00c700b500b100ab00a900a303a100990097009300810079005b00510049004500330031001b0015,
  0x100ff00fb00f353e900e300d700d500cf13cb00c900b900b100ad00ab00a7009300890087007d007b006b00690051004d003f0035002f002d002300210017001100050003,
  0x100f700ef00d900d700d100c500bf00a7009d00910083007f0073006b006500590055004f00470041003b00370031002f002500230005,
  0x100f900f300e100c900b700b500a500a30099008d008b008100730055004f004b0045003d0033002d002b0027001900130009,
  0x100f900f500e100db00d700c500b700b300a700a5009f0099009500890087007d007b0075007100690063005d0053004b0041003f0039003500230021001b0009,
  0x100fd00f759f100ef00e300dd00cb00c700c500c100bb00ad00a10095008f00890071006d004f004d0049003d002f002b002500170013000b00070001,
  0x100ff00f300eb00e700e100d300bb00b500af00a5009d0099009700910085007b007500670051004b00490039001b000f000d0001,
  0x100ff00fb00ef00ed00e700e300c500c300b900b100ab00a10089007d0077006900650063005f0051004d00470033002d00290027001d001b00110200,
  0x100fb00f500f100e900e500dd00d700c700c100b500b300af00a1009700950085007d0073005f005b0059004f0049004100350013000d,
  0x100f700ed00e500e100db00bd00b700a3009f009d009100870085007f0075007300670063004f004b00390031002b00250021001b000f00090003,
  0x100f900f300ef00e300dd00d500c900c500bf00b100ad00a70095008f0083006b0063005900530051004500350033002f00290027000b00090003,
  0x100fb00f700f500df00dd00d900d700cd00cb00c561c100bb00b500af00a1009b0085007f007d0079006b0067005f004d00430041003d002900190017000b0005,
  0x100f900f700e100d900cf00cd00bd00b100ab009f009d00970093008d00810073004f004b0043003d003100270019001300070001,
  0x100f500ef00dd00d500cb00c900c300b300ad009f009b008f00830081007b006f0069006500590053004b003f003b0035002900270015000f000b0005,
  0x100ef00e365d900d100c500c100b900b300af00a7009d009b0095007f00770073006d006b005f00550053004d0037003500190017,
  0x100f700ed00df00db00d900d500c100bd00bb009f00970081007500670061005d005b00510049003f003d00310021001f001b0013000d00070003,
  0x100f300ed00e900e300d700d500c300bf00ab00a700a1009b008f0087008300756771006f00690065005d0047003f00230021001100050003,
  0x100fb00f100eb00e300dd00cd00c500bb00b9009d0097008b008900830073006d006b0065005f0055004f002f0025001d00130001,
  0x100fd00f900f300eb00e700cd00bd00a900a500a300990097008d007b006f006d00690055004f004b003f003d0033003100270013,
  0x100ff00ef00e900e300e100db00cf00cb6bb900b700b300ad009f0093008700810077006900590057004100390035002f00230017000f0009,
  0x100df00d300c700c500b500b300a900a1009d0089007100650061004d00490043003b001f001d0007,
  0x100eb00e700d300cd00c300c100b700b100a500a3009d009700930085007f0079006f6d69005b0057003f003900370033002d0025001f0019000d000700030001,
  0x100f900f500ed00e700dd00db00d100cf00c300b300ab00a5178700830081007d0075006f00570051004d004b00450041002900270011000b00090005,
  0x100fd00fb00ef00e500df00d700d100cb00c700bf00b900a900a3009500910085007d007900710067005b00590055003b003700290023000d0001,
  0x100ff00f700ed71e100db00d500c700c300b100a9009f00990091007f0073006d00670061005d004b004500430039002d00270021001900090003,
  0x100f900f300ed00e900d100cf00cb00c900b700b300ad00a7009f0099008d007b00770075006f006b0063005d005900350029001d001700150009,
  0x100fd00f100eb00d300cb00c100b900ad00a300a10083007f00790073006b0067005f005b004700410035002f002b00250007,
  0x100ff00f100e100d300c900bb00af00a5009d00970091008b0081006d006900630057005500450037001b00190013000f0001,
  0x100ef00e700dd00d500c300bf00bd00b700a1009b0099008f008d0081007d007b00770071006f006500510041003b0033002d001d00170009,
  0x100f700e900e300d100cd00bb00b900af00ad008f008b006d006b006100590053004f004d003b0037003500310023001100070005,
  0x100f700f300f100df00d500c900ab00a900a3008d007f00750061005d004f00490045003f001b000700030001,
  0x100ff00e300e100dd00d700d500cf00c900c500b700a70099008f007d0071006f0065005f00570053004b00470041003500330021000b0005,
  0x100fb00ef00eb00e500dd00cd00bf00bb00b300af00a700a1009b00950091008b0083007d0079006b005b004d0041003d0b31002f002900250023001d0001,
  0x100fd00f300eb00e500e100d500cd00b700a900a500870079006d00670063005b0051004b0031002b0027001f001500130003,
  0x100ff00f500e300e100d700d100cb00c300b900b700ad00a700a5009f009b00890081007b0071005f0059005300450039002d00230021001b00110003,
  0x100f700f100df00dd00d100c700bf00b500a70097008900850071006b0065005b0053004f004300350029001f00170011000d0001,
  0x100f300cf00c900c100bb00b500af00ab009d009700910085007b007900750073006f0043003f00370033002d0021001f001b0019000d05090003,
  0x100ff00ef00e700e100db00d700c900c500c300bf00bd00b900a100870081007700650063005700410033002f00290023001d0011000f00090005,
  0x100fd00f100eb00e900dd00d300cd00bf00ad0091008b007d007900670065005f00590041003d003b0037000d000b7f01,
  0x100f900f700eb00df00db00bd00b700b100a900a300910087006d00670061005d00450043003f0031002b00250021001b0200,
  0x100f900f300ef00e700cb00bf00bd00b700ab07a70093007b0077006b00650059003f003b00350033002100150011000b0009,
  0x100f100e300dd00d300cb00c500b5009d00970091008900850083007d00730061005b005500530043002f00290023001f001900070005,
  0x100f900f100ed00eb00e700e100cf00c700bd00b500af00a900a50093008d008b00690057004f00390037003300270025001f000f83090007,
  0x100fb00f900db00d700c900bf00bd00ad00ab00a500a1008f0083006f0065005900530051004b0045003f003b002900230017000b0009,
  0x100f700f500ef00e300d900c700bb00af00ad00a3008f007f007d0077006100550053004900410031002b001300110005,
  0x100f900e500df00d500d300cf00c900c700b100a9009d008d008b0081007f007b0079005d00450043003d00390033002700250013000900030001,
  0x100fb00ed00e100dd00cb00c300bf00b100a50099008900870083007d0071006f005d0051004d004b00390035002f002900230017000f0005,
  0x100f700ef00e500cd00b900a1009b00970079006d006b005b005900550047003d0031001d00190013000b00070001,
  0x100e700e500e100df00d300b500ab00970073006d00690063005589510045003d0037002b001f0019000d0003,
  0x100ef00ed00db00d500c500c300b1008f008900870081007d006b005d00570045004100390023001d000f0003,
  0x100f700f100e900e500e300df00dd00d900cb00bf00bb00b500b300ad00858b790077006d0065005900490043003b00310025001f0013000d000b0007,
  0x100fd00f300f100e703e300e100cd00990093008d007f007900730067006100570055004b0033002d0021001b0015000f000d00070001,
  0x100fb00f900ed00e100d700cf00c900b300b1009b0095008d00830081006b00650059005100410033002f00290027001b000f0005,
  0x100fb00e900d700d100cd00c100b500b300af00a1009b00950091008b008500790067005f0053004f003d00370035002b001d00190017000b0005,
  0x100ff00fd00db00d900cf00bb00b700af00a900a50091008700850081007b0075006d006700630049003f002d0025001900090007,
  0x100fb00ef00ed00e300d500c900b700a1009f0093008300770071005300470045003f00350029001d001b0003,
  0x100f700f500e300df00d300cb00c100b900a700a300a10097008f0089007900710049004700350025002300170011000d000b0007,
  0x100ff00eb00e500db00c900c700c300bb00b100ab00a5009d0097009300810073006d0061004b004500430027001f001b0019001500130009,
  0x100ff00fb00f500f300ef00e900db00b900ab009f00990095008f0087008300810063005d004b0047004500410023001d0015,
  0x100fd00f700eb00e900df00d100c500b300a9009d0091008f0071006d006b0061005f0055005300490041003b00370035001900130011000d,
  0x100fd00f300ed00e700d900c900b700b100a9009700850079006f00670063005b0051004f003d0039002b0027001b000d0007,
  0x100ff00f300e700d595b900b100ad009b008f008d0089008300750071006b005f005d004d004b003f00390033002f002300170015000f000b,
  0x100ef00e500d300d100c500b500af00a900a10089007d0077006d0061005f004d00470023001f0013000b000700050001,
  0x100ff00f900f100df00d500d300c700c100bd00b500ab00a900a30097008d007b0073006f006d005d005b0055002d002b00270015000f000d0003,
  0x100ff00f500f300ed00e900e300db00d100bd00b300b1009f00990089007b0075005d0057004d004b00450021001b001797110003,
  0x100fd00fb00ef00e500d300bb00a900a300a1009d00950085007f00770067005b004d003b002f0029001f001700130011000d0001,
  0x100fd00f300f100eb00d500c900b100a30097008700790067004b0049003d002b0025001f0019000f0001,
  0x100f900ed00dd00d700d100c900c300bf00bd00a700890087007d00770075006f0051004d004b004700390033002f0029001d000f000b00090005,
  0x100fd00f100eb00dd00d700d300c700c100b900ad00a900a300950079006d00670065005b0055004f00470041003d0031001900170013000b0005,
  0x100fd00d900bb00b700af00a5009f008b008500750073006900570049004500390031002d002b00270021001b0013000d0007,
  0x100fb00e700e300d500cf00c500bd00b300a100990095007b007700650063005d005700471d45003b00350033002700110009,
  0x100f500e900df00d900cd00bf00bb00ad009d008500790073006b0065005f00539d490037002f00230011,
  0x100ff00f100e100cd00c900c700b5009d00930091008b00870079006f005b00570055004b0039002d001b0013000f0009,
  0x100ff00fb00e900dd00db00d700d500ad00a5009f009b0095008d00830065005f00530051004b0041003b00270021001d00170009,
  0x100f500ef00eb00e900d900c500c100b3007f007d00770071006d0067005f004f00430041002f001d0017000d0005,
  0x100f900f700f100db00c900c700c100ab00a3009f0093008d008500750067005d004f004900430039002b002700210015000900030001,
  0x100ff00fb00f300e300c500b900ad00a500a10093008f008d007d0071005f00570053004d004b003f0039002f00210011000b,
  0x100f500eb00e300d100cd00c500b900b5009b00970095008b0089007d00730061005b004d00470041003b00310029001d00070001,
  0x100e500df00cda3c900c100bd00ab0091008500810079006f005b00510045003f003700310027001f001900130003,
  0x100ff00ef00ed00e100d700d100c500bd00b1009f009900870071006b00690063005d00590057004d004b0045003f003b0039002d0017001100090003,
  0x100f700e500e300df00d300c500c100bb00b500b300a30097008900830071006b0065004f004900470043002f00290017000d000b0001,
  0x100e700e100c900c100a300930091008d0087007b007500690067004b003d0037002b0007,
  0x100ff00ef00e100db00bf00bd009f00950093008900870075005f0059005700410039002d002700230011000f0005,
  0x100fd00f5a7f100eb00cb00c700b300af00a900a1009b00970091008f0083007d0077007300670065005f005b0059005500350031002b002900190005,
  0x100f700db00cf00cd00c300c100b700b100a500990093007f007b00730061005d004f003f00390031002b00270025000f000d,
  0x100fb00f900f300e900e300bf00bd009f0095009300890081007b007700750045003b00330029001700150003,
  0x100fd00f700f500f100e900e300d700d300cd00cb00bf00bb00b500af00a3009d009b0d91008f00850083007d0079006500610053004d003d002f001f00170011000d,
  0x100ff00f900ed00e500cf00c700c300bb00ab00a50091008d008700790075006300570051004f003900330027001f0019000f,
  0x100fb00f500ef00e100db00d100cb00c900c300ad00950087008300690063005f005d005900510033002100150005,
  0x100fd00f500ef00e300d900d700cd00cb00c700b300a3009b0095008f007f00770071006700550043003b002f00250019001700110007,
  0x100f300e700e500df00c900c100bd00ab009f0093008d00850081007f0061005b0057003d002b0021000d0003,
  0x100fbade900e700e100dd00b900b700b100ab00a7009b008d0089007b006b1f5f005d0041003f0039002d001b0015,
  0x100fb00f500eb00e500d900d100bb00b900b500a700a1009d00970091008b00890077006b005f004d003d003b0025001f0007,
  0x100f100df00db00c300b700b5009f008b00850073006f006900630055003f003d0033002d0021000f0003,
  0x100f900f300ef00e900e100d500cf00c500b900b300ad00a700810071005f005d0059004b00410035002d0021001d001b00050003,
  0x100fb00e500dd00d900d300bf00ad00a100970095008b0085008300790077006d006100590053003d0035002b00250007,
  0x100ff00f700f300d900d500cf00cd00c900b700b100af00ab00a300930091007300690067005d0057004b003f0039002b002500070001,
  0x100f900f500ed00a500a1009f009b0093007d00690065005f00590057004b002d00270023001b00150011000f0005,
  0x100fd00f100ef00eb00e900d300c700b300af00a900a1009b008b00770071005f0055004f003b00370035002b001d001900170001,
  0x100f700ed00e500db00d500a30093008b0081007300690067004900370031001b00190007,
  0x100fb00ed00e900d500cb00bf00bd00b700ad009f008f008d00770075006300590053004d0045003f003b00390033b329001d001b00090003,
  0x100fb00f700f100eb00df00d300bb00b900ad00a7009d009b0091007d007900730071006b0067006100550047004300410035002f002b002900050001,
  0x1b5f900ed00cf00cd00c900c300b500af008d00870079006d00630061005b004b0043003d003900330031001900150013,
  0x100ff00f500e700e100db00d700cb00c900bd00ad00ab00a50095008f008d00770065004b00470041003f00230021001d0015000f000b00030200,
  0x100df00c700bb00b300af00a7009d009b0089007f007d005f005900530043003b0031002f001d0019000d0005,
  0x100fd00f900f100df00d500cf00c700bd00b500b1009300850081007b006f0061004f004900450043003f003300310025001f001500090007,
  0x100ff00ed00e900e700dd00d700d500cb00b900b100a7008f006f00690065005d005700530051004d0041003f00350033002d00290021001b000b,
  0x100f700f100ef00e300cd00af00a900950091008b0083007700650061004f00470041003b00250023001300110005,
  0x100ff00fd00f900eb00e100db00d500d300cd00b700a900a500a30087007b006f006d0063005d0051004f004b000d0009,
  0x100f500ef00e900d700d100cf00c500c300b700b300a700a500990087007d00750063004d0041003f0039002f00210017000f0009,
  0x100f700dd00cb00c700c500bb00b300a900a1008f0085007f00770071006b005b005900470035002f002b001f001d0017,
  0x100fd00f300ed00eb00d300cf00a5009300910085007b0067006100510043003d00370021001f001b00190003,
  0x100ff00fb00f500ef00db00d100cf00c300b900b3009b00950081006300570051004d00450039002d00270023001b0011000b0009,
  0x100f500f100d700d100cd00cb00c700c100b500b300a3008500790077006d005f005b004f00490041003500230019000b,
  0x100ff00fd00f700e100db00d900d500bb00af00a900a300930091005d005700210013000d00090007,
  0x100f300e900e300dd00c500b100ad00ab00a7009f0099008f00890081007b006f005d00530047003b00390027001d0017000b,
  0x100f700f500df00d900d300cb00c500b500ad00a7009b0091008500790071005f005b0041003700290023000d000b0001,
  0x100ff00f700eb00e700db00d300cf00c700bd00b100af00ab0091008dbf81007f0079007500730069006300510025001f00150001,
  0x100f900ef00e100d500c900b900b700b300ad00ab009f0099008d008300710069006500590053004b0045003f002d0023001d0015,
  0x100fd00e900df00c500c100b900af009d009b0095008b00850073006d0053004f00430041003b00370031002500230017000d0007,
  0x100f900f300f100ed00db00d900c900c100bd00bb009d00990085c181007b006700610051004f0045003d0033002700130003,
  0x100f300e700d700d500cb00c500c300bf00b900ad00ab00a10099008d00870083007d00750071006b005700470041002f002100150003,
  0x100f700ef00e500dd00d700c700b500b300a700970095007300550043003d003b001f00190011000b0001,
  0x100e700e100c300b500a5009f0097007b006d006900670063004f004b0045003f001300090001,
  0x100f900e900e300cf00bd00b900b700b100ad009f009b008f008900810075005f005d0057004b00390035002d00270021001700090005,
  0x100fd00fb00ef00e500d300d100cb00c100a900a700a1009d008f0065003d003b00350031002f001f,
  0x100f700eb00d900d300cd00c300b700b100a5c59900930087007f006f005d005b005100490043003900370033002b00250015000f000d,
  0x100fb00f900f500e300dd00cf00c900c300bf00b900b100a7008700830081006f006b00510041003b002f00290015000b00090005,
  0x100fb00f100e500d700cd00cb00c700bf00af00ad009b009500910085007d0053004900470041003d003b00310029001f0017000d,
  0x100ff00f700f300eb00cf00c700c300b7c7b1009d0091008b007f0075006100570055004f004b0025001b0013000f,
  0x100f900dd00cf00cb00c500bd00b700b100a700a1009f00950093008d0077006f00630059005100450035002f0027001d0017,
  0x100fd00f100e900e300d900d700c100bf00bb00af00a3009d0097007f00670065005f004d00490035002f002b002300110001,
  0x100f100ed00eb00e700c300a900a5009f00970061005b0055003d0031002d002700150001,
  0x100fb00f900f500bf00bd00b300a10095008f00870081006f005f005300510047003b0033002d002700230017000b,
  0x100f500eb00e500df00c700c100b300af00a300950091008f0089007d00770073006d006100530043003b0037002f00230005,
  0x100fd00f300f100e500df00db00d900c900bd00b700b500ab009d0099007900750061005b0057004f003f003900330021000d0001,
  0x100fb00ed00e300c500c300b700ad00ab00a5008d0087007d0075005300410035002f0029001b0011000f000b0005,
  0x100f700d700d100c500bb00b300af00a9009b00950091008b00890083007d0079006b004d004700430031002f0029002300130007,
  0x100ff00fd00f100e700e500e100db00d500c700b700af00a900a5009f00970087007b007900730055005100490031002b0021001f00090001,
  0x100ff00f300ef00ed00e100d500d100cb00c500c300b900ad009b009300750069006300590057004d003b002700230021001d000f,
  0x100fb00f700e900e300df00dd00d900d300cb00c500c100a900a700a3009d0097008b00850077006d0061005b00530043003b0035002b00290011,
  0x100ff00f700f100e700df00d500cf00cd00c900c100bb00b500ab0099009300910073005d0051004b0049003d0025000d0003,
  0x100fb00ed00e300d700d100c900bf00b900b100ab00950093006f006b006500590057004d0045002d002900230015000f,
  0x100fd00e500d700c700c100b500a90097008f007d006d005f0055003b0037002b0029001d000b0005,
  0x100fd00eb00df00d900c100bb00b100a30093008b00870085007f0043003900370031001b00130007,
  0x100ef00e900c900c500bf00ab0095008d008300810071006b005d00590057004d0047003b0039003500170015,
  0x100fd00fb00f500f100dd00d700d300c500c100bb00b900af00a7009d008900730071005b004d00190011000d000b000700050001,
  0x100f900f700f100ed00eb00e700e100d900bd00af00ab00a9009d0093008b007f00630061005b0057004f0045003900370027001b00150009,
  0x100ff00f900f500f3d3e900e700db00d500d100cb00c300a500a100810065005f005d00530045003f0005,
  0x100fd00f500e900e500e300d100c500b900a7009d009b008f008b0071006b006700610059004f004d0049002b002300130005,
  0x100fd00d500cf00bb00b700ab00a3009f0099008b007f0075006d005d0057004f00430033002b002700130009,
  0x100fb00ed00e900e100cf00cb00bf00b1008d0087007d007b006900530051004b00470041003f001b00150005,
  0x100f500f100e500dd00d300bf00b900b300a9007f007900730065005b004d00410031001f001d0019001100070005,
  0x100ff00fd00f900d300c700c300bd00b700a9008b0081007b006d00690063005b0049003f002d001f001500130001,
  0x100f900ed00e300e100cb00c500a5009b009300870081007d00770045003f002d0027001d001100090003,
  0x100f700e500e300dd00c700c100bf00b5009d0095008b0077006b00670065005b00490043003d003500170013000d000b,
  0x100ff00fd00ed00e700df00d500bb00af00ab00a30099008d008700790073006f00690067004b003f002d000f000d0001,
  0x100ef00ed00e300e100db00d700b300b100a5009f009b00870083006f0063005f00590057004700390033002f0029001b0009,
  0x100f500ef00d300d100cb00c100a900950091006d0055004700350029001d0013000d0005,
  0x100f900f700eb00d500cd00c700c100bd00b700af00a5009300850075006700550039002d002b0027002100190013000f0007,
  0x100f900ef00e700dd00d100cb00b700ad00a700a100990093008d00890083006300510047003b0039002f001d001b00150003,
  0x100fd00f100e300dd00cb00c100bf00b500af00a300a1007f007d007900650061005f005500530041002b002900250017000d0007,
  0x100f900f700ed00db00cf00c900b1009d00970091006d00690061005b004f004b0043003d002d0027001f0009,
  0x100ff00f300e100d500d100b900b700ab0099008f00830077006f005d00450041003b00330023001d0003,
  0x100ef00eb00e300d100cd00bb00b3009d009b0095008f008b0071006b00670061005f0059004f00410035001d00190017000d,
  0x100f900f300e700e500db00d900cf00b700b500b100a9009f0093008d008b007f00790075006f005d005b002700250021001500090007,
  0x100f300e300e100dd00d500cf00b900ad00a10093008d00890087007b0071006b005f005d004d00390033000b,
  0x100f100ef00d900d700d300bb00b500b3009b0091007f007d006d00650047003b00370031002f00290019001300110005,
  0x100ff00e700e100db00cd00c300bd0097008d008b0081007b00790073005b0049004500370033002b00190015000900030001,
  0x100ff00e300d500cf00bd00b300a7009f0093008f0089007d007b0077005d0053004d004bdf41003f002f0021001100050003,
  0x100ef00e900e300d300d100cb00c700bf00b500ad00a7009d009500850083007f007100670065004f00490047002500170013001100070001,
  0x100f700f100eb00d300cf00c900bb00b700a5009d0099009100870073006f00610057005500370033002d001f0001,
  0x100fb00ef25dd00db00d700c300a700a1009f009b009500770075006f006b005f005100470041001d001b0009,
  0x100f100eb00dd00cd00cb00b900b300a900a1009700910085006500590055004f0041003500230013,
  0x100ff00fd00f900e100d500cf00c100bd00bb00a5007f0075007300670063005700390031002d001b0019000d0007,
  0x100f900ef00ed00e700e300dd00db00d500cf00b700a100950093008f008d0081006b00570053003f003900290027001d00110003,
  0x100eb00e300df00d900cb00bf00b500af009d0097008f0089007d0079006b005f0053e3490041003d0037002f001f0019001700110005,
  0x100ed00e500d900c900c300bb00b5009f009d0093008d007f007500730069005b0055004b003900370025000900070001,
  0x100ff00e900dd00d700d500d100c300b900b3009f0099008700710065006300590053003b003500290017000900050003,
  0x100e900e5e5d900d100a700a3009b0091008b008900610059004d00430041002b0023001d0019000d,
  0x100fd00f700f100e700e500d900d300c100bb009f00970093008100670063005b005700510049003f003d00310025001f00150009,
  0x100f500ed00e700e300dd00d700c900b700a700a500990093008f007d007b00650051004d0047002f00210015000b,
  0x100f700f100ef00d100cd00c500b500b300a9009d009b0089007d0079006d00650061005f0055004d003b00370019000b0007,
  0x100ff00e700cd00c100bd00ab00a3009f009900850081006f0069004f004b003d00330021001f00150013,
  0x100ff00e300d700d500c300bd00b10099009500870081007d00770071006b0069005d005900570041002f002d00170003,
  0x100fd00fb00f100e900e300c700bf00b300a700a3009d008b00890083007f00790065006100590047003b0035001f00170011000d,
  0x100fd00eb00c900b100a5009700930087007b007500690055004b0043002b00210015,
  0x100f900f500e700e300e100dd00c500b100ab00a500950093008d00890083008100690063005f0059004b003b0033002f00270015e911000f0005,
  0x100fb00f500ef00df00c700c100b900b500970091008b007700670065005f005900490037003500310023001f0013000d000b,
  0x100ed00e100d900c700c300bd00af00a5009d00870085007b0061005d005500430031002d000f0003,
  0x100fb00db00d100cb00bd00b300b100ad00a700a10083007b006b0057004d0045003f0027002100150011000b0009,
  0x100fb00f500e900d700cd00bf00ad00a10091008f007300670055004d0037002f002b0029002500230011,
  0x100ff00f700f100eb00d300b500a900a5009f0091008b008100790073006f006d00570051004f00450043003900330025001b,
  0x100f500e900e700c900c300bd00b3009f008d007d007b00770071005f005d00590051003f00290023001d0015000f000b00090005,
  0x100f700eb00cd00cb00c700b900af00ad0091008f00850073006b006700550043003b003100250023001d00170011,
  0x100f900df00d500d300cf00c700bd00b700b500a9009f009d009900930085007b0075006f006100510049003f003900310027000d,
  0x100fb00f500ed00e900e700cf00cb00c500bf00ab00a1009b00890087007d006f0069005f0057005300390035002300170015000f,
  0x100f500f100e300d700d100cd00a700a1009d00970083007d0077006d0061005b0059004f004d0041003d003b00290019000b,
  0x100f300f100d500c700c300b700b500ab00a3009900870085007300690067005b0055004b003d00370033002bef21001f001300090001,
  0x100f900f300e300d700d500b900b7009f0095008f007b0071005300450035002d0027001d001700050003,
  0x100fd00f700ef00e500d100cb00c100bf00bb00b500ad009700890083007f00770071006d00610059004f004300350031002900250001,
  0x100ff00fd00f3f1e100d900d300cd00c900c100bb00af00ab009d008700790075005b00570043003d002d002b00190003,
  0x100ff00fb00e100d100c900c5009f0083007d0077007500690063005f00570051004d003b00390029002700230011,
  0x100f500eb00e900d300cd00c700b500af00a9008f0071006d0055005300490047003b0031002b002300190017000b0001,
  0x100cf00a500a30093008b00850075006d00670057004b0045003f0037002500210007,
  0x100f300ef00e900e300d500cb00c500bd00b700ad00ab03a90095008f008d008300810075006f006300570053003f003900290021001d001b001500110009,
  0x100fb00f100e900df00dd00d700cd00c500910089007f006b006700610055005300490047003d002f001f0017000d0005,
  0x100ed00eb00e500e100db00bd00af00a900a500930079007500690051004f004b003d003700330031001b0019000f00070001,
  0x100ef00e700d700b900a10095008f0083007b00690063005f0051004b003b0033002d00170015000f000b0003,
  0x100f500eb00e500df00cb00c700c500bb00b900b300ad00890085007d0071006d005f004d00430035002f00190011,
  0x100fd00ed00df00d500c100b700b100ab009d00850081006f00630061005b003f00390031000900070001,
  0x100f500f300e900e700dd00d700cf00c900c300bf00b900ad007b006f0069005d0051004d00290021001b000b,
  0x100fb00f700f500f100e500e300d900d700c500bb0095008b0079006b0065005b005900550041003d0037002f001f00110007,
  0x100f100e100df00d500c900c100ab00a30081007b007300670063004f004900210019000f0009,
  0x100e900e100db00c500c300b300ad009f009b009500930071006b0063004d0045002f0027001b,
  0x100f700f100e900e300d900d300cb00c500bf00bb00ad00a900a3008f007900770071006b0067004f004700430035002f002b001f001d00170001,
  0x100fd00ed00e700d500b700af00a50093008d007b00750055003d00370021001b00150007,
  0x100ff00f900ef00ed00db00bf00bd00b900b300b100a700930081007700690065005f00570041003b003300270023001d001b000f0009,
  0x100fb00d700d100c100af008f008b007700730067005f005b005900410019000b0005,
  0x100ed00df00db00c300bd00af00a900a30099008b0085007f007500630055004b0045002b002500210013000d00090003,
  0x100fb00f900db00d100cf00c900b700b100990095008d0083006b0063005100470035002900210017000b0003,
  0x100eb00df00dd00cb00ad009b00970089007f007900670061005b005300370035fb19000d000b00070005,
  0x100ff00f100eb00e700d300cf00bd00bb00b100a5009f009d009100870081007900730069006300550051004f00430031002d000f0009,
  0x100ff00f900ef00e700dd00d700d100cb00c900b700b300ab00a1009f008d0081007b00770071006f00650063005900470035002d00270021000b0005,
  0x100fd00e900cd00b900a900a3009d00770071006d0061005f004f0041003b003700310025001d0011,
  0x100ed00e700df00d900bd00bb00ab009d00990097007b006d005b00510043003f002500210013000d0007,
  0x100f300e900e300c500c300b700b10093008f007d0075004d0047003f002f002d001b0017000f,
  0x100fb00eb00cd00c500b500a7009b0097009500790073006d006500610059004f00430041003700290001,
  0x100f300eb00e500c900b700a9009f009900970085007b006f006d0067005500510031002b0019000f000d,
  0x100f500f300e900d700bd00b3009f009b00950093008f007b007500690063005f0057004d004b0041002f0027001d000900050003,
  0x100f100ef00d900c700a900a7009d008f008b0085007f00710065005b004d0049002f002b001d000d0007]

def decode (page : Nat) : Nat → Nat → List (Nat × Nat)
  | 0,_ => []
  | fuel+1,w =>
    if w = 1 then [] else
      let n := 256*page + w%256
      let q := (w/256)%256
      (if q = 0 then n else q,n) :: decode page fuel (w/65536)

def pageRows (page : Nat) := decode page 256 pageWords[page]!

def reference (page : Nat) :=
  (List.range' (256*page) 256).filterMap (fun n => (Fast.powerBasePacked n).map (·,n))

private theorem pages_ok_join {test : Nat → Bool} {bits pos : Nat}
    (left : Fast.allBlock test bits pos = true)
    (right : Fast.allBlock test bits (pos + 2^bits) = true) :
    Fast.allBlock test (bits+1) pos = true :=
  Bool.and_eq_true_iff.mpr ⟨left,right⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part0 : Fast.allBlock (fun page => pageRows page == reference page) 1 0 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part1 : Fast.allBlock (fun page => pageRows page == reference page) 1 2 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part2 : Fast.allBlock (fun page => pageRows page == reference page) 1 4 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part3 : Fast.allBlock (fun page => pageRows page == reference page) 1 6 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part4 : Fast.allBlock (fun page => pageRows page == reference page) 1 8 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part5 : Fast.allBlock (fun page => pageRows page == reference page) 1 10 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part6 : Fast.allBlock (fun page => pageRows page == reference page) 1 12 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part7 : Fast.allBlock (fun page => pageRows page == reference page) 1 14 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part8 : Fast.allBlock (fun page => pageRows page == reference page) 1 16 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part9 : Fast.allBlock (fun page => pageRows page == reference page) 1 18 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part10 : Fast.allBlock (fun page => pageRows page == reference page) 1 20 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part11 : Fast.allBlock (fun page => pageRows page == reference page) 1 22 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part12 : Fast.allBlock (fun page => pageRows page == reference page) 1 24 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part13 : Fast.allBlock (fun page => pageRows page == reference page) 1 26 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part14 : Fast.allBlock (fun page => pageRows page == reference page) 1 28 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part15 : Fast.allBlock (fun page => pageRows page == reference page) 1 30 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part16 : Fast.allBlock (fun page => pageRows page == reference page) 1 32 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part17 : Fast.allBlock (fun page => pageRows page == reference page) 1 34 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part18 : Fast.allBlock (fun page => pageRows page == reference page) 1 36 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part19 : Fast.allBlock (fun page => pageRows page == reference page) 1 38 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part20 : Fast.allBlock (fun page => pageRows page == reference page) 1 40 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part21 : Fast.allBlock (fun page => pageRows page == reference page) 1 42 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part22 : Fast.allBlock (fun page => pageRows page == reference page) 1 44 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part23 : Fast.allBlock (fun page => pageRows page == reference page) 1 46 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part24 : Fast.allBlock (fun page => pageRows page == reference page) 1 48 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part25 : Fast.allBlock (fun page => pageRows page == reference page) 1 50 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part26 : Fast.allBlock (fun page => pageRows page == reference page) 1 52 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part27 : Fast.allBlock (fun page => pageRows page == reference page) 1 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part28 : Fast.allBlock (fun page => pageRows page == reference page) 1 56 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part29 : Fast.allBlock (fun page => pageRows page == reference page) 1 58 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part30 : Fast.allBlock (fun page => pageRows page == reference page) 1 60 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part31 : Fast.allBlock (fun page => pageRows page == reference page) 1 62 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part32 : Fast.allBlock (fun page => pageRows page == reference page) 1 64 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part33 : Fast.allBlock (fun page => pageRows page == reference page) 1 66 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part34 : Fast.allBlock (fun page => pageRows page == reference page) 1 68 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part35 : Fast.allBlock (fun page => pageRows page == reference page) 1 70 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part36 : Fast.allBlock (fun page => pageRows page == reference page) 1 72 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part37 : Fast.allBlock (fun page => pageRows page == reference page) 1 74 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part38 : Fast.allBlock (fun page => pageRows page == reference page) 1 76 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part39 : Fast.allBlock (fun page => pageRows page == reference page) 1 78 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part40 : Fast.allBlock (fun page => pageRows page == reference page) 1 80 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part41 : Fast.allBlock (fun page => pageRows page == reference page) 1 82 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part42 : Fast.allBlock (fun page => pageRows page == reference page) 1 84 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part43 : Fast.allBlock (fun page => pageRows page == reference page) 1 86 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part44 : Fast.allBlock (fun page => pageRows page == reference page) 1 88 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part45 : Fast.allBlock (fun page => pageRows page == reference page) 1 90 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part46 : Fast.allBlock (fun page => pageRows page == reference page) 1 92 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part47 : Fast.allBlock (fun page => pageRows page == reference page) 1 94 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part48 : Fast.allBlock (fun page => pageRows page == reference page) 1 96 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part49 : Fast.allBlock (fun page => pageRows page == reference page) 1 98 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part50 : Fast.allBlock (fun page => pageRows page == reference page) 1 100 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part51 : Fast.allBlock (fun page => pageRows page == reference page) 1 102 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part52 : Fast.allBlock (fun page => pageRows page == reference page) 1 104 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part53 : Fast.allBlock (fun page => pageRows page == reference page) 1 106 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part54 : Fast.allBlock (fun page => pageRows page == reference page) 1 108 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part55 : Fast.allBlock (fun page => pageRows page == reference page) 1 110 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part56 : Fast.allBlock (fun page => pageRows page == reference page) 1 112 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part57 : Fast.allBlock (fun page => pageRows page == reference page) 1 114 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part58 : Fast.allBlock (fun page => pageRows page == reference page) 1 116 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part59 : Fast.allBlock (fun page => pageRows page == reference page) 1 118 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part60 : Fast.allBlock (fun page => pageRows page == reference page) 1 120 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part61 : Fast.allBlock (fun page => pageRows page == reference page) 1 122 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part62 : Fast.allBlock (fun page => pageRows page == reference page) 1 124 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part63 : Fast.allBlock (fun page => pageRows page == reference page) 1 126 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part64 : Fast.allBlock (fun page => pageRows page == reference page) 1 128 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part65 : Fast.allBlock (fun page => pageRows page == reference page) 1 130 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part66 : Fast.allBlock (fun page => pageRows page == reference page) 1 132 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part67 : Fast.allBlock (fun page => pageRows page == reference page) 1 134 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part68 : Fast.allBlock (fun page => pageRows page == reference page) 1 136 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part69 : Fast.allBlock (fun page => pageRows page == reference page) 1 138 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part70 : Fast.allBlock (fun page => pageRows page == reference page) 1 140 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part71 : Fast.allBlock (fun page => pageRows page == reference page) 1 142 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part72 : Fast.allBlock (fun page => pageRows page == reference page) 1 144 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part73 : Fast.allBlock (fun page => pageRows page == reference page) 1 146 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part74 : Fast.allBlock (fun page => pageRows page == reference page) 1 148 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part75 : Fast.allBlock (fun page => pageRows page == reference page) 1 150 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part76 : Fast.allBlock (fun page => pageRows page == reference page) 1 152 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part77 : Fast.allBlock (fun page => pageRows page == reference page) 1 154 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part78 : Fast.allBlock (fun page => pageRows page == reference page) 1 156 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part79 : Fast.allBlock (fun page => pageRows page == reference page) 1 158 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part80 : Fast.allBlock (fun page => pageRows page == reference page) 1 160 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part81 : Fast.allBlock (fun page => pageRows page == reference page) 1 162 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part82 : Fast.allBlock (fun page => pageRows page == reference page) 1 164 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part83 : Fast.allBlock (fun page => pageRows page == reference page) 1 166 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part84 : Fast.allBlock (fun page => pageRows page == reference page) 1 168 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part85 : Fast.allBlock (fun page => pageRows page == reference page) 1 170 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part86 : Fast.allBlock (fun page => pageRows page == reference page) 1 172 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part87 : Fast.allBlock (fun page => pageRows page == reference page) 1 174 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part88 : Fast.allBlock (fun page => pageRows page == reference page) 1 176 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part89 : Fast.allBlock (fun page => pageRows page == reference page) 1 178 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part90 : Fast.allBlock (fun page => pageRows page == reference page) 1 180 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part91 : Fast.allBlock (fun page => pageRows page == reference page) 1 182 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part92 : Fast.allBlock (fun page => pageRows page == reference page) 1 184 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part93 : Fast.allBlock (fun page => pageRows page == reference page) 1 186 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part94 : Fast.allBlock (fun page => pageRows page == reference page) 1 188 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part95 : Fast.allBlock (fun page => pageRows page == reference page) 1 190 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part96 : Fast.allBlock (fun page => pageRows page == reference page) 1 192 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part97 : Fast.allBlock (fun page => pageRows page == reference page) 1 194 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part98 : Fast.allBlock (fun page => pageRows page == reference page) 1 196 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part99 : Fast.allBlock (fun page => pageRows page == reference page) 1 198 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part100 : Fast.allBlock (fun page => pageRows page == reference page) 1 200 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part101 : Fast.allBlock (fun page => pageRows page == reference page) 1 202 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part102 : Fast.allBlock (fun page => pageRows page == reference page) 1 204 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part103 : Fast.allBlock (fun page => pageRows page == reference page) 1 206 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part104 : Fast.allBlock (fun page => pageRows page == reference page) 1 208 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part105 : Fast.allBlock (fun page => pageRows page == reference page) 1 210 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part106 : Fast.allBlock (fun page => pageRows page == reference page) 1 212 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part107 : Fast.allBlock (fun page => pageRows page == reference page) 1 214 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part108 : Fast.allBlock (fun page => pageRows page == reference page) 1 216 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part109 : Fast.allBlock (fun page => pageRows page == reference page) 1 218 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part110 : Fast.allBlock (fun page => pageRows page == reference page) 1 220 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part111 : Fast.allBlock (fun page => pageRows page == reference page) 1 222 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part112 : Fast.allBlock (fun page => pageRows page == reference page) 1 224 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part113 : Fast.allBlock (fun page => pageRows page == reference page) 1 226 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part114 : Fast.allBlock (fun page => pageRows page == reference page) 1 228 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part115 : Fast.allBlock (fun page => pageRows page == reference page) 1 230 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part116 : Fast.allBlock (fun page => pageRows page == reference page) 1 232 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part117 : Fast.allBlock (fun page => pageRows page == reference page) 1 234 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part118 : Fast.allBlock (fun page => pageRows page == reference page) 1 236 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part119 : Fast.allBlock (fun page => pageRows page == reference page) 1 238 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part120 : Fast.allBlock (fun page => pageRows page == reference page) 1 240 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part121 : Fast.allBlock (fun page => pageRows page == reference page) 1 242 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part122 : Fast.allBlock (fun page => pageRows page == reference page) 1 244 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part123 : Fast.allBlock (fun page => pageRows page == reference page) 1 246 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part124 : Fast.allBlock (fun page => pageRows page == reference page) 1 248 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part125 : Fast.allBlock (fun page => pageRows page == reference page) 1 250 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part126 : Fast.allBlock (fun page => pageRows page == reference page) 1 252 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def pages_ok_part127 : Fast.allBlock (fun page => pageRows page == reference page) 1 254 = true := by decide +kernel

private def pages_ok_level2_0 : Fast.allBlock (fun page => pageRows page == reference page) 2 0 = true :=
  pages_ok_join (bits := 1) (pos := 0) pages_ok_part0 pages_ok_part1

private def pages_ok_level2_1 : Fast.allBlock (fun page => pageRows page == reference page) 2 4 = true :=
  pages_ok_join (bits := 1) (pos := 4) pages_ok_part2 pages_ok_part3

private def pages_ok_level2_2 : Fast.allBlock (fun page => pageRows page == reference page) 2 8 = true :=
  pages_ok_join (bits := 1) (pos := 8) pages_ok_part4 pages_ok_part5

private def pages_ok_level2_3 : Fast.allBlock (fun page => pageRows page == reference page) 2 12 = true :=
  pages_ok_join (bits := 1) (pos := 12) pages_ok_part6 pages_ok_part7

private def pages_ok_level2_4 : Fast.allBlock (fun page => pageRows page == reference page) 2 16 = true :=
  pages_ok_join (bits := 1) (pos := 16) pages_ok_part8 pages_ok_part9

private def pages_ok_level2_5 : Fast.allBlock (fun page => pageRows page == reference page) 2 20 = true :=
  pages_ok_join (bits := 1) (pos := 20) pages_ok_part10 pages_ok_part11

private def pages_ok_level2_6 : Fast.allBlock (fun page => pageRows page == reference page) 2 24 = true :=
  pages_ok_join (bits := 1) (pos := 24) pages_ok_part12 pages_ok_part13

private def pages_ok_level2_7 : Fast.allBlock (fun page => pageRows page == reference page) 2 28 = true :=
  pages_ok_join (bits := 1) (pos := 28) pages_ok_part14 pages_ok_part15

private def pages_ok_level2_8 : Fast.allBlock (fun page => pageRows page == reference page) 2 32 = true :=
  pages_ok_join (bits := 1) (pos := 32) pages_ok_part16 pages_ok_part17

private def pages_ok_level2_9 : Fast.allBlock (fun page => pageRows page == reference page) 2 36 = true :=
  pages_ok_join (bits := 1) (pos := 36) pages_ok_part18 pages_ok_part19

private def pages_ok_level2_10 : Fast.allBlock (fun page => pageRows page == reference page) 2 40 = true :=
  pages_ok_join (bits := 1) (pos := 40) pages_ok_part20 pages_ok_part21

private def pages_ok_level2_11 : Fast.allBlock (fun page => pageRows page == reference page) 2 44 = true :=
  pages_ok_join (bits := 1) (pos := 44) pages_ok_part22 pages_ok_part23

private def pages_ok_level2_12 : Fast.allBlock (fun page => pageRows page == reference page) 2 48 = true :=
  pages_ok_join (bits := 1) (pos := 48) pages_ok_part24 pages_ok_part25

private def pages_ok_level2_13 : Fast.allBlock (fun page => pageRows page == reference page) 2 52 = true :=
  pages_ok_join (bits := 1) (pos := 52) pages_ok_part26 pages_ok_part27

private def pages_ok_level2_14 : Fast.allBlock (fun page => pageRows page == reference page) 2 56 = true :=
  pages_ok_join (bits := 1) (pos := 56) pages_ok_part28 pages_ok_part29

private def pages_ok_level2_15 : Fast.allBlock (fun page => pageRows page == reference page) 2 60 = true :=
  pages_ok_join (bits := 1) (pos := 60) pages_ok_part30 pages_ok_part31

private def pages_ok_level2_16 : Fast.allBlock (fun page => pageRows page == reference page) 2 64 = true :=
  pages_ok_join (bits := 1) (pos := 64) pages_ok_part32 pages_ok_part33

private def pages_ok_level2_17 : Fast.allBlock (fun page => pageRows page == reference page) 2 68 = true :=
  pages_ok_join (bits := 1) (pos := 68) pages_ok_part34 pages_ok_part35

private def pages_ok_level2_18 : Fast.allBlock (fun page => pageRows page == reference page) 2 72 = true :=
  pages_ok_join (bits := 1) (pos := 72) pages_ok_part36 pages_ok_part37

private def pages_ok_level2_19 : Fast.allBlock (fun page => pageRows page == reference page) 2 76 = true :=
  pages_ok_join (bits := 1) (pos := 76) pages_ok_part38 pages_ok_part39

private def pages_ok_level2_20 : Fast.allBlock (fun page => pageRows page == reference page) 2 80 = true :=
  pages_ok_join (bits := 1) (pos := 80) pages_ok_part40 pages_ok_part41

private def pages_ok_level2_21 : Fast.allBlock (fun page => pageRows page == reference page) 2 84 = true :=
  pages_ok_join (bits := 1) (pos := 84) pages_ok_part42 pages_ok_part43

private def pages_ok_level2_22 : Fast.allBlock (fun page => pageRows page == reference page) 2 88 = true :=
  pages_ok_join (bits := 1) (pos := 88) pages_ok_part44 pages_ok_part45

private def pages_ok_level2_23 : Fast.allBlock (fun page => pageRows page == reference page) 2 92 = true :=
  pages_ok_join (bits := 1) (pos := 92) pages_ok_part46 pages_ok_part47

private def pages_ok_level2_24 : Fast.allBlock (fun page => pageRows page == reference page) 2 96 = true :=
  pages_ok_join (bits := 1) (pos := 96) pages_ok_part48 pages_ok_part49

private def pages_ok_level2_25 : Fast.allBlock (fun page => pageRows page == reference page) 2 100 = true :=
  pages_ok_join (bits := 1) (pos := 100) pages_ok_part50 pages_ok_part51

private def pages_ok_level2_26 : Fast.allBlock (fun page => pageRows page == reference page) 2 104 = true :=
  pages_ok_join (bits := 1) (pos := 104) pages_ok_part52 pages_ok_part53

private def pages_ok_level2_27 : Fast.allBlock (fun page => pageRows page == reference page) 2 108 = true :=
  pages_ok_join (bits := 1) (pos := 108) pages_ok_part54 pages_ok_part55

private def pages_ok_level2_28 : Fast.allBlock (fun page => pageRows page == reference page) 2 112 = true :=
  pages_ok_join (bits := 1) (pos := 112) pages_ok_part56 pages_ok_part57

private def pages_ok_level2_29 : Fast.allBlock (fun page => pageRows page == reference page) 2 116 = true :=
  pages_ok_join (bits := 1) (pos := 116) pages_ok_part58 pages_ok_part59

private def pages_ok_level2_30 : Fast.allBlock (fun page => pageRows page == reference page) 2 120 = true :=
  pages_ok_join (bits := 1) (pos := 120) pages_ok_part60 pages_ok_part61

private def pages_ok_level2_31 : Fast.allBlock (fun page => pageRows page == reference page) 2 124 = true :=
  pages_ok_join (bits := 1) (pos := 124) pages_ok_part62 pages_ok_part63

private def pages_ok_level2_32 : Fast.allBlock (fun page => pageRows page == reference page) 2 128 = true :=
  pages_ok_join (bits := 1) (pos := 128) pages_ok_part64 pages_ok_part65

private def pages_ok_level2_33 : Fast.allBlock (fun page => pageRows page == reference page) 2 132 = true :=
  pages_ok_join (bits := 1) (pos := 132) pages_ok_part66 pages_ok_part67

private def pages_ok_level2_34 : Fast.allBlock (fun page => pageRows page == reference page) 2 136 = true :=
  pages_ok_join (bits := 1) (pos := 136) pages_ok_part68 pages_ok_part69

private def pages_ok_level2_35 : Fast.allBlock (fun page => pageRows page == reference page) 2 140 = true :=
  pages_ok_join (bits := 1) (pos := 140) pages_ok_part70 pages_ok_part71

private def pages_ok_level2_36 : Fast.allBlock (fun page => pageRows page == reference page) 2 144 = true :=
  pages_ok_join (bits := 1) (pos := 144) pages_ok_part72 pages_ok_part73

private def pages_ok_level2_37 : Fast.allBlock (fun page => pageRows page == reference page) 2 148 = true :=
  pages_ok_join (bits := 1) (pos := 148) pages_ok_part74 pages_ok_part75

private def pages_ok_level2_38 : Fast.allBlock (fun page => pageRows page == reference page) 2 152 = true :=
  pages_ok_join (bits := 1) (pos := 152) pages_ok_part76 pages_ok_part77

private def pages_ok_level2_39 : Fast.allBlock (fun page => pageRows page == reference page) 2 156 = true :=
  pages_ok_join (bits := 1) (pos := 156) pages_ok_part78 pages_ok_part79

private def pages_ok_level2_40 : Fast.allBlock (fun page => pageRows page == reference page) 2 160 = true :=
  pages_ok_join (bits := 1) (pos := 160) pages_ok_part80 pages_ok_part81

private def pages_ok_level2_41 : Fast.allBlock (fun page => pageRows page == reference page) 2 164 = true :=
  pages_ok_join (bits := 1) (pos := 164) pages_ok_part82 pages_ok_part83

private def pages_ok_level2_42 : Fast.allBlock (fun page => pageRows page == reference page) 2 168 = true :=
  pages_ok_join (bits := 1) (pos := 168) pages_ok_part84 pages_ok_part85

private def pages_ok_level2_43 : Fast.allBlock (fun page => pageRows page == reference page) 2 172 = true :=
  pages_ok_join (bits := 1) (pos := 172) pages_ok_part86 pages_ok_part87

private def pages_ok_level2_44 : Fast.allBlock (fun page => pageRows page == reference page) 2 176 = true :=
  pages_ok_join (bits := 1) (pos := 176) pages_ok_part88 pages_ok_part89

private def pages_ok_level2_45 : Fast.allBlock (fun page => pageRows page == reference page) 2 180 = true :=
  pages_ok_join (bits := 1) (pos := 180) pages_ok_part90 pages_ok_part91

private def pages_ok_level2_46 : Fast.allBlock (fun page => pageRows page == reference page) 2 184 = true :=
  pages_ok_join (bits := 1) (pos := 184) pages_ok_part92 pages_ok_part93

private def pages_ok_level2_47 : Fast.allBlock (fun page => pageRows page == reference page) 2 188 = true :=
  pages_ok_join (bits := 1) (pos := 188) pages_ok_part94 pages_ok_part95

private def pages_ok_level2_48 : Fast.allBlock (fun page => pageRows page == reference page) 2 192 = true :=
  pages_ok_join (bits := 1) (pos := 192) pages_ok_part96 pages_ok_part97

private def pages_ok_level2_49 : Fast.allBlock (fun page => pageRows page == reference page) 2 196 = true :=
  pages_ok_join (bits := 1) (pos := 196) pages_ok_part98 pages_ok_part99

private def pages_ok_level2_50 : Fast.allBlock (fun page => pageRows page == reference page) 2 200 = true :=
  pages_ok_join (bits := 1) (pos := 200) pages_ok_part100 pages_ok_part101

private def pages_ok_level2_51 : Fast.allBlock (fun page => pageRows page == reference page) 2 204 = true :=
  pages_ok_join (bits := 1) (pos := 204) pages_ok_part102 pages_ok_part103

private def pages_ok_level2_52 : Fast.allBlock (fun page => pageRows page == reference page) 2 208 = true :=
  pages_ok_join (bits := 1) (pos := 208) pages_ok_part104 pages_ok_part105

private def pages_ok_level2_53 : Fast.allBlock (fun page => pageRows page == reference page) 2 212 = true :=
  pages_ok_join (bits := 1) (pos := 212) pages_ok_part106 pages_ok_part107

private def pages_ok_level2_54 : Fast.allBlock (fun page => pageRows page == reference page) 2 216 = true :=
  pages_ok_join (bits := 1) (pos := 216) pages_ok_part108 pages_ok_part109

private def pages_ok_level2_55 : Fast.allBlock (fun page => pageRows page == reference page) 2 220 = true :=
  pages_ok_join (bits := 1) (pos := 220) pages_ok_part110 pages_ok_part111

private def pages_ok_level2_56 : Fast.allBlock (fun page => pageRows page == reference page) 2 224 = true :=
  pages_ok_join (bits := 1) (pos := 224) pages_ok_part112 pages_ok_part113

private def pages_ok_level2_57 : Fast.allBlock (fun page => pageRows page == reference page) 2 228 = true :=
  pages_ok_join (bits := 1) (pos := 228) pages_ok_part114 pages_ok_part115

private def pages_ok_level2_58 : Fast.allBlock (fun page => pageRows page == reference page) 2 232 = true :=
  pages_ok_join (bits := 1) (pos := 232) pages_ok_part116 pages_ok_part117

private def pages_ok_level2_59 : Fast.allBlock (fun page => pageRows page == reference page) 2 236 = true :=
  pages_ok_join (bits := 1) (pos := 236) pages_ok_part118 pages_ok_part119

private def pages_ok_level2_60 : Fast.allBlock (fun page => pageRows page == reference page) 2 240 = true :=
  pages_ok_join (bits := 1) (pos := 240) pages_ok_part120 pages_ok_part121

private def pages_ok_level2_61 : Fast.allBlock (fun page => pageRows page == reference page) 2 244 = true :=
  pages_ok_join (bits := 1) (pos := 244) pages_ok_part122 pages_ok_part123

private def pages_ok_level2_62 : Fast.allBlock (fun page => pageRows page == reference page) 2 248 = true :=
  pages_ok_join (bits := 1) (pos := 248) pages_ok_part124 pages_ok_part125

private def pages_ok_level2_63 : Fast.allBlock (fun page => pageRows page == reference page) 2 252 = true :=
  pages_ok_join (bits := 1) (pos := 252) pages_ok_part126 pages_ok_part127

private def pages_ok_level3_0 : Fast.allBlock (fun page => pageRows page == reference page) 3 0 = true :=
  pages_ok_join (bits := 2) (pos := 0) pages_ok_level2_0 pages_ok_level2_1

private def pages_ok_level3_1 : Fast.allBlock (fun page => pageRows page == reference page) 3 8 = true :=
  pages_ok_join (bits := 2) (pos := 8) pages_ok_level2_2 pages_ok_level2_3

private def pages_ok_level3_2 : Fast.allBlock (fun page => pageRows page == reference page) 3 16 = true :=
  pages_ok_join (bits := 2) (pos := 16) pages_ok_level2_4 pages_ok_level2_5

private def pages_ok_level3_3 : Fast.allBlock (fun page => pageRows page == reference page) 3 24 = true :=
  pages_ok_join (bits := 2) (pos := 24) pages_ok_level2_6 pages_ok_level2_7

private def pages_ok_level3_4 : Fast.allBlock (fun page => pageRows page == reference page) 3 32 = true :=
  pages_ok_join (bits := 2) (pos := 32) pages_ok_level2_8 pages_ok_level2_9

private def pages_ok_level3_5 : Fast.allBlock (fun page => pageRows page == reference page) 3 40 = true :=
  pages_ok_join (bits := 2) (pos := 40) pages_ok_level2_10 pages_ok_level2_11

private def pages_ok_level3_6 : Fast.allBlock (fun page => pageRows page == reference page) 3 48 = true :=
  pages_ok_join (bits := 2) (pos := 48) pages_ok_level2_12 pages_ok_level2_13

private def pages_ok_level3_7 : Fast.allBlock (fun page => pageRows page == reference page) 3 56 = true :=
  pages_ok_join (bits := 2) (pos := 56) pages_ok_level2_14 pages_ok_level2_15

private def pages_ok_level3_8 : Fast.allBlock (fun page => pageRows page == reference page) 3 64 = true :=
  pages_ok_join (bits := 2) (pos := 64) pages_ok_level2_16 pages_ok_level2_17

private def pages_ok_level3_9 : Fast.allBlock (fun page => pageRows page == reference page) 3 72 = true :=
  pages_ok_join (bits := 2) (pos := 72) pages_ok_level2_18 pages_ok_level2_19

private def pages_ok_level3_10 : Fast.allBlock (fun page => pageRows page == reference page) 3 80 = true :=
  pages_ok_join (bits := 2) (pos := 80) pages_ok_level2_20 pages_ok_level2_21

private def pages_ok_level3_11 : Fast.allBlock (fun page => pageRows page == reference page) 3 88 = true :=
  pages_ok_join (bits := 2) (pos := 88) pages_ok_level2_22 pages_ok_level2_23

private def pages_ok_level3_12 : Fast.allBlock (fun page => pageRows page == reference page) 3 96 = true :=
  pages_ok_join (bits := 2) (pos := 96) pages_ok_level2_24 pages_ok_level2_25

private def pages_ok_level3_13 : Fast.allBlock (fun page => pageRows page == reference page) 3 104 = true :=
  pages_ok_join (bits := 2) (pos := 104) pages_ok_level2_26 pages_ok_level2_27

private def pages_ok_level3_14 : Fast.allBlock (fun page => pageRows page == reference page) 3 112 = true :=
  pages_ok_join (bits := 2) (pos := 112) pages_ok_level2_28 pages_ok_level2_29

private def pages_ok_level3_15 : Fast.allBlock (fun page => pageRows page == reference page) 3 120 = true :=
  pages_ok_join (bits := 2) (pos := 120) pages_ok_level2_30 pages_ok_level2_31

private def pages_ok_level3_16 : Fast.allBlock (fun page => pageRows page == reference page) 3 128 = true :=
  pages_ok_join (bits := 2) (pos := 128) pages_ok_level2_32 pages_ok_level2_33

private def pages_ok_level3_17 : Fast.allBlock (fun page => pageRows page == reference page) 3 136 = true :=
  pages_ok_join (bits := 2) (pos := 136) pages_ok_level2_34 pages_ok_level2_35

private def pages_ok_level3_18 : Fast.allBlock (fun page => pageRows page == reference page) 3 144 = true :=
  pages_ok_join (bits := 2) (pos := 144) pages_ok_level2_36 pages_ok_level2_37

private def pages_ok_level3_19 : Fast.allBlock (fun page => pageRows page == reference page) 3 152 = true :=
  pages_ok_join (bits := 2) (pos := 152) pages_ok_level2_38 pages_ok_level2_39

private def pages_ok_level3_20 : Fast.allBlock (fun page => pageRows page == reference page) 3 160 = true :=
  pages_ok_join (bits := 2) (pos := 160) pages_ok_level2_40 pages_ok_level2_41

private def pages_ok_level3_21 : Fast.allBlock (fun page => pageRows page == reference page) 3 168 = true :=
  pages_ok_join (bits := 2) (pos := 168) pages_ok_level2_42 pages_ok_level2_43

private def pages_ok_level3_22 : Fast.allBlock (fun page => pageRows page == reference page) 3 176 = true :=
  pages_ok_join (bits := 2) (pos := 176) pages_ok_level2_44 pages_ok_level2_45

private def pages_ok_level3_23 : Fast.allBlock (fun page => pageRows page == reference page) 3 184 = true :=
  pages_ok_join (bits := 2) (pos := 184) pages_ok_level2_46 pages_ok_level2_47

private def pages_ok_level3_24 : Fast.allBlock (fun page => pageRows page == reference page) 3 192 = true :=
  pages_ok_join (bits := 2) (pos := 192) pages_ok_level2_48 pages_ok_level2_49

private def pages_ok_level3_25 : Fast.allBlock (fun page => pageRows page == reference page) 3 200 = true :=
  pages_ok_join (bits := 2) (pos := 200) pages_ok_level2_50 pages_ok_level2_51

private def pages_ok_level3_26 : Fast.allBlock (fun page => pageRows page == reference page) 3 208 = true :=
  pages_ok_join (bits := 2) (pos := 208) pages_ok_level2_52 pages_ok_level2_53

private def pages_ok_level3_27 : Fast.allBlock (fun page => pageRows page == reference page) 3 216 = true :=
  pages_ok_join (bits := 2) (pos := 216) pages_ok_level2_54 pages_ok_level2_55

private def pages_ok_level3_28 : Fast.allBlock (fun page => pageRows page == reference page) 3 224 = true :=
  pages_ok_join (bits := 2) (pos := 224) pages_ok_level2_56 pages_ok_level2_57

private def pages_ok_level3_29 : Fast.allBlock (fun page => pageRows page == reference page) 3 232 = true :=
  pages_ok_join (bits := 2) (pos := 232) pages_ok_level2_58 pages_ok_level2_59

private def pages_ok_level3_30 : Fast.allBlock (fun page => pageRows page == reference page) 3 240 = true :=
  pages_ok_join (bits := 2) (pos := 240) pages_ok_level2_60 pages_ok_level2_61

private def pages_ok_level3_31 : Fast.allBlock (fun page => pageRows page == reference page) 3 248 = true :=
  pages_ok_join (bits := 2) (pos := 248) pages_ok_level2_62 pages_ok_level2_63

private def pages_ok_level4_0 : Fast.allBlock (fun page => pageRows page == reference page) 4 0 = true :=
  pages_ok_join (bits := 3) (pos := 0) pages_ok_level3_0 pages_ok_level3_1

private def pages_ok_level4_1 : Fast.allBlock (fun page => pageRows page == reference page) 4 16 = true :=
  pages_ok_join (bits := 3) (pos := 16) pages_ok_level3_2 pages_ok_level3_3

private def pages_ok_level4_2 : Fast.allBlock (fun page => pageRows page == reference page) 4 32 = true :=
  pages_ok_join (bits := 3) (pos := 32) pages_ok_level3_4 pages_ok_level3_5

private def pages_ok_level4_3 : Fast.allBlock (fun page => pageRows page == reference page) 4 48 = true :=
  pages_ok_join (bits := 3) (pos := 48) pages_ok_level3_6 pages_ok_level3_7

private def pages_ok_level4_4 : Fast.allBlock (fun page => pageRows page == reference page) 4 64 = true :=
  pages_ok_join (bits := 3) (pos := 64) pages_ok_level3_8 pages_ok_level3_9

private def pages_ok_level4_5 : Fast.allBlock (fun page => pageRows page == reference page) 4 80 = true :=
  pages_ok_join (bits := 3) (pos := 80) pages_ok_level3_10 pages_ok_level3_11

private def pages_ok_level4_6 : Fast.allBlock (fun page => pageRows page == reference page) 4 96 = true :=
  pages_ok_join (bits := 3) (pos := 96) pages_ok_level3_12 pages_ok_level3_13

private def pages_ok_level4_7 : Fast.allBlock (fun page => pageRows page == reference page) 4 112 = true :=
  pages_ok_join (bits := 3) (pos := 112) pages_ok_level3_14 pages_ok_level3_15

private def pages_ok_level4_8 : Fast.allBlock (fun page => pageRows page == reference page) 4 128 = true :=
  pages_ok_join (bits := 3) (pos := 128) pages_ok_level3_16 pages_ok_level3_17

private def pages_ok_level4_9 : Fast.allBlock (fun page => pageRows page == reference page) 4 144 = true :=
  pages_ok_join (bits := 3) (pos := 144) pages_ok_level3_18 pages_ok_level3_19

private def pages_ok_level4_10 : Fast.allBlock (fun page => pageRows page == reference page) 4 160 = true :=
  pages_ok_join (bits := 3) (pos := 160) pages_ok_level3_20 pages_ok_level3_21

private def pages_ok_level4_11 : Fast.allBlock (fun page => pageRows page == reference page) 4 176 = true :=
  pages_ok_join (bits := 3) (pos := 176) pages_ok_level3_22 pages_ok_level3_23

private def pages_ok_level4_12 : Fast.allBlock (fun page => pageRows page == reference page) 4 192 = true :=
  pages_ok_join (bits := 3) (pos := 192) pages_ok_level3_24 pages_ok_level3_25

private def pages_ok_level4_13 : Fast.allBlock (fun page => pageRows page == reference page) 4 208 = true :=
  pages_ok_join (bits := 3) (pos := 208) pages_ok_level3_26 pages_ok_level3_27

private def pages_ok_level4_14 : Fast.allBlock (fun page => pageRows page == reference page) 4 224 = true :=
  pages_ok_join (bits := 3) (pos := 224) pages_ok_level3_28 pages_ok_level3_29

private def pages_ok_level4_15 : Fast.allBlock (fun page => pageRows page == reference page) 4 240 = true :=
  pages_ok_join (bits := 3) (pos := 240) pages_ok_level3_30 pages_ok_level3_31

private def pages_ok_level5_0 : Fast.allBlock (fun page => pageRows page == reference page) 5 0 = true :=
  pages_ok_join (bits := 4) (pos := 0) pages_ok_level4_0 pages_ok_level4_1

private def pages_ok_level5_1 : Fast.allBlock (fun page => pageRows page == reference page) 5 32 = true :=
  pages_ok_join (bits := 4) (pos := 32) pages_ok_level4_2 pages_ok_level4_3

private def pages_ok_level5_2 : Fast.allBlock (fun page => pageRows page == reference page) 5 64 = true :=
  pages_ok_join (bits := 4) (pos := 64) pages_ok_level4_4 pages_ok_level4_5

private def pages_ok_level5_3 : Fast.allBlock (fun page => pageRows page == reference page) 5 96 = true :=
  pages_ok_join (bits := 4) (pos := 96) pages_ok_level4_6 pages_ok_level4_7

private def pages_ok_level5_4 : Fast.allBlock (fun page => pageRows page == reference page) 5 128 = true :=
  pages_ok_join (bits := 4) (pos := 128) pages_ok_level4_8 pages_ok_level4_9

private def pages_ok_level5_5 : Fast.allBlock (fun page => pageRows page == reference page) 5 160 = true :=
  pages_ok_join (bits := 4) (pos := 160) pages_ok_level4_10 pages_ok_level4_11

private def pages_ok_level5_6 : Fast.allBlock (fun page => pageRows page == reference page) 5 192 = true :=
  pages_ok_join (bits := 4) (pos := 192) pages_ok_level4_12 pages_ok_level4_13

private def pages_ok_level5_7 : Fast.allBlock (fun page => pageRows page == reference page) 5 224 = true :=
  pages_ok_join (bits := 4) (pos := 224) pages_ok_level4_14 pages_ok_level4_15

private def pages_ok_level6_0 : Fast.allBlock (fun page => pageRows page == reference page) 6 0 = true :=
  pages_ok_join (bits := 5) (pos := 0) pages_ok_level5_0 pages_ok_level5_1

private def pages_ok_level6_1 : Fast.allBlock (fun page => pageRows page == reference page) 6 64 = true :=
  pages_ok_join (bits := 5) (pos := 64) pages_ok_level5_2 pages_ok_level5_3

private def pages_ok_level6_2 : Fast.allBlock (fun page => pageRows page == reference page) 6 128 = true :=
  pages_ok_join (bits := 5) (pos := 128) pages_ok_level5_4 pages_ok_level5_5

private def pages_ok_level6_3 : Fast.allBlock (fun page => pageRows page == reference page) 6 192 = true :=
  pages_ok_join (bits := 5) (pos := 192) pages_ok_level5_6 pages_ok_level5_7

private def pages_ok_level7_0 : Fast.allBlock (fun page => pageRows page == reference page) 7 0 = true :=
  pages_ok_join (bits := 6) (pos := 0) pages_ok_level6_0 pages_ok_level6_1

private def pages_ok_level7_1 : Fast.allBlock (fun page => pageRows page == reference page) 7 128 = true :=
  pages_ok_join (bits := 6) (pos := 128) pages_ok_level6_2 pages_ok_level6_3

private def pages_ok_level8_0 : Fast.allBlock (fun page => pageRows page == reference page) 8 0 = true :=
  pages_ok_join (bits := 7) (pos := 0) pages_ok_level7_0 pages_ok_level7_1

private theorem pages_ok : Fast.allBlock (fun page => pageRows page == reference page) 8 0 = true := pages_ok_level8_0

theorem page_eq {page : Nat} (h : page < 256) : pageRows page = reference page := by
  exact beq_iff_eq.mp (Fast.block_covers (i := page) pages_ok (by omega) (by norm_num; omega))

end TenSearch.Dense

end

section

namespace TenSearch.Dense

private theorem row_mem {page p y : Nat} (hp : page < 256) :
    (p,y) ∈ pageRows page ↔ 256*page ≤ y ∧ y < 256*page+256 ∧ Fast.powerBasePacked y = some p := by
  rw [page_eq hp,reference]
  constructor
  · intro h
    obtain ⟨n,hn,hv⟩ := List.mem_filterMap.mp h
    obtain ⟨a,b⟩ := List.mem_range'_1.mp hn
    cases he : Fast.powerBasePacked n with
    | none => rw [he] at hv; contradiction
    | some pp =>
      rw [he] at hv
      simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at hv
      obtain ⟨rfl,rfl⟩ := hv
      exact ⟨a,b,he⟩
  · rintro ⟨a,b,h⟩
    exact List.mem_filterMap.mpr ⟨y,List.mem_range'_1.mpr ⟨a,b⟩,by rw [h]; rfl⟩

def interval (s : St) (hi : Nat) : List (Nat × Nat) :=
  if hi < 65536 then
    let pages := List.range' (s.lo/256) (hi/256+1-s.lo/256)
    (pages.flatMap pageRows).filter (fun py => py.2 ≤ hi && admissible s py.1 py.2)
  else (List.range' s.lo (hi+1-s.lo)).flatMap (packedCandidate s)

theorem candidate_mem {s : St} {n p y : Nat} :
    (p,y) ∈ packedCandidate s n ↔ n=y ∧ admissible s p y = true ∧ Fast.powerBasePacked y = some p := by
  unfold packedCandidate
  cases h : Fast.powerBasePacked n with
  | none =>
    constructor
    · intro h; contradiction
    · rintro ⟨rfl,_,eq⟩; rw [h] at eq; contradiction
  | some q =>
    change (p,y) ∈ (if admissible s q n = true then [(q,n)] else []) ↔ _
    split
    · rename_i ad
      simp only [List.mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩; exact ⟨rfl,ad,h⟩
      · rintro ⟨rfl,_,eq⟩
        rw [h] at eq
        cases eq
        exact ⟨rfl,rfl⟩
    · rename_i bad
      constructor
      · intro emp; contradiction
      · rintro ⟨rfl,ad,eq⟩
        rw [h] at eq
        cases eq
        exact False.elim (bad ad)

theorem interval_mem {s : St} {hi p y : Nat} :
    (p,y) ∈ interval s hi ↔
      (p,y) ∈ (List.range' s.lo (hi+1-s.lo)).flatMap (packedCandidate s) := by
  rw [interval]
  split
  · rename_i bound
    simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,List.mem_flatMap]
    constructor
    · rintro ⟨⟨page,hp,hr⟩,hy,ad⟩
      obtain ⟨_,upper⟩ := List.mem_range'_1.mp hp
      have hpg : page < 256 := by
        have ⟨a,b⟩ := List.mem_range'_1.mp hp
        omega
      obtain ⟨_,_,pow⟩ := (row_mem hpg).mp hr
      have lo : s.lo ≤ y := (of_decide_eq_true ad).1
      exact ⟨y,List.mem_range'_1.mpr ⟨lo,by omega⟩,candidate_mem.mpr ⟨rfl,ad,pow⟩⟩
    · rintro ⟨n,hn,hr⟩
      obtain ⟨rfl,ad,pow⟩ := candidate_mem.mp hr
      obtain ⟨a,b⟩ := List.mem_range'_1.mp hn
      refine ⟨⟨n/256,List.mem_range'_1.mpr ⟨by omega,by omega⟩,?_⟩,by omega,ad⟩
      exact (row_mem (by omega)).mpr ⟨by omega,by omega,pow⟩
  · rfl

theorem interval_all (s : St) (hi : Nat) (visit : Nat×Nat → Bool) :
    (interval s hi).all visit =
      ((List.range' s.lo (hi+1-s.lo)).flatMap (candidateAt s)).all visit := by
  have ef : packedCandidate s = candidateAt s := funext (packedCandidate_eq s)
  rw [← ef]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor <;> intro h ⟨p,y⟩ hp
  · exact h _ (interval_mem.mpr hp)
  · exact h _ (interval_mem.mp hp)

end TenSearch.Dense

end

section

namespace TenSearch.Fast

def factors (n : ℕ) : List ℕ := factorLoop minFac n n

@[simp] theorem factors_eq (n : ℕ) : factors n = n.primeFactorsList :=
  factorLoop_eq minFac minFac_eq n n (Nat.le_refl _)

def exponent (n p : ℕ) : ℕ := (factors n).count p

@[simp] theorem exponent_eq (n p : ℕ) : exponent n p = n.factorization p := by
  rw [exponent, factors_eq, Nat.primeFactorsList_count_eq]

end TenSearch.Fast

end

section

namespace TenSearch
def fast : Numerics := ⟨Fast.minFac,Fast.factors,Fast.sorted⟩
theorem fast_valid : fast.Valid := ⟨Fast.minFac_eq,Fast.factors_eq,Fast.sorted_eq⟩
end TenSearch

end

section

namespace TenSearch.Numerics

def bounded (c : Numerics) (k : ℕ) (s : St) (visit : (ℕ × ℕ) → Bool) : Bool :=
  let f := c.forcedList s
  blocked f (k+1) s ||
  (if k = 0 then (c.candidateAt s (s.A/(s.B-s.A))).all visit
   else
     let r := c.req f s
     let lo := s.lo
     if 0 < lo && !boundAllows r (k+1-r.length) lo s then true
     else
       let hi := upper r (k+1) s
       !boundAllows r (k+1-r.length) (hi+1) s &&
         (c.enumerate f (k+1) hi s).all visit)

def shortRun (c : Numerics) : ℕ → St → Bool
  | 0,s => s.A != s.B
  | k+1,s => bounded c k s (fun py => shortRun c k (next s py.1 py.2))

def shortRemaining (c : Numerics) (k : ℕ) (s : St) (heavy : List (ℕ × ℕ)) : Bool :=
  bounded c k s (fun py => if py ∈ heavy then true else shortRun c k (next s py.1 py.2))

end TenSearch.Numerics

end

section

/- Separate selected expensive children of a search state into independent proof obligations. -/

namespace TenSearch.Numerics

def runRemaining (c : Numerics) (k : ℕ) (s : St) (heavy : List (ℕ × ℕ)) : Bool :=
  let visit := fun py : ℕ × ℕ =>
    if py ∈ heavy then true else c.run k (next s py.1 py.2)
  let f := c.forcedList s
  blocked f (k+1) s ||
    (if k = 0 then (c.candidateAt s (s.A/(s.B-s.A))).all visit
     else
       let r := c.req f s
       let hi := upper r (k+1) s
       !boundAllows r (k+1-r.length) (hi+1) s &&
         (c.enumerate f (k+1) hi s).all visit)

theorem run_split (c : Numerics) {k : ℕ} {s : St} {heavy : List (ℕ × ℕ)}
    (cheap : c.runRemaining k s heavy = true)
    (large : ∀ py ∈ heavy, c.run k (next s py.1 py.2) = true) :
    c.run (k+1) s = true := by
  have eq (py : ℕ × ℕ) :
      (if py ∈ heavy then true else c.run k (next s py.1 py.2)) =
      c.run k (next s py.1 py.2) := by
    by_cases h : py ∈ heavy
    · simp [h, large py h]
    · simp [h]
  simpa only [runRemaining, eq, run] using cheap

end TenSearch.Numerics

end

section

namespace TenSearch.Numerics

def oneLevel (c : Numerics) (k : ℕ) (s : St) (visit : (ℕ × ℕ) → Bool) : Bool :=
  let f := c.forcedList s
  blocked f (k+1) s ||
    (if k = 0 then (c.candidateAt s (s.A/(s.B-s.A))).all visit
     else
       let r := c.req f s
       let hi := upper r (k+1) s
       !boundAllows r (k+1-r.length) (hi+1) s &&
         (c.enumerate f (k+1) hi s).all visit)

abbrev EmptyIntervals := ∀ k hi s, hi < s.lo →
  TenSearch.enumerate USmooth.products k hi s = []

theorem bounded_eq {c : Numerics} (hc : c.Valid) (he : EmptyIntervals)
    (k : ℕ) (s : St) (visit : (ℕ × ℕ) → Bool) :
    bounded c k s visit = oneLevel c k s visit := by
  unfold bounded oneLevel
  by_cases hz : k = 0
  · simp only [hz, if_true]
  simp only [hz,if_false]
  generalize hh : c.req (c.forcedList s) s = r
  by_cases hlow : 0 < s.lo && !boundAllows r (k+1-r.length) s.lo s
  · have hg := Bool.and_eq_true_iff.mp hlow
    have hp : 0 < s.lo := of_decide_eq_true hg.1
    have hf : boundAllows r (k+1-r.length) s.lo s = false := by simpa using hg.2
    have hu : upper r (k+1) s = s.lo-1 := by simp only [upper,hf,Bool.not_false,if_true]
    have hem := he (k+1) (s.lo-1) s (by omega)
    rw [if_pos hlow, hu, enumerate_eq hc, hem, show s.lo-1+1=s.lo by omega, hf]
    simp
  · rw [if_neg hlow]

theorem shortRun_eq {c : Numerics} (hc : c.Valid) (he : EmptyIntervals) (k : ℕ) (s : St) :
    shortRun c k s = c.run k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [shortRun,bounded_eq hc he,ih]
    rfl

theorem shortRemaining_eq {c : Numerics} (hc : c.Valid) (he : EmptyIntervals)
    (k : ℕ) (s : St) (hs : List (ℕ × ℕ)) :
    shortRemaining c k s hs = c.runRemaining k s hs := by
  simp only [shortRemaining,bounded_eq hc he,shortRun_eq hc he]
  rfl

end TenSearch.Numerics

end

section

namespace TenSearch

theorem run_excludes
    (live : ∀ {k s xs}, Possible s xs → xs.length = k+1 → blocked (k+1) s = false)
    (cover : ∀ {k s p e xs}, Possible s ((p,e)::xs) → xs.length = k →
       blocked (k+1) s = false → guard (k+1) s = true → (p,p^e) ∈ choices (k+1) s)
    {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs) (hr : run xs.length s = true) : False := by
  apply excludes (check := run) (guard := guard) (choices := choices) ?_ ?_ ?_ live cover h hr
  · intro s hz
    simpa [run] using hz
  · intro k s hz hb py hpy
    simp only [run, hb, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hz
    exact hz.2 py hpy
  · intro k s hz hb
    simp only [run, hb, Bool.false_or, Bool.and_eq_true] at hz
    exact hz.1

end TenSearch

end

section

namespace TenResidual

def plusProd (ys : List ℕ) : ℕ := (ys.map (· + 1)).prod

theorem ratio_bound {xs ys : List ℕ} (h : List.Forall₂ (· ≤ ·) xs ys) :
    plusProd ys * xs.prod ≤ plusProd xs * ys.prod := by
  induction h with
  | nil => simp [plusProd]
  | @cons x y xs ys hxy _ ih =>
    have hc : (y+1)*x ≤ (x+1)*y := by nlinarith
    simpa only [plusProd, List.map_cons, List.prod_cons, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul hc ih

theorem prod_pos {ys : List ℕ} (h : ∀ y ∈ ys, 0 < y) : 0 < ys.prod := by
  induction ys with
  | nil => decide
  | cons y ys ih =>
    exact Nat.mul_pos (h y (by simp)) (ih fun z hz => h z (by simp [hz]))

theorem lower_bounds {A B : ℕ} {xs ys : List ℕ}
    (h : List.Forall₂ (· ≤ ·) xs ys) (hy : ∀ z ∈ ys, 0 < z)
    (balance : A * plusProd ys = B * ys.prod) : B * xs.prod ≤ A * plusProd xs := by
  have hb := Nat.mul_le_mul_left A (ratio_bound h)
  apply Nat.le_of_mul_le_mul_right _ (prod_pos hy)
  calc
    B * xs.prod * ys.prod = (B * ys.prod) * xs.prod := by ring
    _ = (A * plusProd ys) * xs.prod := by rw [balance]
    _ ≤ (A * plusProd xs) * ys.prod := by simpa only [Nat.mul_assoc] using hb

theorem uniform_bound {A B y : ℕ} {ys : List ℕ}
    (lo : ∀ z ∈ ys, y ≤ z) (hy : ∀ z ∈ ys, 0 < z)
    (balance : A * plusProd ys = B * ys.prod) :
    B * y^ys.length ≤ A * (y+1)^ys.length := by
  have h : List.Forall₂ (· ≤ ·) (List.replicate ys.length y) ys := by
    clear balance hy
    induction ys with
    | nil => exact .nil
    | cons z zs ih =>
      simp only [List.length_cons, List.replicate_succ]
      exact .cons (lo z (by simp)) (ih (fun t ht => lo t (by simp [ht])))
  simpa [plusProd] using lower_bounds h hy balance

theorem numerator_dvd {A B : ℕ} {ys : List ℕ} (cop : A.Coprime B)
    (balance : A * plusProd ys = B * ys.prod) : A ∣ ys.prod := by
  apply cop.dvd_of_dvd_mul_left
  rw [← balance]
  exact dvd_mul_right ..  

theorem denominator_dvd {A B : ℕ} {ys : List ℕ} (cop : A.Coprime B)
    (balance : A * plusProd ys = B * ys.prod) : B ∣ plusProd ys := by
  apply cop.symm.dvd_of_dvd_mul_left
  rw [balance]
  exact dvd_mul_right ..

theorem singleton_exact {A B y : ℕ} (lt : A < B) (eq : A * (y+1) = B*y) :
    (B-A) ∣ A ∧ y = A/(B-A) := by
  have hs : B = A + (B-A) := by omega
  have he : A = (B-A)*y := by
    calc
      A = (A*(y+1) - A*y) := by rw [Nat.mul_add]; omega
      _ = B*y - A*y := by rw [eq]
      _ = (B-A)*y := by rw [Nat.sub_mul]
  refine ⟨⟨y, he⟩, ?_⟩
  conv_rhs => arg 1; rw [he]
  exact (Nat.mul_div_cancel_left y (by omega : 0 < B-A)).symm

def value (v : ℕ × ℕ) : ℕ := v.1^v.2

theorem absent_coprime (p : ℕ) (pr : p.Prime) (xs : List (ℕ × ℕ))
    (allp : ∀ x ∈ xs, x.1.Prime) (absent : p ∉ xs.map Prod.fst) :
    p.Coprime (xs.map value).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    simp only [List.map_cons, List.prod_cons]
    apply Nat.Coprime.mul_right
    · exact ((Nat.coprime_primes pr (allp x (by simp))).2 absent.1).pow_right x.2
    · exact ih (fun v hv => allp v (by simp [hv])) absent.2

theorem forced_exponent {p k : ℕ} (pr : p.Prime) (hk : 0 < k) (xs : List (ℕ × ℕ))
    (allp : ∀ x ∈ xs, x.1.Prime) (nodup : (xs.map Prod.fst).Nodup)
    (dvd : p^k ∣ (xs.map value).prod) : ∃ e, (p,e) ∈ xs ∧ k ≤ e := by
  induction xs with
  | nil =>
    exfalso
    exact pr.not_dvd_one ((dvd_pow_self p hk.ne').trans dvd)
  | cons a xs ih =>
    obtain ⟨q,e⟩ := a
    simp only [List.map_cons, List.nodup_cons] at nodup
    have htail := fun v (hv : v ∈ xs) => allp v (by simp [hv])
    change p^k ∣ q^e * (xs.map value).prod at dvd
    by_cases eq : p = q
    · subst q
      have cop := (absent_coprime p pr xs htail nodup.1).pow_left k
      exact ⟨e, by simp, (Nat.pow_dvd_pow_iff_le_right pr.one_lt).mp
        (cop.dvd_of_dvd_mul_right dvd)⟩
    · have cop := ((Nat.coprime_primes pr (allp (q,e) (by simp))).2 eq).pow k e
      obtain ⟨v, mem, bound⟩ := ih htail nodup.2 (cop.dvd_of_dvd_mul_left dvd)
      exact ⟨v, by simp [mem], bound⟩

end TenResidual

namespace TenResidual

theorem one_free {A B y : ℕ} {ys : List ℕ}
    (balance : A * plusProd (y::ys) = B*(y::ys).prod) : y+1 ∣ B*ys.prod := by
  apply (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left y)).dvd_of_dvd_mul_left
  have h : y+1 ∣ A*plusProd (y::ys) := by
    change y+1 ∣ A*((y+1)*plusProd ys)
    rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  simpa only [List.prod_cons, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
    balance ▸ h

theorem one_free_smooth {A B y hi : ℕ} {xs : List (ℕ × ℕ)} (F : Finset ℕ)
    (allp : ∀ x ∈ xs, x.1.Prime) (bases : ∀ q ∈ xs.map Prod.fst, q ∈ F)
    (upper : y ≤ hi) (balance : A*plusProd (y::xs.map value) = B * (y::xs.map value).prod) :
    y+1 ∣ B * ∏ q ∈ F, q^(Nat.log q (hi+1)) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p k hp hpk
  by_cases hf : p ∈ F
  · have hlog := Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd (by omega) hpk).trans
      (by omega : y+1 ≤ hi+1))
    exact dvd_mul_of_dvd_right ((pow_dvd_pow p hlog).trans
      (Finset.dvd_prod_of_mem (fun q => q^(Nat.log q (hi+1))) hf)) _
  · have cop := (absent_coprime p hp xs allp (fun h => hf (bases _ h))).pow_left k
    exact dvd_mul_of_dvd_left (cop.dvd_of_dvd_mul_right (hpk.trans (one_free balance))) _

theorem step_balance {A B y : ℕ} {ys : List ℕ}
    (balance : A * plusProd (y::ys) = B*(y::ys).prod) :
    (A*(y+1))*plusProd ys = (B*y)*ys.prod := by
  simpa [plusProd, Nat.mul_assoc] using balance

theorem normalize_balance {A B : ℕ} {ys : List ℕ} (pos : 0 < A)
    (balance : A * plusProd ys = B * ys.prod) :
    (A / A.gcd B) * plusProd ys = (B / A.gcd B) * ys.prod := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left B pos)
  calc
    A / A.gcd B * plusProd ys * A.gcd B = A / A.gcd B * A.gcd B * plusProd ys := by ring
    _ = B * ys.prod := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..), balance]
    _ = B / A.gcd B * ys.prod * A.gcd B := by
      rw [Nat.mul_right_comm (B / A.gcd B), Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]

theorem prod_le_plus (ys : List ℕ) : ys.prod ≤ plusProd ys := by
  induction ys with
  | nil => decide
  | cons y ys ih => exact Nat.mul_le_mul (by omega : y ≤ y+1) ih

theorem res_lt {A B y : ℕ} {ys : List ℕ} (pos : 0 < A) (hy : ∀ z ∈ ys, 0 < z)
    (balance : A * plusProd (y::ys) = B * (y::ys).prod) : A < B := by
  by_contra! hn
  have hn' : B * (y::ys).prod ≤ A * (y::ys).prod := Nat.mul_le_mul_right _ hn
  have big : (y::ys).prod < plusProd (y::ys) := by
    change y * ys.prod < (y+1) * plusProd ys
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : y < y+1) (prod_pos hy))
      (Nat.mul_le_mul_left _ (prod_le_plus ys))
  exact (Nat.mul_lt_mul_of_pos_left big pos).not_ge (balance ▸ hn')

end TenResidual

namespace TenResidual

/-- A version with independently chosen caps, allowing overlap in the source supports. -/
theorem one_free_caps {A B y hi C : ℕ} {xs : List (ℕ × ℕ)} (F : Finset ℕ)
    (allp : ∀ x ∈ xs, x.1.Prime) (bases : ∀ q ∈ xs.map Prod.fst, q ∈ F)
    (hF : ∀ p ∈ F, p.Prime → p^(Nat.log p (hi+1)) ∣ C)
    (hB : ∀ p k : ℕ, p.Prime → p ∉ F → p^k ∣ B → p^k ∣ C)
    (upper : y ≤ hi) (balance : A*plusProd (y::xs.map value) = B * (y::xs.map value).prod) :
    y+1 ∣ C := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p k hp hpk
  by_cases hf : p ∈ F
  · have hlog := Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd (by omega) hpk).trans
      (by omega : y+1 ≤ hi+1))
    exact (pow_dvd_pow p hlog).trans (hF p hf hp)
  · have cop := (absent_coprime p hp xs allp (fun h => hf (bases _ h))).pow_left k
    exact hB p k hp hf (cop.dvd_of_dvd_mul_right (hpk.trans (one_free balance)))

theorem one_free_support {A B y p : ℕ} {xs : List (ℕ × ℕ)} (hp : p.Prime)
    (allp : ∀ x ∈ xs, x.1.Prime) (div : p ∣ y+1)
    (balance : A*plusProd (y::xs.map value) = B * (y::xs.map value).prod) :
    p ∣ B ∨ p ∈ xs.map Prod.fst := by
  by_cases h : p ∈ xs.map Prod.fst
  · exact Or.inr h
  · exact Or.inl ((absent_coprime p hp xs allp h).dvd_of_dvd_mul_right (div.trans (one_free balance)))

end TenResidual

end

section

namespace TenSearch

theorem Possible.res_balance {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs) :
    s.A * TenResidual.plusProd (xs.map val) = s.B * (xs.map val).prod := by
  simpa [TenResidual.plusProd,List.map_map, Function.comp_def] using h.balance

theorem Possible.primes_subset {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs) :
    s.A.primeFactors ⊆ (xs.map Prod.fst).toFinset := by
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  have divides := (Nat.dvd_of_mem_primeFactors hp).trans
    (TenResidual.numerator_dvd h.cop h.res_balance)
  apply List.mem_toFinset.mpr
  by_contra absent
  have cop := TenResidual.absent_coprime p pr xs (fun u hu => (h.entries u hu).1) absent
  exact pr.coprime_iff_not_dvd.mp cop divides

theorem Possible.forced_subset {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs) :
    forced s ⊆ (xs.map Prod.fst).toFinset := by
  by_cases even : 2 ∣ s.used
  · simpa [forced, even] using h.primes_subset
  · rw [forced, if_neg even, Finset.insert_subset_iff]
    exact ⟨List.mem_toFinset.mpr (h.binary even), h.primes_subset⟩

theorem Possible.used_coprime {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs) :
    s.A.Coprime s.used := by
  by_contra hbad
  obtain ⟨p,pr,ha,hu⟩ := (Nat.Prime.not_coprime_iff_dvd).mp hbad
  have hp := h.primes_subset (Nat.mem_primeFactors.mpr ⟨pr, ha, h.posA.ne'⟩)
  obtain ⟨v,hv,hp'⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  exact h.unused v hv (hp' ▸ hu)

end TenSearch

end

section

/- Binary valuations for a residual unitary-divisor product. -/
namespace TenComponents

theorem odd_weights {ys : List ℕ} (odd : ∀ y ∈ ys, Odd y) :
    Odd ys.prod ∧ 0 < (ys.map (·+1)).prod ∧
      ys.length ≤ (ys.map (·+1)).prod.factorization 2 := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨ho,hpos,hval⟩ := ih (fun z hz => odd z (List.mem_cons_of_mem _ hz))
    have yo := odd y (by simp)
    have hy : 1 ≤ (y+1).factorization 2 := by
      apply Nat.prime_two.factorization_pos_of_dvd (by omega)
      obtain ⟨s,hs⟩ := yo
      exact ⟨s+1,by omega⟩
    simp only [List.prod_cons,List.map_cons,List.length_cons]
    refine ⟨yo.mul ho,by positivity,?_⟩
    rw [Nat.factorization_mul (by omega) hpos.ne',Finsupp.add_apply]
    omega

theorem odd_tail {ys : List ℕ} {A B : ℕ} (ha : 0<A) (hb : 0<B)
    (odd : ∀ y ∈ ys, Odd y) (bal : A*(ys.map (·+1)).prod=B*ys.prod) :
    ys.length+A.factorization 2 ≤ B.factorization 2 := by
  obtain ⟨ho,hpos,hval⟩ := odd_weights odd
  have vz : ys.prod.factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => ho.not_two_dvd_nat h)
  have eq := congrArg (fun x:ℕ => x.factorization 2) bal
  simp only [Nat.factorization_mul ha.ne' hpos.ne',
    Nat.factorization_mul hb.ne' ho.pos.ne',Finsupp.add_apply,vz,add_zero] at eq
  omega

theorem binary_head {ys : List ℕ} {A B a : ℕ} (ha : 0<A) (hb : 0<B) (ea : 0<a)
    (odd : ∀ y ∈ ys, Odd y)
    (bal : A*((2^a+1)*(ys.map (·+1)).prod)=B*(2^a*ys.prod)) :
    ys.length+A.factorization 2 ≤ a+B.factorization 2 := by
  have eq : (A*(2^a+1))*(ys.map (·+1)).prod=(B*2^a)*ys.prod := by simpa only [mul_assoc] using bal
  have bound := odd_tail (A:=A*(2^a+1)) (B:=B*2^a) (by positivity) (by positivity) odd eq
  have h2 : 2∣2^a := dvd_pow_self _ ea.ne'
  have hz : (2^a+1).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  rw [Nat.factorization_mul ha.ne' (by positivity),Nat.factorization_mul hb.ne' (by positivity),
    Finsupp.add_apply,Finsupp.add_apply,hz,Nat.prime_two.factorization_pow,
    Finsupp.single_eq_same] at bound
  omega

end TenComponents

end

section

namespace TenSearch

theorem Possible.two_pow_dvd {s : St} {xs : List (ℕ×ℕ)} (h : Possible s xs)
    (hu : 2 ∣ s.used) : 2 ^ xs.length ∣ s.B := by
  have odd : ∀ y ∈ xs.map val, Odd y := by
    intro y hy
    obtain ⟨u,hu',rfl⟩ := List.mem_map.mp hy
    have h2 : u.1 ≠ 2 := fun he => h.unused u hu' (he ▸ hu)
    exact ((h.entries u hu').1.odd_of_ne_two h2).pow
  have bal : s.A*((xs.map val).map (·+1)).prod=s.B*(xs.map val).prod := by
    simpa only [List.map_map,Function.comp_def] using h.balance
  have le := TenComponents.odd_tail h.posA h.posB odd bal
  simp only [List.length_map] at le
  exact (Nat.prime_two.pow_dvd_iff_le_factorization h.posB.ne').mpr (by omega)

theorem Possible.binary_head_bound {s : St} {xs : List (ℕ×ℕ)} {a : ℕ}
    (h : Possible s ((2,a)::xs)) : xs.length + s.A.factorization 2 ≤ a + s.B.factorization 2 := by
  have ea := (h.entries (2,a) (by simp)).2.1
  have nodup := h.nodup
  simp only [List.map_cons,List.nodup_cons] at nodup
  have odd : ∀ y ∈ xs.map val, Odd y := by
    intro y hy
    obtain ⟨u,hu',rfl⟩ := List.mem_map.mp hy
    have hn : u.1 ≠ 2 := fun he => nodup.1 (List.mem_map.mpr ⟨u,hu',he⟩)
    exact ((h.entries u (List.mem_cons_of_mem _ hu')).1.odd_of_ne_two hn).pow
  have bal : s.A*((2^a+1)*((xs.map val).map (·+1)).prod)=s.B*(2^a*(xs.map val).prod) := by
    simpa only [List.map_map,Function.comp_def,List.map_cons,List.prod_cons,val] using h.balance
  simpa only [List.length_map] using TenComponents.binary_head h.posA h.posB ea odd bal

end TenSearch

end

section

namespace TenSearch

theorem blocked_sound {k : ℕ} {s : St} {xs : List (ℕ × ℕ)}
    (h : Possible s xs) (len : xs.length = k+1) : blocked (k+1) s = false := by
  have hab : s.A < s.B := by
    cases xs with
    | nil => simp at len
    | cons u us =>
      apply TenResidual.res_lt (y := val u) (ys := us.map val) h.posA _ h.res_balance
      intro z hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      exact pow_pos (h.entries v (List.mem_cons_of_mem _ hv)).1.pos _
  have hcard : (forced s).card ≤ k+1 := by
    calc
      _ ≤ (xs.map Prod.fst).toFinset.card := Finset.card_le_card h.forced_subset
      _ ≤ (xs.map Prod.fst).length := List.toFinset_card_le _
      _ = k+1 := by simpa using len
  have hpow (hu : 2 ∣ s.used) : 2 ^ (k+1) ∣ s.B := len ▸ h.two_pow_dvd hu
  simpa [blocked, Nat.not_le_of_lt hab, h.used_coprime.gcd_eq_one,
    Nat.not_lt_of_ge hcard] using hpow

end TenSearch

end

section

namespace TenSearch

theorem candidate_exp_le {p e hi : ℕ} (hp : p.Prime) (upper : p ^ e ≤ hi) :
    e ≤ hi.log2 := by
  rw [Nat.log2_eq_log_two]
  exact Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le _).trans upper)

theorem candidate_minFac {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    (p ^ e).minFac = p := by
  rw [Nat.pow_minFac he.ne', hp.minFac_eq]

theorem candidate_pow_test {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    (p ^ e).minFac ^ Nat.log (p ^ e).minFac (p ^ e) = p ^ e := by
  rw [candidate_minFac hp he,Nat.log_pow hp.one_lt]

theorem forced_tail_subset {F : Finset ℕ} {p : ℕ} {bs : List ℕ}
    (h : F ⊆ (p :: bs).toFinset) (out : p ∉ F) : F ⊆ bs.toFinset := by
  intro q hq
  have hh : q ∈ p :: bs := List.mem_toFinset.mp (h hq)
  rcases List.mem_cons.mp hh with rfl | ht
  · exact False.elim (out hq)
  · exact List.mem_toFinset.mpr ht

theorem forced_tail_count {F : Finset ℕ} {p : ℕ} {bs : List ℕ}
    (h : F ⊆ (p :: bs).toFinset) (out : p ∉ F) : F.card ≤ bs.length :=
  (Finset.card_le_card (forced_tail_subset h out)).trans (List.toFinset_card_le _)

theorem forced_tail_covers {F : Finset ℕ} {p : ℕ} {bs : List ℕ}
    (h : F ⊆ (p :: bs).toFinset) (out : p ∉ F) (count : bs.length ≤ F.card) :
    ∀ q ∈ bs, q ∈ F := by
  have eq : F = bs.toFinset := Finset.eq_of_subset_of_card_le (forced_tail_subset h out)
    ((List.toFinset_card_le _).trans count)
  intro q hq
  rw [eq]
  exact List.mem_toFinset.mpr hq

end TenSearch

end

section

namespace TenSearch

theorem admissible_of_possible {s : St} {xs : List (ℕ×ℕ)} (h : Possible s xs)
    {p e : ℕ} (mem : (p,e) ∈ xs) : admissible s p (p^e) = true := by
  obtain ⟨hp,he,hbinary⟩ := h.entries (p,e) mem
  have hpow : 2 ≤ p ^ e := by
    calc
      2 ≤ p := hp.two_le
      _ = p^1 := (pow_one p).symm
      _ ≤ p^e := Nat.pow_le_pow_right hp.pos (by omega)
  have hb : p ≠ 2 ∨ 256 ≤ p^e := by
    by_cases h2 : p = 2
    · subst p
      right
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (hbinary rfl)
    · exact Or.inl h2
  simpa [admissible] using And.intro (h.lower (p,e) mem)
    (And.intro hpow (And.intro (h.unused (p,e) mem) hb))

theorem candidateAt_mem {s : St} {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (ad : admissible s p (p^e) = true) : (p,p^e) ∈ candidateAt s (p^e) := by
  simp [candidateAt, candidate_minFac hp he, ad, Nat.log_pow hp.one_lt]

theorem forcedPowers_mem {s : St} {p e hi : ℕ} (hp : p.Prime)
    (ad : admissible s p (p^e) = true) (hhi : p^e ≤ hi) :
    (p,p^e) ∈ forcedPowers s hi p := by
  apply List.mem_filterMap.mpr
  refine ⟨e,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hhi)),?_⟩
  simp [ad,hhi]

theorem enumerate_head {smooth : List ℕ → ℕ → List ℕ} {s : St} {p e hi : ℕ}
    {tail : List (ℕ×ℕ)} (h : Possible s ((p,e)::tail))
    (forced_in : forced s ⊆ (((p,e)::tail).map Prod.fst).toFinset)
    (hhi : p ^ e ≤ hi)
    (one_free : (∀ q ∈ tail.map Prod.fst, q ∈ forced s) →
      p^e+1 ∈ smooth ((forced s ∪ s.B.primeFactors).sort (· ≤ ·)) (hi+1)) :
    (p,p^e) ∈ enumerate smooth (tail.length + 1) hi s := by
  obtain ⟨hp,he,_⟩ := h.entries (p,e) (by simp)
  have ad := admissible_of_possible h (show (p,e) ∈ (p,e)::tail by simp)
  have hit := candidateAt_mem hp he ad
  have fl : ∀ hpf : p ∈ forced s, (p,p^e) ∈ ((forced s).sort (· ≤ ·)).flatMap (forcedPowers s hi) := by
    intro hpf
    exact List.mem_flatMap.mpr ⟨p,by simpa using hpf,forcedPowers_mem hp ad hhi⟩
  have fs : forced s ⊆ (p::tail.map Prod.fst).toFinset := forced_in
  unfold enumerate
  dsimp only
  split
  · rename_i small
    apply fl
    by_contra no
    have ht := forced_tail_count fs no
    simp only [List.length_map] at ht
    omega
  · split
    · rename_i exactSize
      by_cases hpF : p ∈ forced s
      · exact List.mem_append_left _ (fl hpF)
      · apply List.mem_append_right
        apply List.mem_flatMap.mpr
        have hall := forced_tail_covers fs hpF (by simp; omega)
        exact ⟨p^e+1,one_free hall,by simpa using hit⟩
    · apply List.mem_flatMap.mpr
      have lo : s.lo ≤ p^e := h.lower (p,e) (by simp)
      exact ⟨p^e,List.mem_range'_1.mpr ⟨lo,by omega⟩,hit⟩

end TenSearch

end

section

namespace TenSearch

theorem forced_all_prime {s : St} {q : ℕ} (mem : q ∈ forced s) : q.Prime := by
  unfold forced at mem
  split at mem
  · exact (Nat.mem_primeFactors.mp mem).1
  · rcases Finset.mem_insert.mp mem with rfl | mem
    · exact Nat.prime_two
    · exact (Nat.mem_primeFactors.mp mem).1

theorem allforced_smooth_successor {s : St} {p e hi : ℕ} {tail : List (ℕ × ℕ)}
    (h : Possible s ((p,e)::tail)) (hhi : p^e ≤ hi)
    (all : ∀ q ∈ tail.map Prod.fst, q ∈ forced s) :
    p^e+1 ∈ USmooth.products ((forced s ∪ s.B.primeFactors).sort (· ≤ ·)) (hi+1) := by
  apply USmooth.mem_products (by omega) (by omega)
  · intro q mem
    have hq : q ∈ forced s ∪ s.B.primeFactors := by simpa using mem
    rcases Finset.mem_union.mp hq with hf | hb
    · exact forced_all_prime hf
    · exact (Nat.mem_primeFactors.mp hb).1
  · intro q prime dvd
    have allp (x : ℕ × ℕ) (hx : x ∈ tail) : x.1.Prime :=
      (h.entries x (List.mem_cons_of_mem _ hx)).1
    have bal : s.A * TenResidual.plusProd (p^e :: tail.map TenResidual.value) =
        s.B * (p^e :: tail.map TenResidual.value).prod := by
      have heq : (val : ℕ × ℕ → ℕ) = TenResidual.value := rfl
      simpa [TenResidual.plusProd, heq, Function.comp_def, TenResidual.value] using h.balance
    have hd := TenResidual.one_free_support prime allp dvd bal
    have hf : q ∈ forced s ∪ s.B.primeFactors := by
      rcases hd with hB | ht
      · exact Finset.mem_union_right _ (prime.mem_primeFactors hB h.posB.ne')
      · exact Finset.mem_union_left _ (all q ht)
    simpa using hf

theorem enumerate_cover {s : St} {p e hi k : ℕ} {tail : List (ℕ×ℕ)}
    (h : Possible s ((p,e)::tail)) (hlen : tail.length = k) (hhi : p^e ≤ hi) :
    (p,p^e) ∈ enumerate USmooth.products (k+1) hi s := by
  subst k
  exact enumerate_head h h.forced_subset hhi (allforced_smooth_successor h hhi)

end TenSearch

end

section

/- Soundness of the terminal and nonterminal search branches. -/

namespace TenSearch

theorem run_sound_of_bounds
    (last : ∀ {s p e}, Possible s [(p,e)] → (p,p^e) ∈ candidateAt s (s.A/(s.B-s.A)))
    (upper_sound : ∀ {s p e hi xs}, Possible s ((p,e)::xs) →
       upperOK (xs.length+1) hi s = true → p^e ≤ hi)
    {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs) (hr : run xs.length s = true) : False := by
  apply run_excludes blocked_sound ?_ h hr
  intro k s p e xs hyp hlen _hblock hg
  subst k
  cases xs with
  | nil => simpa [choices] using last hyp
  | cons u us =>
    have hk : (u::us).length + 1 ≠ 1 := by simp
    have good : upperOK ((u::us).length+1) (upper ((u::us).length+1) s) s = true := by
      simp only [guard, Bool.or_eq_true, beq_iff_eq] at hg
      exact hg.resolve_left hk
    simpa only [choices,if_neg hk] using enumerate_cover hyp rfl (upper_sound hyp good)

end TenSearch

end

section

namespace TenSearch

theorem floorVal_le {p e f lo : ℕ} (pr : p.Prime) (he : e ≤ f) (hv : lo ≤ p^f) :
    floorVal p e lo ≤ p^f :=
  Nat.pow_le_pow_right pr.pos (max_le he (Nat.clog_le_of_le_pow hv))

theorem align_floors {req xs : List (ℕ × ℕ)} {free lo : ℕ}
    (unique : (req.map Prod.fst).Nodup)
    (witness : ∀ u ∈ req, ∃ f, (u.1,f) ∈ xs ∧ u.2 ≤ f)
    (low : ∀ u ∈ xs, lo ≤ val u) (pr : ∀ u ∈ xs, u.1.Prime)
    (size : xs.length = req.length + free) :
    ∃ ys, xs.Perm ys ∧ List.Forall₂ (· ≤ ·) (upperVals req free lo) (ys.map val) := by
  induction req generalizing xs with
  | nil =>
    refine ⟨xs, .refl _, ?_⟩
    simp only [List.length_nil, zero_add] at size
    simp only [upperVals, List.map_nil, List.nil_append, ← size]
    clear pr witness unique size
    induction xs with
    | nil => exact .nil
    | cons a xs ih => exact .cons (low a (by simp)) (ih fun v hv => low v (by simp [hv]))
  | cons a req ih =>
    obtain ⟨p,e⟩ := a
    obtain ⟨f, hf, hef⟩ := witness (p,e) (by simp)
    have nod := List.nodup_cons.mp unique
    have other (v : ℕ × ℕ) (hv : v ∈ req) : v.1 ≠ p := by
      intro eq
      exact nod.1 (List.mem_map.mpr ⟨v,hv,eq⟩)
    have hw (u : ℕ × ℕ) (hu : u ∈ req) : ∃ g, (u.1,g) ∈ xs.erase (p,f) ∧ u.2 ≤ g := by
      obtain ⟨g,hg,hle⟩ := witness u (List.mem_cons_of_mem _ hu)
      have hne : (u.1,g) ≠ (p,f) := fun eq => other u hu (congrArg Prod.fst eq)
      exact ⟨g,(List.mem_erase_of_ne hne).mpr hg,hle⟩
    have hsize : (xs.erase (p,f)).length = req.length + free := by
      rw [List.length_erase_of_mem hf]
      simp only [List.length_cons] at size
      omega
    obtain ⟨ys,perm,rel⟩ := ih nod.2 hw (fun u hu => low u (List.mem_of_mem_erase hu))
      (fun u hu => pr u (List.mem_of_mem_erase hu)) hsize
    refine ⟨(p,f)::ys, (List.perm_cons_erase hf).trans (perm.cons _), ?_⟩
    exact .cons (floorVal_le (p := p) (e := e) (f := f) (pr (p,f) hf) hef (low (p,f) hf)) rel

theorem forced_floor_upper {A B : ℕ} {req xs : List (ℕ × ℕ)} {free lo : ℕ}
    (unique : (req.map Prod.fst).Nodup)
    (witness : ∀ u ∈ req, ∃ f, (u.1,f) ∈ xs ∧ u.2 ≤ f)
    (low : ∀ u ∈ xs, lo ≤ val u) (pr : ∀ u ∈ xs, u.1.Prime)
    (size : xs.length = req.length + free)
    (balance : A * TenResidual.plusProd (xs.map val) = B * (xs.map val).prod) :
    B * (upperVals req free lo).prod ≤ A * TenResidual.plusProd (upperVals req free lo) := by
  obtain ⟨ys,perm,rel⟩ := align_floors unique witness low pr size
  have vp := perm.map val
  have pp := (vp.map (·+1)).prod_eq
  have bal : A * TenResidual.plusProd (ys.map val) = B * (ys.map val).prod := by
    simpa only [TenResidual.plusProd, ← vp.prod_eq, ← pp] using balance
  apply TenResidual.lower_bounds rel _ bal
  intro z hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  exact pow_pos (pr v (perm.mem_iff.mpr hv)).pos _

theorem Possible.req_witness {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs)
    {p : ℕ} (mem : p ∈ forced s) :
    ∃ f, (p,f) ∈ xs ∧ max (if p=2 then 8 else 1) (s.A.factorization p) ≤ f := by
  have src : p ∈ s.A.primeFactors ∨ p = 2 ∧ ¬2 ∣ s.used := by
    unfold forced at mem
    split at mem
    · exact Or.inl mem
    · rcases Finset.mem_insert.mp mem with eq | hd
      · exact Or.inr ⟨eq,by assumption⟩
      · exact Or.inl hd
  rcases src with ha | ⟨rfl,hu⟩
  · obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp ha
    have bal : s.A * TenResidual.plusProd (xs.map TenResidual.value) = s.B *
        (xs.map TenResidual.value).prod := by
      change s.A * TenResidual.plusProd (xs.map val) = s.B * (xs.map val).prod
      simpa only [TenResidual.plusProd, List.map_map, Function.comp_def] using h.balance
    have hv := pr.factorization_pos_of_dvd h.posA.ne' hd
    have d := (Nat.ordProj_dvd s.A p).trans (TenResidual.numerator_dvd h.cop bal)
    obtain ⟨f,hf,hle⟩ := TenResidual.forced_exponent pr hv xs (fun v hmem => (h.entries v hmem).1) h.nodup d
    have ent := (h.entries (p,f) hf).2
    refine ⟨f,hf,max_le ?_ hle⟩
    split
    · exact ent.2 (by assumption)
    · exact ent.1
  · obtain ⟨v,hv,hp⟩ := List.mem_map.mp (h.binary hu)
    obtain ⟨p,f⟩ := v
    change p = 2 at hp
    subst p
    by_cases ha : 2 ∣ s.A
    · have bal : s.A * TenResidual.plusProd (xs.map TenResidual.value) = s.B *
          (xs.map TenResidual.value).prod := by
        change s.A * TenResidual.plusProd (xs.map val) = s.B * (xs.map val).prod
        simpa only [TenResidual.plusProd, List.map_map, Function.comp_def] using h.balance
      have hpos := Nat.prime_two.factorization_pos_of_dvd h.posA.ne' ha
      have d := (Nat.ordProj_dvd s.A 2).trans (TenResidual.numerator_dvd h.cop bal)
      obtain ⟨g,hg,hle⟩ := TenResidual.forced_exponent Nat.prime_two hpos xs (fun v hm => (h.entries v hm).1) h.nodup d
      exact ⟨g,hg,max_le (by simpa using (h.entries _ hg).2.2 rfl) hle⟩
    · exact ⟨f,hv,by simpa [Nat.factorization_eq_zero_of_not_dvd ha] using (h.entries _ hv).2.2 rfl⟩

end TenSearch

namespace TenSearch

theorem Possible.bound_allows {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs)
    {lo : ℕ} (hlo : ∀ u ∈ xs, lo ≤ val u) :
    boundAllows (req s) (xs.length - (req s).length) lo s = true := by
  have hsub : forced s ⊆ (xs.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨f,mem,_⟩ := h.req_witness hp
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(p,f),mem,rfl⟩)
  have hlen : (req s).length ≤ xs.length := by
    simpa [req] using (Finset.card_le_card hsub).trans (List.toFinset_card_le (xs.map Prod.fst))
  have hnod : ((req s).map Prod.fst).Nodup := by
    simpa [req, List.map_map, Function.comp_def] using (forced s).sort_nodup (· ≤ ·)
  have hw (u : ℕ × ℕ) (hu : u ∈ req s) : ∃ f, (u.1,f) ∈ xs ∧ u.2 ≤ f := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
    exact h.req_witness ((forced s).mem_sort (· ≤ ·) |>.mp hp)
  have bal : s.A*TenResidual.plusProd (xs.map val) = s.B*(xs.map val).prod := by
    simpa only [TenResidual.plusProd,List.map_map,Function.comp_def] using h.balance
  exact decide_eq_true (forced_floor_upper hnod hw hlo (fun u hu => (h.entries _ hu).1) (by omega) bal)

theorem Possible.upperOK_le {s : St} {xs : List (ℕ × ℕ)} {p e hi : ℕ}
    (h : Possible s ((p,e)::xs)) (guard : upperOK (xs.length+1) hi s = true) : p^e ≤ hi := by
  by_contra! above
  have hl : ∀ u ∈ (p,e)::xs, hi+1 ≤ val u := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact above
    · have h' := (List.pairwise_cons.mp h.sorted).1 u hu
      change p^e < val u at h'
      omega
  have positive := h.bound_allows hl
  simp only [List.length_cons] at positive
  simp [upperOK, positive] at guard

end TenSearch

end

section

namespace TenSearch

theorem terminal_mem {s : St} {p e : ℕ} (h : Possible s [(p,e)]) :
    (p,p^e) ∈ candidateAt s (s.A/(s.B-s.A)) := by
  have m : (p,e) ∈ [(p,e)] := by simp
  obtain ⟨hp,he,_⟩ := h.entries (p,e) m
  have balance : s.A*(p^e+1) = s.B*(p^e) := by simpa [val] using h.balance
  have lt : s.A < s.B := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_right (p^e) hle
    rw [Nat.mul_add, Nat.mul_one] at balance
    have hpos := h.posA
    omega
  have div := (TenResidual.singleton_exact lt balance).2
  rw [← div]
  exact candidateAt_mem hp he (admissible_of_possible h m)

end TenSearch

end

section

/- Exhaustiveness of the recursive search on any list of prime-power components. -/

namespace TenSearch

theorem run_sound {s : St} {xs : List (ℕ × ℕ)}
    (h : Possible s xs) (hr : run xs.length s = true) : False :=
  run_sound_of_bounds terminal_mem Possible.upperOK_le h hr

end TenSearch

end

section

/- A certificate that skips selected children forces any genuine candidate along one of them. -/

namespace TenSearch

theorem live_choice {s : St} {p e : ℕ} {xs : List (ℕ × ℕ)} (h : Possible s ((p,e)::xs))
    (hg : guard (xs.length+1) s = true) : (p,p^e) ∈ choices (xs.length+1) s := by
  cases xs with
  | nil => simpa [choices] using terminal_mem h
  | cons u us =>
    have hk : (u::us).length + 1 ≠ 1 := by simp
    have good : upperOK ((u::us).length+1) (upper ((u::us).length+1) s) s = true := by
      simp only [guard, Bool.or_eq_true, beq_iff_eq] at hg
      exact hg.resolve_left hk
    simpa only [choices,if_neg hk] using enumerate_cover h rfl (h.upperOK_le good)

namespace Numerics

theorem remaining_eq (c : Numerics) (hc : c.Valid) (k : ℕ) (s : St) (heavy : List (ℕ × ℕ)) :
    c.runRemaining k s heavy =
      (TenSearch.blocked (k+1) s || (guard (k+1) s && (choices (k+1) s).all
        fun py => if py ∈ heavy then true else c.run k (next s py.1 py.2))) := by
  simp only [runRemaining, blocked_eq hc, candidateAt_eq hc, enumerate_eq hc, req_eq hc]
  by_cases h : k = 0
  · subst k
    simp [guard,choices]
  · have hn : k+1 ≠ 1 := by omega
    have hb : (k+1 == 1) = false := beq_eq_false_iff_ne.mpr hn
    simp only [h, if_false, guard, hb, hn, Bool.false_or, choices]
    rfl

theorem remaining_mem (c : Numerics) (hc : c.Valid) {s : St} {p e : ℕ}
    {xs : List (ℕ × ℕ)} {heavy : List (ℕ × ℕ)} (h : Possible s ((p,e)::xs))
    (cert : c.runRemaining xs.length s heavy = true) : (p,p^e) ∈ heavy := by
  rw [remaining_eq c hc, blocked_sound h rfl] at cert
  simp only [Bool.false_or,Bool.and_eq_true,List.all_eq_true] at cert
  have hit := cert.2 (p,p^e) (live_choice h cert.1)
  by_contra absent
  simp only [absent,if_false, run_eq hc] at hit
  exact run_sound (possible_next h) hit

end Numerics

end TenSearch

end

section

/- A residual obstruction modulo three for a sorted unitary-divisor product. -/

namespace TenSearch

theorem Possible.mod_three_entries {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs)
    (hu : 3 ∣ s.used) (hb : ¬ 3 ∣ s.B) : ∀ u ∈ xs, val u % 3 = 1 := by
  have prime : Nat.Prime 3 := by decide
  have absent : 3 ∉ xs.map Prod.fst := by
    intro hm
    obtain ⟨u,hm,eq⟩ := List.mem_map.mp hm
    exact h.unused u hm (eq ▸ hu)
  have np : ¬ 3 ∣ (xs.map val).prod :=
    prime.coprime_iff_not_dvd.mp (TenResidual.absent_coprime 3 prime xs
      (fun u hm => (h.entries u hm).1) absent)
  have nq : ¬ 3 ∣ (xs.map (fun u => val u + 1)).prod := by
    intro hd
    have hp := hd.trans (dvd_mul_left _ s.A)
    rw [h.balance] at hp
    exact (prime.dvd_mul.mp hp).elim hb np
  intro u hm
  have hv : ¬ 3 ∣ val u := fun hd => np (hd.trans (List.dvd_prod (List.mem_map.mpr ⟨u,hm,rfl⟩)))
  have hs : ¬ 3 ∣ val u + 1 := fun hd => nq (hd.trans (List.dvd_prod (List.mem_map.mpr ⟨u,hm,rfl⟩)))
  omega

private theorem prod_mod_three {ys : List ℕ} (hs : ∀ y ∈ ys, y % 3 = 1) :
    ys.prod ≡ 1 [MOD 3] ∧ (ys.map (·+1)).prod ≡ 2^ys.length [MOD 3] := by
  induction ys with
  | nil => exact ⟨by decide, by decide⟩
  | cons u ys ih =>
    obtain ⟨hp, hq⟩ := ih fun y hy => hs y (List.mem_cons_of_mem _ hy)
    have hu : u ≡ 1 [MOD 3] := hs u (by simp)
    have hv : u+1 ≡ 2 [MOD 3] := hu.add_right 1
    constructor
    · simpa using hu.mul hp
    · simpa [pow_succ, Nat.mul_comm] using hv.mul hq

theorem Possible.mod_three {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs)
    (hu : 3 ∣ s.used) (hb : ¬ 3 ∣ s.B) : (s.A * 2^xs.length) % 3 = s.B % 3 := by
  have hm : ∀ y ∈ xs.map val, y % 3 = 1 := by
    intro y hy
    obtain ⟨u,hu',rfl⟩ := List.mem_map.mp hy
    exact h.mod_three_entries hu hb u hu'
  obtain ⟨hp,hq⟩ := prod_mod_three hm
  simp only [List.length_map] at hq
  have hbal : s.A * ((xs.map val).map (·+1)).prod = s.B * (xs.map val).prod := h.res_balance
  exact (hq.mul_left s.A).symm.trans (hbal ▸ (by simpa using hp.mul_left s.B))

def modThreeBlocked (k : ℕ) (s : St) : Bool :=
  3 ∣ s.used && !(3 ∣ s.B) && (s.A * 2^k) % 3 != s.B % 3

theorem Possible.modThreeBlocked_eq_false {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs) :
    modThreeBlocked xs.length s = false := by
  by_cases hu : 3 ∣ s.used <;> by_cases hb : 3 ∣ s.B <;>
    simp [modThreeBlocked,hu,hb,h.mod_three] at *

end TenSearch

end

section

namespace TenSearch.Numerics

def run3 (c : Numerics) : ℕ → St → Bool
  | 0,s => s.A != s.B
  | k+1,s => modThreeBlocked (k+1) s || oneLevel c k s (fun py => run3 c k (next s py.1 py.2))

def remaining3 (c : Numerics) (k : ℕ) (s : St) (heavy : List (ℕ × ℕ)) : Bool :=
  modThreeBlocked (k+1) s || oneLevel c k s
    (fun py => if py ∈ heavy then true else run3 c k (next s py.1 py.2))

theorem oneLevel_eq {c : Numerics} (hc : c.Valid) (k : ℕ) (s : St) (visit : (ℕ × ℕ) → Bool) :
    oneLevel c k s visit =
     (TenSearch.blocked (k+1) s || (guard (k+1) s && (choices (k+1) s).all visit)) := by
  simp only [oneLevel, blocked_eq hc, candidateAt_eq hc, enumerate_eq hc, req_eq hc]
  by_cases h : k = 0
  · subst k
    simp [guard,choices]
  · have hn : k+1 ≠ 1 := by omega
    have hb : (k+1 == 1) = false := beq_eq_false_iff_ne.mpr hn
    simp only [h, if_false, guard, hb, hn, Bool.false_or, choices]
    rfl

private theorem oneLevel_visit {c : Numerics} (hc : c.Valid) {s : St} {p e : ℕ}
    {xs : List (ℕ × ℕ)} {visit : (ℕ × ℕ) → Bool} (h : Possible s ((p,e)::xs))
    (cert : oneLevel c xs.length s visit = true) : visit (p,p^e) = true := by
  rw [oneLevel_eq hc, blocked_sound h rfl] at cert
  simp only [Bool.false_or,Bool.and_eq_true,List.all_eq_true] at cert
  exact cert.2 _ (live_choice h cert.1)

theorem run3_sound {c : Numerics} (hc : c.Valid) {s : St} {xs : List (ℕ × ℕ)}
    (h : Possible s xs) (cert : c.run3 xs.length s = true) : False := by
  induction xs generalizing s with
  | nil =>
    have a : s.A = s.B := by simpa using h.balance
    simpa [run3,a] using cert
  | cons row xs ih =>
    obtain ⟨p,e⟩ := row
    have hg := h.modThreeBlocked_eq_false
    change modThreeBlocked (xs.length+1) s = false at hg
    simp only [List.length_cons, run3, hg, Bool.false_or] at cert
    exact ih (possible_next h) (oneLevel_visit hc h cert)

theorem masked_mem3 (c : Numerics) (hc : c.Valid) {s : St} {p e : ℕ}
    {xs : List (ℕ × ℕ)} {heavy : List (ℕ × ℕ)} (h : Possible s ((p,e)::xs))
    (cert : c.remaining3 xs.length s heavy = true) : (p,p^e) ∈ heavy := by
  have hg := h.modThreeBlocked_eq_false
  change modThreeBlocked (xs.length+1) s = false at hg
  simp only [remaining3, hg, Bool.false_or] at cert
  have hit := oneLevel_visit hc h cert
  by_contra absent
  simp only [absent,if_false] at hit
  exact run3_sound hc (possible_next h) hit

theorem split3 (c : Numerics) {k : ℕ} {s : St} {heavy : List (ℕ × ℕ)}
    (cheap : c.remaining3 k s heavy = true)
    (large : ∀ py ∈ heavy, c.run3 k (next s py.1 py.2) = true) :
    c.run3 (k+1) s = true := by
  have eq (py : ℕ × ℕ) :
      (if py ∈ heavy then true else c.run3 k (next s py.1 py.2)) =
      c.run3 k (next s py.1 py.2) := by
    by_cases h : py ∈ heavy
    · simp [h, large py h]
    · simp [h]
  simpa only [remaining3, eq, run3] using cheap


theorem remaining3_split (c : Numerics) {k : ℕ} {s : St}
    {keep heavy : List (ℕ × ℕ)}
    (cheap : c.remaining3 k s (keep ++ heavy) = true)
    (large : ∀ py ∈ heavy, c.run3 k (next s py.1 py.2) = true) :
    c.remaining3 k s keep = true := by
  have eq (py : ℕ × ℕ) :
      (if py ∈ keep ++ heavy then true else c.run3 k (next s py.1 py.2)) =
      (if py ∈ keep then true else c.run3 k (next s py.1 py.2)) := by
    by_cases hk : py ∈ keep
    · simp [hk]
    · by_cases hh : py ∈ heavy
      · simp [hk,hh,large py hh]
      · simp [hk,hh]
  simpa only [remaining3, eq] using cheap

end TenSearch.Numerics

end

section

namespace TenSearch.Numerics

def stride (s : St) : ℕ := if 3 ∣ s.used ∧ ¬3 ∣ s.B then 6 else 2

private theorem coprime_residual_values (used : ℕ) (xs : List (ℕ × ℕ))
    (unused : ∀ u ∈ xs, u.1.Prime ∧ ¬ u.1 ∣ used) :
    used.Coprime (xs.map val).prod := by
  induction xs with
  | nil => simp
  | cons u xs ih =>
    obtain ⟨hp,hd⟩ := unused u List.mem_cons_self
    have cop := (hp.coprime_iff_not_dvd.mpr hd).symm
    exact (cop.pow_right u.2).mul_right (ih fun v hv => unused v (List.mem_cons_of_mem _ hv))

theorem successor_budget {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs)
    {u : ℕ × ℕ} (hu : u ∈ xs) : s.used.gcd (val u+1) ∣ s.B := by
  have cg := coprime_residual_values s.used xs (fun u hu => ⟨(h.entries u hu).1, h.unused u hu⟩)
  have d1 : val u+1 ∣ (xs.map (fun v => val v + 1)).prod := List.dvd_prod (List.mem_map.mpr ⟨u,hu,rfl⟩)
  have d2 := (Nat.gcd_dvd_right s.used (val u+1)).trans (d1.trans (dvd_mul_left _ s.A))
  rw [h.balance] at d2
  exact (cg.of_dvd_left (Nat.gcd_dvd_left ..)).dvd_of_dvd_mul_right d2

def dense4 (c : Numerics) (hi : ℕ) (s : St) : List (ℕ × ℕ) :=
  let t := stride s
  forcedPowers s hi 2 ++
    (List.range' (s.lo/t) (hi/t+1-s.lo/t)).flatMap (fun j =>
      let y := t*j+1
      if y ≤ hi ∧ s.used.gcd y = 1 ∧ s.used.gcd (y+1) ∣ s.B then c.candidateAt s y else [])

theorem dense4_head {c : Numerics} (hc : c.Valid) {s : St} {p e hi : ℕ}
    {xs : List (ℕ × ℕ)} (h : Possible s ((p,e)::xs)) (hh : p^e ≤ hi) :
    (p,p^e) ∈ c.dense4 hi s := by
  have hem : (p,e) ∈ (p,e)::xs := List.mem_cons_self
  have hp := (h.entries _ hem).1
  have ep := (h.entries _ hem).2.1
  have ad := admissible_of_possible h hem
  unfold dense4
  by_cases pt : p = 2
  · subst p
    exact List.mem_append_left _ (forcedPowers_mem hp ad hh)
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  have odd : Odd (p^e) := (hp.odd_of_ne_two pt).pow
  have mod2 : p^e % 2 = 1 := Nat.odd_iff.mp odd
  have md : p^e % stride s = 1 := by
    unfold stride
    split
    · rename_i hs
      have md3 := h.mod_three_entries hs.1 hs.2 _ hem
      change p^e % 3 = 1 at md3
      omega
    · exact mod2
  have eqy : stride s*(p^e / stride s) + 1 = p^e := by
    have eq := Nat.mod_add_div (p^e) (stride s)
    omega
  refine ⟨p^e / stride s,List.mem_range'_1.mpr ⟨?_,?_⟩,?_⟩
  · exact Nat.div_le_div_right (h.lower (p,e) hem)
  · have hlow : s.lo / stride s ≤ p^e / stride s := Nat.div_le_div_right (h.lower (p,e) hem)
    have hup : p^e / stride s ≤ hi / stride s := Nat.div_le_div_right hh
    omega
  · have db : s.used.gcd (p^e+1) ∣ s.B := successor_budget h hem
    have c0 : s.used.gcd (p^e) = 1 := ((hp.coprime_iff_not_dvd.mpr (h.unused _ hem)).symm.pow_right e)
    simp only [eqy,hh,db,c0,and_self,if_true,candidateAt_eq hc]
    exact candidateAt_mem hp ep ad

def oneLevel4 (c : Numerics) (k : ℕ) (s : St) (visit : (ℕ × ℕ) → Bool) : Bool :=
  let f := c.forcedList s
  modThreeBlocked (k+1) s || blocked f (k+1) s ||
   (if k = 0 then (c.candidateAt s (s.A/(s.B-s.A))).all visit
    else
      let r := c.req f s
      let hi := upper r (k+1) s
      !boundAllows r (k+1-r.length) (hi+1) s &&
       (if hi < s.lo then true
        else if f.length+1 < k+1 then (c.dense4 hi s).all visit
        else (c.enumerate f (k+1) hi s).all visit))

theorem oneLevel4_visit {c : Numerics} (hc : c.Valid) {s : St} {p e : ℕ}
    {xs : List (ℕ × ℕ)} {visit : (ℕ × ℕ) → Bool} (h : Possible s ((p,e)::xs))
    (cert : oneLevel4 c xs.length s visit = true) : visit (p,p^e) = true := by
  have hb := h.modThreeBlocked_eq_false
  change modThreeBlocked (xs.length+1) s = false at hb
  simp only [oneLevel4,hb,blocked_eq hc,blocked_sound h rfl,Bool.false_or,req_eq hc] at cert
  by_cases hz : xs.length = 0
  · rw [if_pos hz, candidateAt_eq hc, List.all_eq_true] at cert
    obtain rfl : xs=[] := List.length_eq_zero_iff.mp hz
    exact cert _ (terminal_mem h)
  rw [if_neg hz,Bool.and_eq_true] at cert
  have upperGuard : upperOK (xs.length+1) (TenSearch.upper (xs.length+1) s) s = true := cert.1
  have hhi := h.upperOK_le upperGuard
  have hlo := h.lower (p,e) List.mem_cons_self
  change s.lo ≤ p^e at hlo
  have nh : ¬ upper (TenSearch.req s) (xs.length+1) s < s.lo :=
    Nat.not_lt_of_ge (hlo.trans hhi)
  have rests := cert.2
  rw [if_neg nh] at rests
  split at rests
  · exact (List.all_eq_true.mp rests) _ (dense4_head hc h hhi)
  · rw [enumerate_eq hc] at rests
    exact (List.all_eq_true.mp rests) _ (enumerate_cover h rfl hhi)

def run4 (c : Numerics) : ℕ → St → Bool
  | 0,s => s.A != s.B
  | k+1,s => oneLevel4 c k s (fun py => run4 c k (next s py.1 py.2))

def remaining4 (c : Numerics) (k : ℕ) (s : St) (heavy : List (ℕ × ℕ)) : Bool :=
  oneLevel4 c k s (fun py => if py ∈ heavy then true else run4 c k (next s py.1 py.2))

theorem run4_sound {c : Numerics} (hc : c.Valid) {s : St} {xs : List (ℕ × ℕ)}
    (h : Possible s xs) (cert : c.run4 xs.length s = true) : False := by
  induction xs generalizing s with
  | nil => simpa [run4,show s.A=s.B by simpa using h.balance] using cert
  | cons row xs ih =>
    obtain ⟨p,e⟩ := row
    exact ih (possible_next h) (oneLevel4_visit hc h cert)

theorem masked_mem4 (c : Numerics) (hc : c.Valid) {s : St} {p e : ℕ}
    {xs : List (ℕ × ℕ)} {heavy : List (ℕ × ℕ)} (h : Possible s ((p,e)::xs))
    (cert : c.remaining4 xs.length s heavy = true) : (p,p^e) ∈ heavy := by
  have hit := oneLevel4_visit hc h cert
  by_contra absent
  simp only [absent,if_false] at hit
  exact run4_sound hc (possible_next h) hit

theorem split4 (c : Numerics) {k : ℕ} {s : St} {heavy : List (ℕ × ℕ)}
    (cheap : c.remaining4 k s heavy = true)
    (large : ∀ py ∈ heavy, c.run4 k (next s py.1 py.2) = true) :
    c.run4 (k+1) s = true := by
  have eq (py : ℕ × ℕ) :
      (if py ∈ heavy then true else c.run4 k (next s py.1 py.2)) =
      c.run4 k (next s py.1 py.2) := by
    by_cases h : py ∈ heavy
    · simp [h, large py h]
    · simp [h]
  simpa only [remaining4, eq, run4] using cheap


theorem remaining4_split (c : Numerics) {k : ℕ} {s : St}
    {keep heavy : List (ℕ × ℕ)}
    (cheap : c.remaining4 k s (keep ++ heavy) = true)
    (large : ∀ py ∈ heavy, c.run4 k (next s py.1 py.2) = true) :
    c.remaining4 k s keep = true := by
  have eq (py : ℕ × ℕ) :
      (if py ∈ keep ++ heavy then true else c.run4 k (next s py.1 py.2)) =
      (if py ∈ keep then true else c.run4 k (next s py.1 py.2)) := by
    by_cases hk : py ∈ keep
    · simp [hk]
    · by_cases hh : py ∈ heavy
      · simp [hk,hh,large py hh]
      · simp [hk,hh]
  simpa only [remaining4, eq] using cheap


end TenSearch.Numerics

end

section

namespace TenSearch.Dense

/-- A surviving row must satisfy the residual divisibility budget.
The table has already removed all integers which are not prime powers. -/
def viableRows (s : St) (hi : Nat) : List (Nat × Nat) :=
  (interval s hi).filter (fun py => s.used.gcd (py.2+1) ∣ s.B)

theorem viableRows_head {s : St} {p e hi : ℕ} {xs : List (ℕ × ℕ)}
    (h : Possible s ((p,e)::xs)) (hh : p^e ≤ hi) : (p,p^e) ∈ viableRows s hi := by
  have hem : (p,e) ∈ (p,e)::xs := List.mem_cons_self
  have hp := (h.entries _ hem).1
  have ep := (h.entries _ hem).2.1
  have ad := admissible_of_possible h hem
  have lo : s.lo ≤ p^e := h.lower (p,e) hem
  apply List.mem_filter.mpr
  refine ⟨interval_mem.mpr (List.mem_flatMap.mpr ⟨p^e,List.mem_range'_1.mpr ⟨lo,by omega⟩,?_⟩),?_⟩
  · rw [packedCandidate_eq]
    exact candidateAt_mem hp ep ad
  · exact decide_eq_true (Numerics.successor_budget h hem)

end TenSearch.Dense

end

section

/- Necessary coprimality and residue conditions before factoring a smooth successor. -/

namespace TenSearch.Numerics

def freeTest (s : St) (z : ℕ) : Bool :=
  decide (s.lo < z ∧ 2 ∣ z ∧
    (¬3 ∣ s.used ∨ 3 ∣ s.B ∨ (z-1)%3 = 1) ∧
    s.used.gcd (z-1) = 1 ∧ s.used.gcd z ∣ s.B)

def freeRows (c : Numerics) (s : St) (zs : List ℕ) : List (ℕ × ℕ) :=
  zs.flatMap (fun z => if freeTest s z then c.candidateAt s (z-1) else [])

theorem freeTest_true {s : St} {p e : ℕ} {xs : List (ℕ × ℕ)}
    (h : Possible s ((p,e)::xs)) (hf : p ∉ forced s) : freeTest s (p^e+1) = true := by
  have mem : (p,e) ∈ (p,e)::xs := List.mem_cons_self
  have hp := (h.entries _ mem).1
  have pp : p ≠ 2 := by
    intro eq
    subst p
    by_cases hd : 2 ∣ s.used
    · exact h.unused _ mem hd
    · exact hf (by simp [forced,hd])
  have odd := (hp.odd_of_ne_two pp).pow (n:=e)
  have m2 := Nat.odd_iff.mp odd
  change p^e % 2 = 1 at m2
  have cd : s.used.gcd (p^e) = 1 := ((hp.coprime_iff_not_dvd.mpr (h.unused _ mem)).symm.pow_right e)
  have db : s.used.gcd (p^e+1) ∣ s.B := successor_budget h mem
  have m3 : ¬3 ∣ s.used ∨ 3 ∣ s.B ∨ p^e%3=1 := by
    by_cases hu : 3 ∣ s.used
    · by_cases hb : 3 ∣ s.B
      · exact Or.inr (Or.inl hb)
      · exact Or.inr (Or.inr (h.mod_three_entries hu hb _ mem))
    · exact Or.inl hu
  have hv := h.lower _ mem
  change s.lo ≤ p^e at hv
  simp only [freeTest, Nat.add_sub_cancel,decide_eq_true_eq]
  exact ⟨by omega,by omega,m3,cd,db⟩

theorem fixedOrFree_head {c : Numerics} (hc : c.Valid) {s : St} {p e hi : ℕ}
    {xs : List (ℕ × ℕ)} {zs : List ℕ} (h : Possible s ((p,e)::xs)) (bound : p^e ≤ hi)
    (cover : p ∉ forced s → p^e+1 ∈ zs) :
    (p,p^e) ∈ ((c.forcedList s).flatMap (forcedPowers s hi)) ++ c.freeRows s zs := by
  have mem : (p,e) ∈ (p,e)::xs := List.mem_cons_self
  have hm := h.entries _ mem
  have ad := admissible_of_possible h mem
  by_cases hf : p ∈ forced s
  · apply List.mem_append_left _ (List.mem_flatMap.mpr ?_)
    refine ⟨p,?_,forcedPowers_mem hm.1 ad bound⟩
    simpa only [forcedList_eq hc,Finset.mem_sort] using hf
  · apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨p^e+1,cover hf,by
      simp only [freeTest_true h hf,if_true,Nat.add_sub_cancel,candidateAt_eq hc]
      exact candidateAt_mem hm.1 hm.2.1 ad⟩

end TenSearch.Numerics

end

section

namespace USmooth
def capped : List (ℕ × ℕ) → ℕ → List ℕ
  | [], _ => [1]
  | (p, m) :: ps, b => (List.range (min m (Nat.log p b) + 1)).flatMap fun e =>
      let a := p^e
      (capped ps (b/a)).map (a * ·)

def capacity (ps : List (ℕ × ℕ)) : ℕ := (ps.map fun x => x.1^x.2).prod

theorem mem_capped {ps : List (ℕ × ℕ)} {b z : ℕ} (hz : 0 < z) (hb : z ≤ b)
    (hp : ∀ w ∈ ps, Nat.Prime w.1) (hs : z ∣ capacity ps) :
    z ∈ capped ps b := by
  induction ps generalizing b z with
  | nil =>
    have he : z = 1 := Nat.dvd_one.mp (by simpa [capacity] using hs)
    simp [he, capped]
  | cons w ps ih =>
    rcases w with ⟨p,m⟩
    have hprime : p.Prime := hp (p,m) (by simp)
    change z ∣ p^m * capacity ps at hs
    obtain ⟨a,r,had,hrd,he⟩ := exists_dvd_and_dvd_of_dvd_mul hs
    obtain ⟨e,hem,rfl⟩ := (Nat.dvd_prime_pow hprime).mp had
    have ha : 0 < p^e := pow_pos hprime.pos _
    have hr : 0 < r := by by_contra! h; interval_cases r; simp_all
    have he' : p^e ≤ b := by
      exact (Nat.le_of_dvd hz ⟨r,he⟩).trans hb
    have hl : e < min m (Nat.log p b) + 1 :=
      Nat.lt_succ_of_le (le_min hem (Nat.le_log_of_pow_le hprime.one_lt he'))
    have hr' : r ≤ b/(p^e) := (Nat.le_div_iff_mul_le ha).mpr (by simpa [mul_comm r,← he] using hb)
    have htail := ih hr hr' (fun w hw => hp w (by simp [hw])) hrd
    apply List.mem_flatMap.mpr
    exact ⟨e,List.mem_range.mpr hl,List.mem_map.mpr ⟨r,htail,he.symm⟩⟩

end USmooth

namespace TenSearch.Numerics

def capRows (c : Numerics) (s : St) (hi : ℕ) : List (ℕ × ℕ) :=
  let f := c.forcedList s
  let g := c.factors s.B
  (c.sort (f ++ g)).map fun p => (p, if p ∈ f then Nat.log p (hi+1) else g.count p)

theorem capped_successor {c : Numerics} (hc : c.Valid) {s : St} {p e hi : ℕ}
    {tail : List (ℕ × ℕ)} (h : Possible s ((p,e)::tail)) (hhi : p^e ≤ hi)
    (all : ∀ q ∈ tail.map Prod.fst, q ∈ forced s) :
    p^e+1 ∈ USmooth.capped (c.capRows s hi) (hi+1) := by
  let exp := fun q => if q ∈ forced s then Nat.log q (hi+1) else s.B.factorization q
  have cap : c.capRows s hi =
      ((forced s ∪ s.B.primeFactors).sort (·≤·)).map (fun q => (q, exp q)) := by
    simp only [capRows,forcedList_eq hc,hc.fac,hc.sorted,List.toFinset_append,
      Finset.sort_toFinset, Nat.primeFactors, Nat.primeFactorsList_count_eq,exp,
      Finset.mem_sort]
  rw [cap]
  let sup := (forced s ∪ s.B.primeFactors).sort (·≤·)
  have inSup (q : ℕ) : q ∈ sup ↔ q ∈ forced s ∪ s.B.primeFactors := Finset.mem_sort ..
  have block {q : ℕ} (hq : q ∈ sup) :
      q^exp q ∣ USmooth.capacity (sup.map fun q => (q,exp q)) := by
    apply List.dvd_prod
    exact List.mem_map.mpr ⟨(q,exp q),List.mem_map.mpr ⟨q,hq,rfl⟩,rfl⟩
  apply USmooth.mem_capped (by omega) (by omega)
  · intro w hw
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
    rcases Finset.mem_union.mp ((inSup q).mp hq) with hf | hb
    · exact forced_all_prime hf
    · exact (Nat.mem_primeFactors.mp hb).1
  · refine TenResidual.one_free_caps (A := s.A) (B := s.B) (forced s)
      (fun u hu => (h.entries u (List.mem_cons_of_mem _ hu)).1) all ?_ ?_ hhi ?_
    · intro q hq _
      simpa [exp,hq] using block ((inSup q).mpr (Finset.mem_union_left _ hq))
    · intro q k pr nf hd
      rcases k with _|k
      · simp
      have hq := (dvd_pow_self q (Nat.succ_ne_zero k)).trans hd
      have hb := pr.mem_primeFactors hq h.posB.ne'
      have lim := (pr.pow_dvd_iff_le_factorization h.posB.ne').mp hd
      have hdv := block ((inSup q).mpr (Finset.mem_union_right _ hb))
      exact (pow_dvd_pow q lim).trans (by simpa [exp,nf] using hdv)
    · have eq : (val : ℕ × ℕ → ℕ) = TenResidual.value := rfl
      simpa [TenResidual.plusProd,eq,Function.comp_def,TenResidual.value] using h.balance

end TenSearch.Numerics

end

section

namespace TenSearch.Numerics

def successors (c : Numerics) (f : List ℕ) (s : St) (hi : ℕ) : List ℕ :=
  USmooth.capped (c.capRows s hi) (hi+1)

theorem successors_head {c : Numerics} (hc : c.Valid) {s : St} {p e hi : ℕ}
    {xs : List (ℕ × ℕ)} (h : Possible s ((p,e)::xs)) (hiB : p^e ≤ hi)
    (len : (c.forcedList s).length+1 = xs.length+1) (out : p ∉ forced s) :
    p^e+1 ∈ c.successors (c.forcedList s) s hi := by
  have fs : forced s ⊆ (p :: xs.map Prod.fst).toFinset := h.forced_subset
  have eq : xs.length = (forced s).card := by
    simp only [forcedList_eq hc, Finset.length_sort] at len
    omega
  have hlen : (xs.map Prod.fst).length ≤ (forced s).card := by simp [eq]
  have all := forced_tail_covers fs out hlen
  exact capped_successor hc h hiB all

def oneLevel6 (c : Numerics) (k : ℕ) (s : St) (visit : (ℕ × ℕ) → Bool) : Bool :=
  let f := c.forcedList s
  modThreeBlocked (k+1) s || blocked f (k+1) s ||
   (if k = 0 then (c.candidateAt s (s.A/(s.B-s.A))).all visit
    else
      let r := c.req f s
      let hi := upper r (k+1) s
      !boundAllows r (k+1-r.length) (hi+1) s &&
       (if hi < s.lo then true
        else if f.length+1 < k+1 then (Dense.viableRows s hi).all visit
        else if f.length+1 = k+1 then
          (f.flatMap (forcedPowers s hi) ++ c.freeRows s (c.successors f s hi)).all visit
        else (c.enumerate f (k+1) hi s).all visit))

theorem oneLevel6_visit {c : Numerics} (hc : c.Valid) {s : St} {p e : ℕ}
    {xs : List (ℕ × ℕ)} {visit : (ℕ × ℕ) → Bool} (h : Possible s ((p,e)::xs))
    (cert : oneLevel6 c xs.length s visit = true) : visit (p,p^e) = true := by
  have hb := h.modThreeBlocked_eq_false
  change modThreeBlocked (xs.length+1) s = false at hb
  simp only [oneLevel6,hb,blocked_eq hc,blocked_sound h rfl,Bool.false_or,req_eq hc] at cert
  by_cases hz : xs.length = 0
  · rw [if_pos hz, candidateAt_eq hc, List.all_eq_true] at cert
    obtain rfl : xs=[] := List.length_eq_zero_iff.mp hz
    exact cert _ (terminal_mem h)
  rw [if_neg hz,Bool.and_eq_true] at cert
  have upperGuard : upperOK (xs.length+1) (TenSearch.upper (xs.length+1) s) s = true := cert.1
  have hhi := h.upperOK_le upperGuard
  have hlo := h.lower (p,e) List.mem_cons_self
  change s.lo ≤ p^e at hlo
  have nh : ¬ upper (TenSearch.req s) (xs.length+1) s < s.lo :=
    Nat.not_lt_of_ge (hlo.trans hhi)
  have rests := cert.2
  rw [if_neg nh] at rests
  split at rests
  · exact (List.all_eq_true.mp rests) _ (Dense.viableRows_head h hhi)
  · split at rests
    · rename_i eq
      exact (List.all_eq_true.mp rests) _ (fixedOrFree_head hc h hhi (successors_head hc h hhi eq))
    · rw [enumerate_eq hc] at rests
      exact (List.all_eq_true.mp rests) _ (enumerate_cover h rfl hhi)

def run6 (c : Numerics) : ℕ → St → Bool
  | 0,s => s.A != s.B
  | k+1,s => oneLevel6 c k s (fun py => run6 c k (next s py.1 py.2))

def remaining6 (c : Numerics) (k : ℕ) (s : St) (heavy : List (ℕ × ℕ)) : Bool :=
  oneLevel6 c k s (fun py => if py ∈ heavy then true else run6 c k (next s py.1 py.2))

theorem run6_sound {c : Numerics} (hc : c.Valid) {s : St} {xs : List (ℕ × ℕ)}
    (h : Possible s xs) (cert : c.run6 xs.length s = true) : False := by
  induction xs generalizing s with
  | nil => simpa [run6,show s.A=s.B by simpa using h.balance] using cert
  | cons row xs ih =>
    obtain ⟨p,e⟩ := row
    exact ih (possible_next h) (oneLevel6_visit hc h cert)

theorem masked_mem6 (c : Numerics) (hc : c.Valid) {s : St} {p e : ℕ}
    {xs : List (ℕ × ℕ)} {heavy : List (ℕ × ℕ)} (h : Possible s ((p,e)::xs))
    (cert : c.remaining6 xs.length s heavy = true) : (p,p^e) ∈ heavy := by
  have hit := oneLevel6_visit hc h cert
  by_contra absent
  simp only [absent,if_false] at hit
  exact run6_sound hc (possible_next h) hit

theorem split6 (c : Numerics) {k : ℕ} {s : St} {heavy : List (ℕ × ℕ)}
    (cheap : c.remaining6 k s heavy = true)
    (large : ∀ py ∈ heavy, c.run6 k (next s py.1 py.2) = true) :
    c.run6 (k+1) s = true := by
  have eq (py : ℕ × ℕ) :
      (if py ∈ heavy then true else c.run6 k (next s py.1 py.2)) =
      c.run6 k (next s py.1 py.2) := by
    by_cases h : py ∈ heavy
    · simp [h, large py h]
    · simp [h]
  simpa only [remaining6, eq, run6] using cheap


theorem remaining6_split (c : Numerics) {k : ℕ} {s : St}
    {keep heavy : List (ℕ × ℕ)}
    (cheap : c.remaining6 k s (keep ++ heavy) = true)
    (large : ∀ py ∈ heavy, c.run6 k (next s py.1 py.2) = true) :
    c.remaining6 k s keep = true := by
  have eq (py : ℕ × ℕ) :
      (if py ∈ keep ++ heavy then true else c.run6 k (next s py.1 py.2)) =
      (if py ∈ keep then true else c.run6 k (next s py.1 py.2)) := by
    by_cases hk : py ∈ keep
    · simp [hk]
    · by_cases hh : py ∈ heavy
      · simp [hk,hh,large py hh]
      · simp [hk,hh]
  simpa only [remaining6, eq] using cheap


end TenSearch.Numerics

end

section

/- Uniqueness of the twelve-prime value follows from one certified path. -/

namespace TwelveUPN
open TenSearch

theorem known_of_checked6 {c : Numerics} (hc : c.Valid)
    (cert : ComponentPath (fun k s py => c.remaining6 k s [py] = true) initial path)
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hcard : n.primeFactors.card = 12) :
    n = 146361946186458562560000 := by
  apply known_of_path (gate := fun k s py => c.remaining6 k s [py] = true) ?_ cert hn hcard
  intro s p e xs py h step
  exact List.mem_singleton.mp (c.masked_mem6 hc h step)

end TwelveUPN

end

section

open TenSearch
namespace TwelveUPN
namespace Certificates

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch1 : Numerics.remaining6 packedNumerics 11 ⟨1, 2, 2, 1⟩ [(3, 3)] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch2 : Numerics.remaining6 packedNumerics 10 ⟨2, 3, 4, 3⟩ [(7, 7)] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch3 : Numerics.run6 packedNumerics 6 ⟨8192, 8835, 32, 803985⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch4 : Numerics.run6 packedNumerics 7 ⟨256, 285, 26, 25935⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 6) (heavy := [(31,31)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch5 : Numerics.run6 packedNumerics 8 ⟨640, 741, 20, 5187⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 7) (heavy := [(5,25)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch6 : Numerics.run6 packedNumerics 9 ⟨32, 39, 14, 273⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 8) (heavy := [(19,19)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch7 : Numerics.remaining6 packedNumerics 9 ⟨16, 21, 8, 21⟩ [(11, 11)] = true := by
  apply Numerics.remaining6_split packedNumerics (k := 9) (heavy := [(13,13)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch8 : Numerics.run6 packedNumerics 6 ⟨212992, 226765, 32, 680295⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch9 : Numerics.run6 packedNumerics 7 ⟨6656, 7315, 26, 21945⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 6) (heavy := [(31,31)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch8

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch10 : Numerics.run6 packedNumerics 8 ⟨1280, 1463, 20, 4389⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 7) (heavy := [(5,25)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch9

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch11 : Numerics.remaining6 packedNumerics 8 ⟨64, 77, 12, 231⟩ [(13, 13)] = true := by
  apply Numerics.remaining6_split packedNumerics (k := 8) (heavy := [(19,19)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch12 : Numerics.run6 packedNumerics 2 ⟨16777216, 16777525, 15608, 37175945323131615⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch13 : Numerics.run6 packedNumerics 2 ⟨134217728, 134219045, 13760, 32774000877873255⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch14 : Numerics.run6 packedNumerics 2 ⟨1073741824, 1073746507, 12800, 30487276490726055⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch15 : Numerics.run6 packedNumerics 2 ⟨8589934592, 8590223735, 20480, 48781071587903655⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch16 : Numerics.run6 packedNumerics 2 ⟨25497174016, 25497180025, 12158, 28958029556821365⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch17 : Numerics.run6 packedNumerics 3 ⟨2097152, 2097325, 1952, 2382004569945⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 2) (heavy := [(15607,15607), (13759,13759), (12799,12799), (20479,20479), (12157,12157)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h
    · subst py
      exact branch12
    · subst py
      exact branch13
    · subst py
      exact branch14
    · subst py
      exact branch15
    · subst py
      exact branch16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch18 : Numerics.run6 packedNumerics 3 ⟨110231552, 110231575, 1682, 50057502495⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch19 : Numerics.run6 packedNumerics 3 ⟨131072, 131107, 3050, 3722568905055⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch20 : Numerics.run6 packedNumerics 3 ⟨112984064, 112985725, 1724, 2103636019485⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch21 : Numerics.run6 packedNumerics 3 ⟨116916224, 116920225, 1784, 2176890901185⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch22 : Numerics.run6 packedNumerics 3 ⟨4456448, 4456477, 1700, 2074334066805⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch23 : Numerics.run6 packedNumerics 3 ⟨120061952, 120067825, 1832, 2235494806545⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch24 : Numerics.run6 packedNumerics 3 ⟨114950144, 114952975, 1754, 2140263460335⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch25 : Numerics.run6 packedNumerics 3 ⟨23461888, 23462735, 1790, 2184216389355⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch26 : Numerics.run6 packedNumerics 3 ⟨122421248, 122428525, 1868, 2279447735565⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch27 : Numerics.run6 packedNumerics 3 ⟨189267968, 189315025, 2888, 3524780724465⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch28 : Numerics.run6 packedNumerics 3 ⟨151519232, 151543825, 2312, 2821533860145⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch29 : Numerics.run6 packedNumerics 3 ⟨24641536, 24643085, 1880, 2294098711905⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch30 : Numerics.run6 packedNumerics 3 ⟨122814464, 122821975, 1874, 2286773223735⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch31 : Numerics.run6 packedNumerics 3 ⟨126746624, 126756475, 1934, 2360028105435⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch32 : Numerics.run6 packedNumerics 3 ⟨131858432, 131871325, 2012, 2455259451645⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch33 : Numerics.run6 packedNumerics 3 ⟨130678784, 130690975, 1994, 2433282987135⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch34 : Numerics.run6 packedNumerics 3 ⟨132251648, 132264775, 2018, 2462584939815⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch35 : Numerics.run6 packedNumerics 3 ⟨140509184, 140527225, 2144, 2616420191385⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch36 : Numerics.run6 packedNumerics 3 ⟨28573696, 28577585, 2180, 2660373120405⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch37 : Numerics.run6 packedNumerics 3 ⟨136577024, 136592725, 2084, 2543165309685⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch38 : Numerics.run6 packedNumerics 3 ⟨156237824, 156265225, 2384, 2909439718185⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch39 : Numerics.run6 packedNumerics 3 ⟨140115968, 140133775, 2138, 2609094703215⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch40 : Numerics.run6 packedNumerics 3 ⟨164102144, 164134225, 2504, 3055949481585⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch41 : Numerics.run6 packedNumerics 3 ⟨175112192, 175150825, 2672, 3261063150345⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch42 : Numerics.run6 packedNumerics 3 ⟨33292288, 33298985, 2540, 3099902410605⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch43 : Numerics.run6 packedNumerics 3 ⟨35651584, 35659685, 2720, 3319667055705⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch44 : Numerics.run6 packedNumerics 3 ⟨147587072, 147609325, 2252, 2748278978445⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch45 : Numerics.run6 packedNumerics 3 ⟨153878528, 153904525, 2348, 2865486789165⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch46 : Numerics.run6 packedNumerics 3 ⟨43515904, 43528685, 3320, 4052215872705⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch47 : Numerics.run6 packedNumerics 3 ⟨155451392, 155478325, 2372, 2894788741845⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch48 : Numerics.run6 packedNumerics 3 ⟨153485312, 153511075, 2342, 2858161300995⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch49 : Numerics.run6 packedNumerics 3 ⟨161742848, 161773525, 2468, 3011996552565⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch50 : Numerics.run6 packedNumerics 3 ⟨220332032, 220397575, 3362, 4103494289895⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch51 : Numerics.run6 packedNumerics 3 ⟨181403648, 181446025, 2768, 3378270961065⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch52 : Numerics.run6 packedNumerics 3 ⟨36831232, 36840035, 2810, 64708478835⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch53 : Numerics.run6 packedNumerics 3 ⟨162136064, 162166975, 2474, 3019322040735⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch54 : Numerics.run6 packedNumerics 3 ⟨222298112, 222364825, 3392, 4140121730745⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch55 : Numerics.run6 packedNumerics 3 ⟨29753344, 29757935, 2270, 2770255442955⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch56 : Numerics.run6 packedNumerics 3 ⟨173539328, 173577025, 2648, 3231761197665⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch57 : Numerics.run6 packedNumerics 3 ⟨182976512, 183019825, 2792, 3407572913745⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch58 : Numerics.run6 packedNumerics 3 ⟨177471488, 177511525, 2708, 3305016079365⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch59 : Numerics.run6 packedNumerics 3 ⟨179044352, 179085325, 2732, 3334318032045⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch60 : Numerics.run6 packedNumerics 3 ⟨183762944, 183806725, 2804, 3422223890085⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch61 : Numerics.run6 packedNumerics 3 ⟨31326208, 31331735, 2390, 2916765206355⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch62 : Numerics.run6 packedNumerics 3 ⟨167641088, 167675275, 2558, 3121878875115⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch63 : Numerics.run6 packedNumerics 3 ⟨170000384, 170035975, 2594, 3165831804135⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch64 : Numerics.run6 packedNumerics 3 ⟨46661632, 46676285, 3560, 4345235399505⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch65 : Numerics.run6 packedNumerics 3 ⟨183369728, 183413275, 2798, 3414898401915⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch66 : Numerics.run6 packedNumerics 3 ⟨187301888, 187347775, 2858, 3488153283615⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch67 : Numerics.run6 packedNumerics 3 ⟨191234048, 191282275, 2918, 3561408165315⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch68 : Numerics.run6 packedNumerics 3 ⟨194772992, 194823325, 2972, 3627337558845⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch69 : Numerics.run6 packedNumerics 3 ⟨214433792, 214495825, 3272, 3993611967345⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch70 : Numerics.run6 packedNumerics 3 ⟨4849664, 4851025, 3182, 3883729644795⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch71 : Numerics.run6 packedNumerics 3 ⟨208928768, 208987525, 3188, 3891055132965⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch72 : Numerics.run6 packedNumerics 3 ⟨216793088, 216856525, 3308, 4037564896365⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch73 : Numerics.run6 packedNumerics 3 ⟨200671232, 200725075, 3062, 3737219881395⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch74 : Numerics.run6 packedNumerics 4 ⟨65536, 65575, 62, 1220914695⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 3) (heavy := [(1951,1951), (41,1681), (3049,3049), (1723,1723), (1783,1783), (1699,1699), (1831,1831), (1753,1753), (1789,1789), (1867,1867), (2887,2887), (2311,2311), (1879,1879), (1873,1873), (1933,1933), (2011,2011), (1993,1993), (2017,2017), (2143,2143), (2179,2179), (2083,2083), (2383,2383), (2137,2137), (2503,2503), (2671,2671), (2539,2539), (2719,2719), (2251,2251), (2347,2347), (3319,3319), (2371,2371), (2341,2341), (2467,2467), (3361,3361), (2767,2767), (53,2809), (2473,2473), (3391,3391), (2269,2269), (2647,2647), (2791,2791), (2707,2707), (2731,2731), (2803,2803), (2389,2389), (2557,2557), (2593,2593), (3559,3559), (2797,2797), (2857,2857), (2917,2917), (2971,2971), (3271,3271), (3181,3181), (3187,3187), (3307,3307), (3061,3061)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · subst py
      exact branch17
    · subst py
      exact branch18
    · subst py
      exact branch19
    · subst py
      exact branch20
    · subst py
      exact branch21
    · subst py
      exact branch22
    · subst py
      exact branch23
    · subst py
      exact branch24
    · subst py
      exact branch25
    · subst py
      exact branch26
    · subst py
      exact branch27
    · subst py
      exact branch28
    · subst py
      exact branch29
    · subst py
      exact branch30
    · subst py
      exact branch31
    · subst py
      exact branch32
    · subst py
      exact branch33
    · subst py
      exact branch34
    · subst py
      exact branch35
    · subst py
      exact branch36
    · subst py
      exact branch37
    · subst py
      exact branch38
    · subst py
      exact branch39
    · subst py
      exact branch40
    · subst py
      exact branch41
    · subst py
      exact branch42
    · subst py
      exact branch43
    · subst py
      exact branch44
    · subst py
      exact branch45
    · subst py
      exact branch46
    · subst py
      exact branch47
    · subst py
      exact branch48
    · subst py
      exact branch49
    · subst py
      exact branch50
    · subst py
      exact branch51
    · subst py
      exact branch52
    · subst py
      exact branch53
    · subst py
      exact branch54
    · subst py
      exact branch55
    · subst py
      exact branch56
    · subst py
      exact branch57
    · subst py
      exact branch58
    · subst py
      exact branch59
    · subst py
      exact branch60
    · subst py
      exact branch61
    · subst py
      exact branch62
    · subst py
      exact branch63
    · subst py
      exact branch64
    · subst py
      exact branch65
    · subst py
      exact branch66
    · subst py
      exact branch67
    · subst py
      exact branch68
    · subst py
      exact branch69
    · subst py
      exact branch70
    · subst py
      exact branch71
    · subst py
      exact branch72
    · subst py
      exact branch73

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch75 : Numerics.run6 packedNumerics 4 ⟨524288, 526535, 80, 1581184605⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch76 : Numerics.run6 packedNumerics 4 ⟨2228224, 2232775, 68, 1341004665⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch77 : Numerics.run6 packedNumerics 5 ⟨32768, 33325, 44, 20014995⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 4) (heavy := [(61,61), (79,79), (67,67)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · subst py
      exact branch74
    · subst py
      exact branch75
    · subst py
      exact branch76

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch78 : Numerics.run6 packedNumerics 3 ⟨14384365568, 14387985205, 2888, 3927919960965⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch79 : Numerics.run6 packedNumerics 3 ⟨189267968, 189318085, 3002, 4083023139195⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch80 : Numerics.run6 packedNumerics 3 ⟨159383552, 159388267, 1760, 2393214829005⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch81 : Numerics.run6 packedNumerics 3 ⟨1514143744, 1514596295, 3344, 4548332673885⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch82 : Numerics.run6 packedNumerics 4 ⟨4980736, 4983715, 80, 1360554195⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 3) (heavy := [(2887,2887), (3001,3001), (1759,1759), (3343,3343)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h
    · subst py
      exact branch78
    · subst py
      exact branch79
    · subst py
      exact branch80
    · subst py
      exact branch81

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch83 : Numerics.run6 packedNumerics 5 ⟨311296, 315425, 38, 17222205⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 4) (heavy := [(79,79)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch82

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch84 : Numerics.run6 packedNumerics 4 ⟨262144, 265045, 80, 2243075835⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch85 : Numerics.run6 packedNumerics 5 ⟨16384, 16775, 62, 28393365⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 4) (heavy := [(79,79)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch84

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch86 : Numerics.run6 packedNumerics 6 ⟨8192, 8525, 32, 465465⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 5) (heavy := [(43,43), (37,37), (61,61)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · subst py
      exact branch77
    · subst py
      exact branch83
    · subst py
      exact branch85

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch87 : Numerics.run6 packedNumerics 7 ⟨256, 275, 26, 15015⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 6) (heavy := [(31,31)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch86

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch88 : Numerics.remaining6 packedNumerics 7 ⟨128, 143, 14, 3003⟩ [(19, 19)] = true := by
  apply Numerics.remaining6_split packedNumerics (k := 7) (heavy := [(5,25)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch87

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch89 : Numerics.run6 packedNumerics 3 ⟨67108864000, 67110033419, 12800, 830084003359611⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch90 : Numerics.run6 packedNumerics 3 ⟨1677721600, 1677740207, 11840, 767822838954171⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch91 : Numerics.run6 packedNumerics 3 ⟨107374182400, 107379199499, 20480, 1328173318603131⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch92 : Numerics.run6 packedNumerics 3 ⟨104857600, 104862329, 19820, 1285368768074391⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch93 : Numerics.run6 packedNumerics 3 ⟨6553600000, 6553822913, 16250, 1053835062941661⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch94 : Numerics.run6 packedNumerics 3 ⟨8388608000, 8388932929, 17600, 1141389825386811⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch95 : Numerics.run6 packedNumerics 3 ⟨1260388352, 1260428125, 15626, 324276897945⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch96 : Numerics.run6 packedNumerics 3 ⟨167772160, 167777291, 15392, 998189147254299⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch97 : Numerics.run6 packedNumerics 3 ⟨262144000, 262158149, 24050, 1559707023735861⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch98 : Numerics.run6 packedNumerics 3 ⟨20971520, 20972533, 21164, 1372534398242007⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch99 : Numerics.run6 packedNumerics 3 ⟨55218012160, 55218045311, 10532, 682992002451759⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch100 : Numerics.run6 packedNumerics 3 ⟨55406755840, 55406807027, 10568, 685326796116963⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch101 : Numerics.run6 packedNumerics 3 ⟨55626956800, 55627029029, 10610, 6680104097667⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch102 : Numerics.run6 packedNumerics 3 ⟨1520435200, 1520438777, 10730, 695833367610381⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch103 : Numerics.run6 packedNumerics 3 ⟨55878615040, 55878711317, 10658, 691163780279973⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch104 : Numerics.run6 packedNumerics 3 ⟨56035901440, 56036012747, 10688, 693109441667643⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch105 : Numerics.run6 packedNumerics 3 ⟨55721328640, 55721409887, 10628, 689218118892303⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch106 : Numerics.run6 packedNumerics 3 ⟨55847157760, 55847251031, 10652, 690774648002439⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch107 : Numerics.run6 packedNumerics 3 ⟨4320133120, 4320142607, 10712, 694665970777779⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch108 : Numerics.run6 packedNumerics 3 ⟨56476303360, 56476456751, 10772, 698557293553119⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch109 : Numerics.run6 packedNumerics 3 ⟨4351590400, 4351602893, 10790, 699724690385721⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch110 : Numerics.run6 packedNumerics 3 ⟨56790876160, 56791059611, 10832, 702448616328459⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch111 : Numerics.run6 packedNumerics 3 ⟨57357107200, 57357344759, 10940, 709452997324071⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch112 : Numerics.run6 packedNumerics 3 ⟨5337251840, 5337285187, 11198, 726185685258033⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch113 : Numerics.run6 packedNumerics 3 ⟨4540334080, 4540364609, 11258, 730077008033373⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch114 : Numerics.run6 packedNumerics 4 ⟨5242880, 5243381, 992, 64855379589⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 3) (heavy := [(12799,12799), (11839,11839), (20479,20479), (19819,19819), (16249,16249), (17599,17599), (5,15625), (15391,15391), (24049,24049), (21163,21163), (10531,10531), (10567,10567), (103,10609), (10729,10729), (10657,10657), (10687,10687), (10627,10627), (10651,10651), (10711,10711), (10771,10771), (10789,10789), (10831,10831), (10939,10939), (11197,11197), (11257,11257)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · subst py
      exact branch89
    · subst py
      exact branch90
    · subst py
      exact branch91
    · subst py
      exact branch92
    · subst py
      exact branch93
    · subst py
      exact branch94
    · subst py
      exact branch95
    · subst py
      exact branch96
    · subst py
      exact branch97
    · subst py
      exact branch98
    · subst py
      exact branch99
    · subst py
      exact branch100
    · subst py
      exact branch101
    · subst py
      exact branch102
    · subst py
      exact branch103
    · subst py
      exact branch104
    · subst py
      exact branch105
    · subst py
      exact branch106
    · subst py
      exact branch107
    · subst py
      exact branch108
    · subst py
      exact branch109
    · subst py
      exact branch110
    · subst py
      exact branch111
    · subst py
      exact branch112
    · subst py
      exact branch113

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch115 : Numerics.run6 packedNumerics 3 ⟨8388608000, 8388608587, 7040, 478628840148459⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch116 : Numerics.run6 packedNumerics 3 ⟨107374182400, 107376335033, 8192, 556961049816171⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch117 : Numerics.run6 packedNumerics 3 ⟨104857600, 104859887, 8312, 565120654989891⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch118 : Numerics.run6 packedNumerics 3 ⟨167772160000, 167782897337, 12800, 870289888487019⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch119 : Numerics.run6 packedNumerics 3 ⟨4194304000, 4194545861, 11840, 805013047097259⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch120 : Numerics.run6 packedNumerics 3 ⟨92510617600, 92510657591, 7058, 479852780924517⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch121 : Numerics.run6 packedNumerics 3 ⟨3014656000, 3014661617, 7130, 484748544028749⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch122 : Numerics.run6 packedNumerics 3 ⟨93847552000, 93847782017, 7160, 486788445322179⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch123 : Numerics.run6 packedNumerics 3 ⟨2542796800, 2542803923, 7178, 488012386098237⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch124 : Numerics.run6 packedNumerics 3 ⟨94555340800, 94555671419, 7214, 490460267650353⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch125 : Numerics.run6 packedNumerics 3 ⟨8781824000, 8781880477, 7370, 501067754376189⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch126 : Numerics.run6 packedNumerics 3 ⟨97779712000, 97780500917, 7460, 507187458256479⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch127 : Numerics.run6 packedNumerics 3 ⟨98959360000, 98960316587, 7550, 513307162136769⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch128 : Numerics.run6 packedNumerics 3 ⟨2700083200, 2700112679, 7622, 518202925241001⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch129 : Numerics.run6 packedNumerics 3 ⟨100139008000, 100140132257, 7640, 519426866017059⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch130 : Numerics.run6 packedNumerics 3 ⟨101711872000, 101713219817, 7760, 527586471190779⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch131 : Numerics.run6 packedNumerics 4 ⟨13107200, 13109063, 1040, 67996709781⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 3) (heavy := [(7039,7039), (8191,8191), (8311,8311), (12799,12799), (11839,11839), (7057,7057), (7129,7129), (7159,7159), (7177,7177), (7213,7213), (7369,7369), (7459,7459), (7549,7549), (7621,7621), (7639,7639), (7759,7759)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · subst py
      exact branch115
    · subst py
      exact branch116
    · subst py
      exact branch117
    · subst py
      exact branch118
    · subst py
      exact branch119
    · subst py
      exact branch120
    · subst py
      exact branch121
    · subst py
      exact branch122
    · subst py
      exact branch123
    · subst py
      exact branch124
    · subst py
      exact branch125
    · subst py
      exact branch126
    · subst py
      exact branch127
    · subst py
      exact branch128
    · subst py
      exact branch129
    · subst py
      exact branch130

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch132 : Numerics.run6 packedNumerics 3 ⟨26214400000, 26215756853, 3968, 324262696514757⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch133 : Numerics.run6 packedNumerics 3 ⟨1048576000000, 1048689750251, 5120, 418427210350149⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch134 : Numerics.run6 packedNumerics 3 ⟨1024000000000, 1024106282771, 5000, 408618406825629⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch135 : Numerics.run6 packedNumerics 3 ⟨65536000000, 65540154647, 4160, 339956782153989⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch136 : Numerics.run6 packedNumerics 3 ⟨1638400000, 1638471923, 3848, 314453892990237⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch137 : Numerics.run6 packedNumerics 3 ⟨1677721600000, 1678026517739, 8192, 669532580577861⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch138 : Numerics.run6 packedNumerics 3 ⟨40960000000, 40965837341, 6200, 506706442070829⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch139 : Numerics.run6 packedNumerics 3 ⟨131072000000, 131093202721, 7040, 575368066742469⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch140 : Numerics.run6 packedNumerics 3 ⟨4096000000, 4096736237, 8060, 658742896700889⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch141 : Numerics.run6 packedNumerics 3 ⟨52019200000, 52019247533, 3302, 269823836953671⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch142 : Numerics.run6 packedNumerics 3 ⟨677478400000, 677479391303, 3308, 270314277129897⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch143 : Numerics.run6 packedNumerics 3 ⟨679936000000, 679937738051, 3320, 271295157482349⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch144 : Numerics.run6 packedNumerics 3 ⟨678707200000, 678708564677, 3314, 270804717306123⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch145 : Numerics.run6 packedNumerics 3 ⟨688537600000, 688541951669, 3362, 274728238715931⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch146 : Numerics.run6 packedNumerics 3 ⟨694681600000, 694687818539, 3392, 277180439597061⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch147 : Numerics.run6 packedNumerics 3 ⟨710656000000, 710667072401, 3470, 283556161887999⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch148 : Numerics.run6 packedNumerics 3 ⟨709427200000, 709437899027, 3464, 283065721711773⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch149 : Numerics.run6 packedNumerics 3 ⟨713113600000, 713125419149, 3482, 4822661732889⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch150 : Numerics.run6 packedNumerics 3 ⟨719257600000, 719271286019, 3512, 286989243121581⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch151 : Numerics.run6 packedNumerics 3 ⟨720486400000, 720500459393, 3518, 287479683297807⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch152 : Numerics.run6 packedNumerics 3 ⟨722944000000, 722958806141, 3530, 288460563650259⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch153 : Numerics.run6 packedNumerics 3 ⟨67174400000, 67176187273, 3608, 294836285941197⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch154 : Numerics.run6 packedNumerics 4 ⟨204800000, 204862229, 1250, 81740029371⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 3) (heavy := [(3967,3967), (5119,5119), (4999,4999), (4159,4159), (3847,3847), (8191,8191), (6199,6199), (7039,7039), (8059,8059), (3301,3301), (3307,3307), (3319,3319), (3313,3313), (3361,3361), (3391,3391), (3469,3469), (3463,3463), (59,3481), (3511,3511), (3517,3517), (3529,3529), (3607,3607)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · subst py
      exact branch132
    · subst py
      exact branch133
    · subst py
      exact branch134
    · subst py
      exact branch135
    · subst py
      exact branch136
    · subst py
      exact branch137
    · subst py
      exact branch138
    · subst py
      exact branch139
    · subst py
      exact branch140
    · subst py
      exact branch141
    · subst py
      exact branch142
    · subst py
      exact branch143
    · subst py
      exact branch144
    · subst py
      exact branch145
    · subst py
      exact branch146
    · subst py
      exact branch147
    · subst py
      exact branch148
    · subst py
      exact branch149
    · subst py
      exact branch150
    · subst py
      exact branch151
    · subst py
      exact branch152
    · subst py
      exact branch153

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch155 : Numerics.run6 packedNumerics 3 ⟨1073741824000, 1073878455221, 5120, 428477503633179⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch156 : Numerics.run6 packedNumerics 3 ⟨1048576000000, 1048704512141, 5000, 418433100344259⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch157 : Numerics.run6 packedNumerics 3 ⟨26843545600, 26845438763, 3968, 332051232059547⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch158 : Numerics.run6 packedNumerics 3 ⟨67108864000, 67114377737, 4160, 348122277321819⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch159 : Numerics.run6 packedNumerics 3 ⟨41943040000, 41949804611, 6200, 518877133233459⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch160 : Numerics.run6 packedNumerics 3 ⟨1677721600, 1677826733, 3848, 322006828770627⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch161 : Numerics.run6 packedNumerics 3 ⟨134217728000, 134241958591, 7040, 589187956255899⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch162 : Numerics.run6 packedNumerics 3 ⟨652214272000, 652214908631, 3110, 260233748543769⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch163 : Numerics.run6 packedNumerics 3 ⟨664797184000, 664801880171, 3170, 265255950188229⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch164 : Numerics.run6 packedNumerics 4 ⟨209715200, 209782859, 1280, 83703360741⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 3) (heavy := [(5119,5119), (4999,4999), (3967,3967), (4159,4159), (6199,6199), (3847,3847), (7039,7039), (3109,3109), (3169,3169)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h
    · subst py
      exact branch155
    · subst py
      exact branch156
    · subst py
      exact branch157
    · subst py
      exact branch158
    · subst py
      exact branch159
    · subst py
      exact branch160
    · subst py
      exact branch161
    · subst py
      exact branch162
    · subst py
      exact branch163

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch165 : Numerics.run6 packedNumerics 3 ⟨41943040000, 41943159929, 2000, 217559170551723⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch166 : Numerics.run6 packedNumerics 4 ⟨20971520, 20982071, 1664, 108834002277⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 3) (heavy := [(1999,1999)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch165

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch167 : Numerics.run6 packedNumerics 3 ⟨16384000000, 16385037383, 2000, 5625402485703⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch168 : Numerics.run6 packedNumerics 3 ⟨131072000, 131088553, 2288, 6435865675239⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch169 : Numerics.run6 packedNumerics 4 ⟨8192000, 8196617, 1850, 2814108297⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 3) (heavy := [(1999,1999), (2287,2287)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · subst py
      exact branch167
    · subst py
      exact branch168

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch170 : Numerics.run6 packedNumerics 3 ⟨52428800000, 52430669551, 2000, 230118208659339⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch171 : Numerics.run6 packedNumerics 3 ⟨52428800, 52441987, 3518, 404865302578737⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch172 : Numerics.run6 packedNumerics 4 ⟨26214400, 26228449, 1760, 115116662661⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 3) (heavy := [(1999,1999), (3517,3517)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · subst py
      exact branch170
    · subst py
      exact branch171

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch173 : Numerics.run6 packedNumerics 3 ⟨1859584000000, 1859584066769, 462500, 27453039577710747⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch174 : Numerics.run6 packedNumerics 3 ⟨5403207270400, 5403207703421, 472160, 28026438357644727⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch175 : Numerics.run6 packedNumerics 3 ⟨76168560640, 76168564043, 464384, 27564870147213399⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch176 : Numerics.run6 packedNumerics 4 ⟨148766720, 148767047, 908, 59358051753⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 3) (heavy := [(462499,462499), (472159,472159), (464383,464383)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · subst py
      exact branch173
    · subst py
      exact branch174
    · subst py
      exact branch175

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch177 : Numerics.run6 packedNumerics 3 ⟨131072000, 131074831, 2288, 231840835603377⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch178 : Numerics.run6 packedNumerics 3 ⟨2048000000, 2048194681, 2750, 278675320102179⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch179 : Numerics.run6 packedNumerics 4 ⟨8192000, 8195759, 1550, 101373343071⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 3) (heavy := [(2287,2287), (2749,2749)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · subst py
      exact branch177
    · subst py
      exact branch178

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch180 : Numerics.run6 packedNumerics 3 ⟨3276800, 3276979, 2858, 267186690257487⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch181 : Numerics.run6 packedNumerics 3 ⟨8192000000, 8193675937, 5000, 467506567937409⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch182 : Numerics.run6 packedNumerics 4 ⟨1638400, 1639063, 1430, 93520017591⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 3) (heavy := [(2857,2857), (4999,4999)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · subst py
      exact branch180
    · subst py
      exact branch181

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch183 : Numerics.run6 packedNumerics 4 ⟨150732800, 150735299, 920, 60143384301⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch184 : Numerics.run6 packedNumerics 4 ⟨655360, 655681, 1628, 106478004633⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch185 : Numerics.run6 packedNumerics 4 ⟨327680000, 327877979, 2000, 130823313621⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch186 : Numerics.run6 packedNumerics 4 ⟨165478400, 165497189, 1010, 66033378411⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch187 : Numerics.run6 packedNumerics 4 ⟨178257920, 178290827, 1088, 71138039973⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch188 : Numerics.run6 packedNumerics 4 ⟨185139200, 185179709, 1130, 73886703891⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch189 : Numerics.run6 packedNumerics 4 ⟨172359680, 172386071, 1052, 68782042329⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch190 : Numerics.run6 packedNumerics 4 ⟨175308800, 175338449, 1070, 69960041151⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch191 : Numerics.run6 packedNumerics 4 ⟨163512320, 163528937, 998, 65248045863⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch192 : Numerics.run6 packedNumerics 4 ⟨15400960, 15403063, 1034, 67604043507⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch193 : Numerics.run6 packedNumerics 4 ⟨278528000, 278671679, 1700, 111189999921⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch194 : Numerics.run6 packedNumerics 4 ⟨184156160, 184195583, 1124, 73494037617⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch195 : Numerics.run6 packedNumerics 4 ⟨217579520, 217655867, 1328, 86844690933⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch196 : Numerics.run6 packedNumerics 4 ⟨179240960, 179274953, 1094, 71530706247⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch197 : Numerics.run6 packedNumerics 4 ⟨327680, 327899, 2294, 150063961047⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch198 : Numerics.run6 packedNumerics 4 ⟨275578880, 275719301, 1682, 2683219539⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch199 : Numerics.run6 packedNumerics 4 ⟨14090240, 14093189, 1118, 73101371343⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch200 : Numerics.run6 packedNumerics 4 ⟨239206400, 239306639, 1460, 95483348961⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch201 : Numerics.run6 packedNumerics 4 ⟨192020480, 192068591, 1172, 76635367809⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch202 : Numerics.run6 packedNumerics 4 ⟨233308160, 233401883, 1424, 93127351317⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch203 : Numerics.run6 packedNumerics 4 ⟨258867200, 258989159, 1580, 103336674441⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch204 : Numerics.run6 packedNumerics 4 ⟨189071360, 189116213, 1154, 75457368987⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch205 : Numerics.run6 packedNumerics 4 ⟨196935680, 196989221, 1202, 78598699179⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch206 : Numerics.run6 packedNumerics 4 ⟨2621440, 2623189, 2288, 149671294773⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch207 : Numerics.run6 packedNumerics 4 ⟨241172480, 241274891, 1472, 96268681509⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch208 : Numerics.run6 packedNumerics 4 ⟨213647360, 213719363, 1304, 85274025837⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch209 : Numerics.run6 packedNumerics 4 ⟨198901760, 198957473, 1214, 79384031727⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch210 : Numerics.run6 packedNumerics 4 ⟨202833920, 202893977, 1238, 80954696823⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch211 : Numerics.run6 packedNumerics 4 ⟨319815680, 320004971, 1952, 127681983429⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch212 : Numerics.run6 packedNumerics 4 ⟨271646720, 271782797, 1658, 108441336003⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch213 : Numerics.run6 packedNumerics 4 ⟨252968960, 253084403, 1544, 100980676797⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch214 : Numerics.run6 packedNumerics 4 ⟨273612800, 273751049, 1670, 109226668551⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch215 : Numerics.run6 packedNumerics 4 ⟨251002880, 251116151, 1532, 100195344249⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch216 : Numerics.run6 packedNumerics 4 ⟨308019200, 308195459, 1880, 122969988141⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch217 : Numerics.run6 packedNumerics 4 ⟨293273600, 293433569, 1790, 117079994031⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch218 : Numerics.run6 packedNumerics 4 ⟨292290560, 292449443, 1784, 116687327757⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch219 : Numerics.run6 packedNumerics 4 ⟨244121600, 244227269, 1490, 97446680331⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch220 : Numerics.run6 packedNumerics 4 ⟨21954560, 21966197, 1742, 113938663839⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch221 : Numerics.run6 packedNumerics 4 ⟨378798080, 379052531, 2312, 151241959869⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch222 : Numerics.run6 packedNumerics 4 ⟨445644800, 445973099, 2720, 177943266501⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch223 : Numerics.run6 packedNumerics 4 ⟨300154880, 300322451, 1832, 119828657949⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch224 : Numerics.run6 packedNumerics 4 ⟨27852800, 27870953, 2210, 3075885813⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch225 : Numerics.run6 packedNumerics 4 ⟨226426880, 226513001, 1382, 90378687399⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch226 : Numerics.run6 packedNumerics 4 ⟨351272960, 351497003, 2144, 140247304197⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch227 : Numerics.run6 packedNumerics 4 ⟨19333120, 19339567, 1298, 84881359563⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch228 : Numerics.run6 packedNumerics 4 ⟨237240320, 237338387, 1448, 94698016413⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch229 : Numerics.run6 packedNumerics 4 ⟨265748480, 265878041, 1622, 106085338359⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch230 : Numerics.run6 packedNumerics 4 ⟨216596480, 216671741, 1322, 86452024659⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch231 : Numerics.run6 packedNumerics 4 ⟨282460160, 282608183, 1724, 112760665017⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch232 : Numerics.run6 packedNumerics 4 ⟨238223360, 238322513, 1454, 95090682687⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch233 : Numerics.run6 packedNumerics 4 ⟨287375360, 287528813, 1754, 114723996387⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch234 : Numerics.run6 packedNumerics 4 ⟨357171200, 357401759, 2180, 142603301841⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch235 : Numerics.run6 packedNumerics 4 ⟨306053120, 306227207, 1868, 122184655593⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch236 : Numerics.run6 packedNumerics 4 ⟨307036160, 307211333, 1874, 122577321867⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch237 : Numerics.run6 packedNumerics 4 ⟨316866560, 317052593, 1934, 126503984607⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch238 : Numerics.run6 packedNumerics 4 ⟨326696960, 326893853, 1994, 130430647347⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch239 : Numerics.run6 packedNumerics 4 ⟨499712000, 500100029, 3050, 199539911571⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch240 : Numerics.run6 packedNumerics 4 ⟨371916800, 372163649, 2270, 148493295951⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch241 : Numerics.run6 packedNumerics 4 ⟨329646080, 329846231, 2012, 131608646169⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch242 : Numerics.run6 packedNumerics 4 ⟨341442560, 341655743, 2084, 136320641457⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch243 : Numerics.run6 packedNumerics 4 ⟨330629120, 330830357, 2018, 132001312443⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch244 : Numerics.run6 packedNumerics 4 ⟨390594560, 390862043, 2384, 155953955157⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch245 : Numerics.run6 packedNumerics 4 ⟨350289920, 350512877, 2138, 139854637923⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch246 : Numerics.run6 packedNumerics 4 ⟨416153600, 416449319, 2540, 166163278281⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch247 : Numerics.run6 packedNumerics 4 ⟨368967680, 369211271, 2252, 147315297129⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch248 : Numerics.run6 packedNumerics 4 ⟨391577600, 391846169, 2390, 156346621431⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch249 : Numerics.run6 packedNumerics 4 ⟨15073280, 15084641, 2852, 186581924529⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch250 : Numerics.run6 packedNumerics 4 ⟨384696320, 384957287, 2348, 153597957513⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch251 : Numerics.run6 packedNumerics 4 ⟨383713280, 383973161, 2342, 153205291239⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch252 : Numerics.run6 packedNumerics 4 ⟨388628480, 388893791, 2372, 155168622609⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch253 : Numerics.run6 packedNumerics 4 ⟨437780480, 438100091, 2672, 174801936309⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch254 : Numerics.run6 packedNumerics 4 ⟨410255360, 410544563, 2504, 163807280637⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch255 : Numerics.run6 packedNumerics 4 ⟨404357120, 404639807, 2468, 161451282993⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch256 : Numerics.run6 packedNumerics 4 ⟨405340160, 405623933, 2474, 161843949267⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch257 : Numerics.run6 packedNumerics 4 ⟨26869760, 26886827, 2132, 139461971649⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch258 : Numerics.run6 packedNumerics 4 ⟨419102720, 419401697, 2558, 167341277103⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch259 : Numerics.run6 packedNumerics 4 ⟨425000960, 425306453, 2594, 169697274747⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch260 : Numerics.run6 packedNumerics 4 ⟨25886720, 25902701, 2054, 134357310087⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch261 : Numerics.run6 packedNumerics 4 ⟨38666240, 38696339, 3068, 200717910393⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch262 : Numerics.run6 packedNumerics 4 ⟨31784960, 31807457, 2522, 164985279459⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch263 : Numerics.run6 packedNumerics 5 ⟨163840, 164021, 38, 65444379⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 4) (heavy := [(991,991), (1039,1039), (1249,1249), (1279,1279), (1663,1663), (43,1849), (1759,1759), (907,907), (1549,1549), (1429,1429), (919,919), (1627,1627), (1999,1999), (1009,1009), (1087,1087), (1129,1129), (1051,1051), (1069,1069), (997,997), (1033,1033), (1699,1699), (1123,1123), (1327,1327), (1093,1093), (2293,2293), (41,1681), (1117,1117), (1459,1459), (1171,1171), (1423,1423), (1579,1579), (1153,1153), (1201,1201), (2287,2287), (1471,1471), (1303,1303), (1213,1213), (1237,1237), (1951,1951), (1657,1657), (1543,1543), (1669,1669), (1531,1531), (1879,1879), (1789,1789), (1783,1783), (1489,1489), (1741,1741), (2311,2311), (2719,2719), (1831,1831), (47,2209), (1381,1381), (2143,2143), (1297,1297), (1447,1447), (1621,1621), (1321,1321), (1723,1723), (1453,1453), (1753,1753), (2179,2179), (1867,1867), (1873,1873), (1933,1933), (1993,1993), (3049,3049), (2269,2269), (2011,2011), (2083,2083), (2017,2017), (2383,2383), (2137,2137), (2539,2539), (2251,2251), (2389,2389), (2851,2851), (2347,2347), (2341,2341), (2371,2371), (2671,2671), (2503,2503), (2467,2467), (2473,2473), (2131,2131), (2557,2557), (2593,2593), (2053,2053), (3067,3067), (2521,2521)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · subst py
      exact branch114
    · subst py
      exact branch131
    · subst py
      exact branch154
    · subst py
      exact branch164
    · subst py
      exact branch166
    · subst py
      exact branch169
    · subst py
      exact branch172
    · subst py
      exact branch176
    · subst py
      exact branch179
    · subst py
      exact branch182
    · subst py
      exact branch183
    · subst py
      exact branch184
    · subst py
      exact branch185
    · subst py
      exact branch186
    · subst py
      exact branch187
    · subst py
      exact branch188
    · subst py
      exact branch189
    · subst py
      exact branch190
    · subst py
      exact branch191
    · subst py
      exact branch192
    · subst py
      exact branch193
    · subst py
      exact branch194
    · subst py
      exact branch195
    · subst py
      exact branch196
    · subst py
      exact branch197
    · subst py
      exact branch198
    · subst py
      exact branch199
    · subst py
      exact branch200
    · subst py
      exact branch201
    · subst py
      exact branch202
    · subst py
      exact branch203
    · subst py
      exact branch204
    · subst py
      exact branch205
    · subst py
      exact branch206
    · subst py
      exact branch207
    · subst py
      exact branch208
    · subst py
      exact branch209
    · subst py
      exact branch210
    · subst py
      exact branch211
    · subst py
      exact branch212
    · subst py
      exact branch213
    · subst py
      exact branch214
    · subst py
      exact branch215
    · subst py
      exact branch216
    · subst py
      exact branch217
    · subst py
      exact branch218
    · subst py
      exact branch219
    · subst py
      exact branch220
    · subst py
      exact branch221
    · subst py
      exact branch222
    · subst py
      exact branch223
    · subst py
      exact branch224
    · subst py
      exact branch225
    · subst py
      exact branch226
    · subst py
      exact branch227
    · subst py
      exact branch228
    · subst py
      exact branch229
    · subst py
      exact branch230
    · subst py
      exact branch231
    · subst py
      exact branch232
    · subst py
      exact branch233
    · subst py
      exact branch234
    · subst py
      exact branch235
    · subst py
      exact branch236
    · subst py
      exact branch237
    · subst py
      exact branch238
    · subst py
      exact branch239
    · subst py
      exact branch240
    · subst py
      exact branch241
    · subst py
      exact branch242
    · subst py
      exact branch243
    · subst py
      exact branch244
    · subst py
      exact branch245
    · subst py
      exact branch246
    · subst py
      exact branch247
    · subst py
      exact branch248
    · subst py
      exact branch249
    · subst py
      exact branch250
    · subst py
      exact branch251
    · subst py
      exact branch252
    · subst py
      exact branch253
    · subst py
      exact branch254
    · subst py
      exact branch255
    · subst py
      exact branch256
    · subst py
      exact branch257
    · subst py
      exact branch258
    · subst py
      exact branch259
    · subst py
      exact branch260
    · subst py
      exact branch261
    · subst py
      exact branch262

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch264 : Numerics.run6 packedNumerics 4 ⟨6553600, 6567691, 380, 28825595799⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch265 : Numerics.run6 packedNumerics 4 ⟨69468160, 69471961, 212, 16048022991⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch266 : Numerics.run6 packedNumerics 4 ⟨163840000, 164296249, 500, 37952433519⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch267 : Numerics.run6 packedNumerics 4 ⟨75366400, 75398479, 230, 17417048649⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch268 : Numerics.run6 packedNumerics 4 ⟨89128960, 89227021, 272, 20611441851⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch269 : Numerics.run6 packedNumerics 4 ⟨95027200, 95153539, 290, 1292968677⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch270 : Numerics.run6 packedNumerics 4 ⟨93061120, 93178033, 284, 21524125623⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch271 : Numerics.run6 packedNumerics 4 ⟨91095040, 91202527, 278, 21067783737⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch272 : Numerics.run6 packedNumerics 4 ⟨10485760, 10518703, 608, 46166587467⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch273 : Numerics.run6 packedNumerics 4 ⟨120586240, 120835117, 368, 27912912027⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch274 : Numerics.run6 packedNumerics 4 ⟨108789760, 108982081, 332, 25174860711⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch275 : Numerics.run6 packedNumerics 4 ⟨152043520, 152443213, 464, 35214382203⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch276 : Numerics.run6 packedNumerics 4 ⟨134348800, 134663659, 410, 31107305229⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch277 : Numerics.run6 packedNumerics 4 ⟨173670400, 174173779, 530, 1749310563⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch278 : Numerics.run6 packedNumerics 5 ⟨327680, 329251, 44, 76056981⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 4) (heavy := [(379,379), (211,211), (499,499), (229,229), (271,271), (17,289), (283,283), (277,277), (607,607), (367,367), (331,331), (463,463), (409,409), (23,529)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · subst py
      exact branch264
    · subst py
      exact branch265
    · subst py
      exact branch266
    · subst py
      exact branch267
    · subst py
      exact branch268
    · subst py
      exact branch269
    · subst py
      exact branch270
    · subst py
      exact branch271
    · subst py
      exact branch272
    · subst py
      exact branch273
    · subst py
      exact branch274
    · subst py
      exact branch275
    · subst py
      exact branch276
    · subst py
      exact branch277

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch279 : Numerics.run6 packedNumerics 4 ⟨1310720, 1313147, 104, 11113163061⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch280 : Numerics.run6 packedNumerics 4 ⟨20971520, 21048599, 128, 13702637949⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch281 : Numerics.run6 packedNumerics 4 ⟨1638400, 1642303, 110, 11760531783⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch282 : Numerics.run6 packedNumerics 5 ⟨163840, 165737, 62, 107894787⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 4) (heavy := [(103,103), (127,127), (109,109)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · subst py
      exact branch279
    · subst py
      exact branch280
    · subst py
      exact branch281

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch283 : Numerics.run6 packedNumerics 4 ⟨838860800, 845049491, 128, 17746039311⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch284 : Numerics.run6 packedNumerics 5 ⟨6553600, 6653933, 80, 139732593⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 4) (heavy := [(127,127)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch283

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch285 : Numerics.run6 packedNumerics 5 ⟨5570560, 5643209, 68, 118507389⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch286 : Numerics.run6 packedNumerics 5 ⟨6062080, 6148571, 74, 129119991⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch287 : Numerics.run6 packedNumerics 6 ⟨81920, 84227, 32, 1768767⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 5) (heavy := [(37,37), (43,43), (61,61), (79,79), (67,67), (73,73)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h
    · subst py
      exact branch263
    · subst py
      exact branch278
    · subst py
      exact branch282
    · subst py
      exact branch284
    · subst py
      exact branch285
    · subst py
      exact branch286

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch288 : Numerics.run6 packedNumerics 3 ⟨44859392, 44859595, 11174, 35135694609015⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch289 : Numerics.run6 packedNumerics 3 ⟨1435500544, 1435514267, 11840, 37230062514645⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch290 : Numerics.run6 packedNumerics 3 ⟨2483027968, 2483140187, 20480, 64400240749845⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch291 : Numerics.run6 packedNumerics 3 ⟨6457327616, 6457328515, 10652, 33494163007305⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch292 : Numerics.run6 packedNumerics 3 ⟨6479151104, 6479154055, 10688, 33607372083285⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch293 : Numerics.run6 packedNumerics 3 ⟨1300922368, 1300923437, 10730, 33739449338595⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch294 : Numerics.run6 packedNumerics 3 ⟨6530072576, 6530080315, 10772, 33871526593905⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch295 : Numerics.run6 packedNumerics 3 ⟨6566445056, 6566456215, 10832, 34060208387205⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch296 : Numerics.run6 packedNumerics 3 ⟨6570082304, 6570093805, 10838, 34079076566535⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch297 : Numerics.run6 packedNumerics 3 ⟨6584631296, 6584644165, 10862, 34154549283855⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch298 : Numerics.run6 packedNumerics 3 ⟨1322745856, 1322748977, 10910, 34305494718495⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch299 : Numerics.run6 packedNumerics 3 ⟨1326383104, 1326386567, 10940, 34399835615145⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch300 : Numerics.run6 packedNumerics 3 ⟨1348206592, 1348212107, 11120, 34965880995045⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch301 : Numerics.run6 packedNumerics 4 ⟨606208, 606265, 152, 3144696555⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 3) (heavy := [(11173,11173), (11839,11839), (20479,20479), (10651,10651), (10687,10687), (10729,10729), (10771,10771), (10831,10831), (10837,10837), (10861,10861), (10909,10909), (10939,10939), (11119,11119)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h
    · subst py
      exact branch288
    · subst py
      exact branch289
    · subst py
      exact branch290
    · subst py
      exact branch291
    · subst py
      exact branch292
    · subst py
      exact branch293
    · subst py
      exact branch294
    · subst py
      exact branch295
    · subst py
      exact branch296
    · subst py
      exact branch297
    · subst py
      exact branch298
    · subst py
      exact branch299
    · subst py
      exact branch300

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch302 : Numerics.run6 packedNumerics 4 ⟨11972608, 11976745, 158, 3269651385⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch303 : Numerics.run6 packedNumerics 4 ⟨12427264, 12434455, 164, 3394606215⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch304 : Numerics.run6 packedNumerics 5 ⟨75776, 76285, 74, 20825805⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 4) (heavy := [(151,151), (157,157), (163,163)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · subst py
      exact branch301
    · subst py
      exact branch302
    · subst py
      exact branch303

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch305 : Numerics.run6 packedNumerics 3 ⟨24051712, 24051929, 734, 2593639763715⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch306 : Numerics.run6 packedNumerics 3 ⟨24641536, 24642563, 752, 2657330781105⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch307 : Numerics.run6 packedNumerics 3 ⟨24838144, 24839441, 758, 2678561120235⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch308 : Numerics.run6 packedNumerics 3 ⟨27000832, 27005099, 824, 2912094850665⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch309 : Numerics.run6 packedNumerics 3 ⟨25821184, 25823831, 788, 2784712815885⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch310 : Numerics.run6 packedNumerics 3 ⟨27590656, 27595733, 842, 102613305795⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch311 : Numerics.run6 packedNumerics 3 ⟨35651584, 35667731, 1088, 3846229772385⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch312 : Numerics.run6 packedNumerics 3 ⟨32505856, 32517683, 992, 3506544346305⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch313 : Numerics.run6 packedNumerics 3 ⟨29753344, 29761391, 908, 3209319598485⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch314 : Numerics.run6 packedNumerics 3 ⟨28770304, 28777001, 878, 3103167902835⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch315 : Numerics.run6 packedNumerics 3 ⟨2228224, 2229557, 1292, 4568061302805⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch316 : Numerics.run6 packedNumerics 4 ⟨32768, 32813, 158, 3538389855⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 3) (heavy := [(733,733), (751,751), (757,757), (823,823), (787,787), (29,841), (1087,1087), (991,991), (907,907), (877,877), (1291,1291)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h
    · subst py
      exact branch305
    · subst py
      exact branch306
    · subst py
      exact branch307
    · subst py
      exact branch308
    · subst py
      exact branch309
    · subst py
      exact branch310
    · subst py
      exact branch311
    · subst py
      exact branch312
    · subst py
      exact branch313
    · subst py
      exact branch314
    · subst py
      exact branch315

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch317 : Numerics.run6 packedNumerics 3 ⟨119013376, 119015633, 908, 3086670441855⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch318 : Numerics.run6 packedNumerics 3 ⟨130023424, 130038029, 992, 3372536282115⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch319 : Numerics.run6 packedNumerics 3 ⟨142606336, 142635053, 1088, 3699240099555⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch320 : Numerics.run6 packedNumerics 3 ⟨130809856, 130825343, 998, 3392955270705⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch321 : Numerics.run6 packedNumerics 3 ⟨220463104, 220579139, 1682, 139529755365⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch322 : Numerics.run6 packedNumerics 3 ⟨137887744, 137911169, 1052, 3576726168015⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch323 : Numerics.run6 packedNumerics 3 ⟨174063616, 174127613, 1328, 4515999643155⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch324 : Numerics.run6 packedNumerics 3 ⟨192937984, 193023149, 1472, 5006055369315⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch325 : Numerics.run6 packedNumerics 3 ⟨143392768, 143422367, 1094, 3719659088145⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch326 : Numerics.run6 packedNumerics 3 ⟨147324928, 147358937, 1124, 3821754031095⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch327 : Numerics.run6 packedNumerics 3 ⟨255852544, 256008269, 1952, 6639574456515⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch328 : Numerics.run6 packedNumerics 3 ⟨12320768, 12322657, 1034, 3515469202245⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch329 : Numerics.run6 packedNumerics 3 ⟨186646528, 186724637, 1424, 4842703460595⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch330 : Numerics.run6 packedNumerics 3 ⟨153616384, 153657449, 1172, 3985105939815⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch331 : Numerics.run6 packedNumerics 4 ⟨131072, 131219, 152, 3403164765⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 3) (heavy := [(907,907), (991,991), (1087,1087), (997,997), (41,1681), (1051,1051), (1327,1327), (1471,1471), (1093,1093), (1123,1123), (1951,1951), (1033,1033), (1423,1423), (1171,1171)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · subst py
      exact branch317
    · subst py
      exact branch318
    · subst py
      exact branch319
    · subst py
      exact branch320
    · subst py
      exact branch321
    · subst py
      exact branch322
    · subst py
      exact branch323
    · subst py
      exact branch324
    · subst py
      exact branch325
    · subst py
      exact branch326
    · subst py
      exact branch327
    · subst py
      exact branch328
    · subst py
      exact branch329
    · subst py
      exact branch330

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch332 : Numerics.run6 packedNumerics 4 ⟨2686976, 2691293, 164, 3673614945⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch333 : Numerics.run6 packedNumerics 5 ⟨16384, 16511, 80, 22537515⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 4) (heavy := [(157,157), (151,151), (163,163)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · subst py
      exact branch316
    · subst py
      exact branch331
    · subst py
      exact branch332

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch334 : Numerics.run6 packedNumerics 4 ⟨507904, 508915, 488, 8474961495⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch335 : Numerics.run6 packedNumerics 4 ⟨253952, 254309, 380, 6595503915⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch336 : Numerics.run6 packedNumerics 4 ⟨507904, 508801, 440, 7639647015⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch337 : Numerics.run6 packedNumerics 4 ⟨17268736, 17274895, 272, 4716046335⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch338 : Numerics.run6 packedNumerics 4 ⟨18030592, 18039835, 284, 4924874955⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch339 : Numerics.run6 packedNumerics 4 ⟨17649664, 17657365, 278, 4820460645⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch340 : Numerics.run6 packedNumerics 4 ⟨3682304, 3684461, 290, 295840545⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch341 : Numerics.run6 packedNumerics 4 ⟨21078016, 21099595, 332, 5760189435⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch342 : Numerics.run6 packedNumerics 4 ⟨19935232, 19952185, 314, 5446946505⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch343 : Numerics.run6 packedNumerics 4 ⟨26791936, 26836645, 422, 7326404085⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch344 : Numerics.run6 packedNumerics 4 ⟨2031616, 2036485, 608, 10563247695⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch345 : Numerics.run6 packedNumerics 4 ⟨23363584, 23394415, 368, 6386675295⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch346 : Numerics.run6 packedNumerics 4 ⟨29458432, 29513935, 464, 8057304255⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch347 : Numerics.run6 packedNumerics 4 ⟨36696064, 36780865, 578, 10041176145⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch348 : Numerics.run6 packedNumerics 4 ⟨2158592, 2161535, 374, 6491089605⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch349 : Numerics.run6 packedNumerics 4 ⟨29077504, 29131465, 458, 7952889945⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch350 : Numerics.run6 packedNumerics 4 ⟨25268224, 25306765, 398, 6908746845⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch351 : Numerics.run6 packedNumerics 5 ⟨63488, 63745, 62, 17402385⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 4) (heavy := [(487,487), (379,379), (439,439), (271,271), (283,283), (277,277), (17,289), (331,331), (313,313), (421,421), (607,607), (367,367), (463,463), (577,577), (373,373), (457,457), (397,397)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · subst py
      exact branch334
    · subst py
      exact branch335
    · subst py
      exact branch336
    · subst py
      exact branch337
    · subst py
      exact branch338
    · subst py
      exact branch339
    · subst py
      exact branch340
    · subst py
      exact branch341
    · subst py
      exact branch342
    · subst py
      exact branch343
    · subst py
      exact branch344
    · subst py
      exact branch345
    · subst py
      exact branch346
    · subst py
      exact branch347
    · subst py
      exact branch348
    · subst py
      exact branch349
    · subst py
      exact branch350

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch352 : Numerics.run6 packedNumerics 4 ⟨18939904, 18974065, 272, 5179919745⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch353 : Numerics.run6 packedNumerics 4 ⟨13508608, 13512895, 194, 3689020335⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch354 : Numerics.run6 packedNumerics 4 ⟨237568, 238051, 290, 324939615⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch355 : Numerics.run6 packedNumerics 4 ⟨2367488, 2374145, 374, 7129557435⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch356 : Numerics.run6 packedNumerics 4 ⟨14761984, 14773165, 212, 4033074045⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch357 : Numerics.run6 packedNumerics 5 ⟨69632, 70015, 68, 19114095⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 4) (heavy := [(271,271), (193,193), (17,289), (373,373), (211,211)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h
    · subst py
      exact branch352
    · subst py
      exact branch353
    · subst py
      exact branch354
    · subst py
      exact branch355
    · subst py
      exact branch356

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch358 : Numerics.run6 packedNumerics 4 ⟨262144, 263017, 128, 3949200255⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch359 : Numerics.run6 packedNumerics 5 ⟨2048, 2071, 110, 31096065⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 4) (heavy := [(127,127)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch358

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch360 : Numerics.run6 packedNumerics 6 ⟨1024, 1045, 26, 285285⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 5) (heavy := [(73,73), (79,79), (61,61), (67,67), (109,109)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h
    · subst py
      exact branch304
    · subst py
      exact branch333
    · subst py
      exact branch351
    · subst py
      exact branch357
    · subst py
      exact branch359

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch361 : Numerics.remaining6 packedNumerics 6 ⟨2560, 2717, 20, 57057⟩ [(37, 37)] = true := by
  apply Numerics.remaining6_split packedNumerics (k := 6) (heavy := [(31,31), (5,25)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · subst py
      exact branch287
    · subst py
      exact branch360

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch362 : Numerics.run6 packedNumerics 3 ⟨819200000, 819201127, 5000, 46741158703239⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch363 : Numerics.run6 packedNumerics 3 ⟨838860800, 838865887, 5120, 47863170914559⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch364 : Numerics.run6 packedNumerics 3 ⟨20971520, 20971933, 5504, 51453609990783⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch365 : Numerics.run6 packedNumerics 3 ⟨1342177280, 1342283743, 8192, 76586683524351⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch366 : Numerics.run6 packedNumerics 3 ⟨32768000, 32770789, 8600, 80401525042839⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch367 : Numerics.run6 packedNumerics 3 ⟨2097152000, 2097410527, 12800, 119671952439039⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch368 : Numerics.run6 packedNumerics 3 ⟨327680, 327703, 7622, 71257125520581⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch369 : Numerics.run6 packedNumerics 3 ⟨20971520, 20974153, 13184, 123262391515263⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch370 : Numerics.run6 packedNumerics 3 ⟨52428800, 52434931, 11840, 110695854748479⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch371 : Numerics.run6 packedNumerics 3 ⟨52428800, 52435549, 13760, 128648050129599⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch372 : Numerics.run6 packedNumerics 3 ⟨19005440, 19005457, 4988, 46628957482107⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch373 : Numerics.run6 packedNumerics 3 ⟨823132160, 823134079, 5024, 46965561145503⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch374 : Numerics.run6 packedNumerics 3 ⟨826081280, 826083793, 5042, 663857225031⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch375 : Numerics.run6 packedNumerics 3 ⟨831979520, 831983221, 5078, 47470466640597⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch376 : Numerics.run6 packedNumerics 3 ⟨835911680, 835916173, 5102, 47694869082861⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch377 : Numerics.run6 packedNumerics 3 ⟨836894720, 836899411, 5108, 47750969693427⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch378 : Numerics.run6 packedNumerics 3 ⟨837877760, 837882649, 5114, 47807070303993⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch379 : Numerics.run6 packedNumerics 3 ⟨853606400, 853614457, 5210, 48704680073049⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch380 : Numerics.run6 packedNumerics 3 ⟨856555520, 856564171, 5228, 48872981904747⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch381 : Numerics.run6 packedNumerics 3 ⟨857538560, 857547409, 5234, 48929082515313⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch382 : Numerics.run6 packedNumerics 3 ⟨888012800, 888027787, 5420, 50668201442859⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch383 : Numerics.run6 packedNumerics 3 ⟨892928000, 892943977, 5450, 50948704495689⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch384 : Numerics.run6 packedNumerics 4 ⟨163840, 163873, 104, 9350101761⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 3) (heavy := [(4999,4999), (5119,5119), (5503,5503), (8191,8191), (8599,8599), (12799,12799), (7621,7621), (13183,13183), (11839,11839), (13759,13759), (4987,4987), (5023,5023), (71,5041), (5077,5077), (5101,5101), (5107,5107), (5113,5113), (5209,5209), (5227,5227), (5233,5233), (5419,5419), (5449,5449)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · subst py
      exact branch362
    · subst py
      exact branch363
    · subst py
      exact branch364
    · subst py
      exact branch365
    · subst py
      exact branch366
    · subst py
      exact branch367
    · subst py
      exact branch368
    · subst py
      exact branch369
    · subst py
      exact branch370
    · subst py
      exact branch371
    · subst py
      exact branch372
    · subst py
      exact branch373
    · subst py
      exact branch374
    · subst py
      exact branch375
    · subst py
      exact branch376
    · subst py
      exact branch377
    · subst py
      exact branch378
    · subst py
      exact branch379
    · subst py
      exact branch380
    · subst py
      exact branch381
    · subst py
      exact branch382
    · subst py
      exact branch383

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch385 : Numerics.run6 packedNumerics 3 ⟨1310720000, 1310743759, 500, 5752854358251⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch386 : Numerics.run6 packedNumerics 4 ⟨2621440, 2626741, 128, 11528766249⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 3) (heavy := [(499,499)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch385

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch387 : Numerics.run6 packedNumerics 5 ⟨20480, 20683, 44, 90777687⟩ = true := by
  apply Numerics.split6 packedNumerics (k := 4) (heavy := [(103,103), (127,127)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · subst py
      exact branch384
    · subst py
      exact branch386

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch388 : Numerics.run6 packedNumerics 5 ⟨10240, 10439, 74, 154110957⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch389 : Numerics.remaining6 packedNumerics 5 ⟨5120, 5291, 38, 2111109⟩ [(79, 79)] = true := by
  apply Numerics.remaining6_split packedNumerics (k := 5) (heavy := [(43,43), (73,73)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · subst py
      exact branch387
    · subst py
      exact branch388

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch390 : Numerics.remaining6 packedNumerics 4 ⟨409600, 417989, 80, 166777611⟩ [(109, 109)] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch391 : Numerics.remaining6 packedNumerics 3 ⟨4096000, 4141891, 110, 18178759599⟩ [(157, 157)] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch392 : Numerics.remaining6 packedNumerics 2 ⟨8192000, 8231353, 158, 2854065257043⟩ [(313, 313)] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch393 : Numerics.remaining6 packedNumerics 1 ⟨16384000, 16410277, 314, 893322425454459⟩ [(5, 625)] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def branch394 : Numerics.remaining6 packedNumerics 0 ⟨262144, 262145, 626, 4466612127272295⟩ [(2, 262144)] = true := by
  decide +kernel
end Certificates

theorem checkedPath6 : ComponentPath
    (fun k s py => Numerics.remaining6 packedNumerics k s [py] = true) initial path := by
  exact ⟨Certificates.branch1, Certificates.branch2, Certificates.branch7, Certificates.branch11, Certificates.branch88, Certificates.branch361, Certificates.branch389, Certificates.branch390, Certificates.branch391, Certificates.branch392, Certificates.branch393, Certificates.branch394, trivial⟩

end TwelveUPN

end

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hcard
  exact TwelveUPN.known_of_checked6 TenSearch.packedNumerics_valid TwelveUPN.checkedPath6 hn hcard
