import OMAReductions.R_oeis_a117846_R3

-- OEIS A117846. seqB n k is b(k+1), in particular index 408 means b(409).
open OMA.S_oeis_a117846
namespace FiniteSeeds

private def trajectory (x k : ℕ) : ℕ :=
  Nat.rec x (fun i y => y + y % (i+1)) k

private lemma same (n k : ℕ) : trajectory (2*n-1) k = seqB n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change trajectory (2*n-1) k + trajectory (2*n-1) k%(k+1) = _
    rw [ih,seqB]

private def good (n : ℕ) : Bool :=
  let x := trajectory (2*n-1) 408
  decide (x > 41000) || x % 410 == 0

private def check (start count : ℕ) : Bool :=
  Nat.rec true (fun i b => b && good (start+i)) count

private def Slice (start count : ℕ) : Prop :=
  ∀ n : ℕ, start ≤ n → n < start+count → seqB n 408 ≤ 41000 → seqB n 408 % 410 = 0

private lemma checked {start count : ℕ} (h : check start count = true) : Slice start count := by
  intro n lo hi
  induction count with
  | zero => omega
  | succ i ih =>
    change (check start i && good (start+i)) = true at h
    rw [Bool.and_eq_true] at h
    by_cases last : n = start+i
    · have g := h.2
      simp only [good, same, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,← last] at g
      omega
    · exact ih h.1 (by omega)

-- Split contiguous intervals so each independent kernel computation stays small.
private lemma join {s a b : ℕ} (h : Slice s a) (e : Slice (s+a) b) : Slice s (a+b) := by
  intro n lo hi
  by_cases lt : n < s+a
  · exact h n lo lt
  · exact e n (by omega) (by omega)

private lemma b0 : Slice 1 101 := checked (by decide +kernel)
private lemma b1 : Slice 102 101 := checked (by decide +kernel)
private lemma b2 : Slice 203 101 := checked (by decide +kernel)
private lemma b3 : Slice 304 101 := checked (by decide +kernel)
private lemma b4 : Slice 405 101 := checked (by decide +kernel)
private lemma b5 : Slice 506 101 := checked (by decide +kernel)
private lemma b6 : Slice 607 101 := checked (by decide +kernel)
private lemma b7 : Slice 708 101 := checked (by decide +kernel)
private lemma b8 : Slice 809 101 := checked (by decide +kernel)
private lemma b9 : Slice 910 101 := checked (by decide +kernel)
private lemma b10 : Slice 1011 101 := checked (by decide +kernel)
private lemma b11 : Slice 1112 101 := checked (by decide +kernel)
private lemma b12 : Slice 1213 101 := checked (by decide +kernel)
private lemma b13 : Slice 1314 101 := checked (by decide +kernel)
private lemma b14 : Slice 1415 101 := checked (by decide +kernel)
private lemma b15 : Slice 1516 101 := checked (by decide +kernel)
private lemma b16 : Slice 1617 101 := checked (by decide +kernel)
private lemma b17 : Slice 1718 101 := checked (by decide +kernel)
private lemma b18 : Slice 1819 101 := checked (by decide +kernel)
private lemma b19 : Slice 1920 101 := checked (by decide +kernel)
private lemma b20 : Slice 2021 101 := checked (by decide +kernel)
private lemma b21 : Slice 2122 101 := checked (by decide +kernel)
private lemma b22 : Slice 2223 101 := checked (by decide +kernel)
private lemma b23 : Slice 2324 101 := checked (by decide +kernel)
private lemma b24 : Slice 2425 101 := checked (by decide +kernel)
private lemma b25 : Slice 2526 101 := checked (by decide +kernel)
private lemma b26 : Slice 2627 101 := checked (by decide +kernel)
private lemma b27 : Slice 2728 101 := checked (by decide +kernel)
private lemma b28 : Slice 2829 101 := checked (by decide +kernel)
private lemma b29 : Slice 2930 101 := checked (by decide +kernel)
private lemma b30 : Slice 3031 101 := checked (by decide +kernel)
private lemma b31 : Slice 3132 101 := checked (by decide +kernel)
private lemma b32 : Slice 3233 101 := checked (by decide +kernel)
private lemma b33 : Slice 3334 101 := checked (by decide +kernel)
private lemma b34 : Slice 3435 101 := checked (by decide +kernel)
private lemma b35 : Slice 3536 101 := checked (by decide +kernel)
private lemma b36 : Slice 3637 101 := checked (by decide +kernel)
private lemma b37 : Slice 3738 101 := checked (by decide +kernel)
private lemma b38 : Slice 3839 101 := checked (by decide +kernel)
private lemma b39 : Slice 3940 101 := checked (by decide +kernel)
private lemma b40 : Slice 4041 101 := checked (by decide +kernel)
private lemma b41 : Slice 4142 101 := checked (by decide +kernel)
private lemma b42 : Slice 4243 101 := checked (by decide +kernel)
private lemma b43 : Slice 4344 101 := checked (by decide +kernel)
private lemma b44 : Slice 4445 101 := checked (by decide +kernel)
private lemma b45 : Slice 4546 101 := checked (by decide +kernel)
private lemma b46 : Slice 4647 101 := checked (by decide +kernel)
private lemma b47 : Slice 4748 101 := checked (by decide +kernel)
private lemma b48 : Slice 4849 101 := checked (by decide +kernel)
private lemma b49 : Slice 4950 101 := checked (by decide +kernel)
private lemma b50 : Slice 5051 101 := checked (by decide +kernel)
private lemma b51 : Slice 5152 101 := checked (by decide +kernel)
private lemma b52 : Slice 5253 101 := checked (by decide +kernel)
private lemma b53 : Slice 5354 101 := checked (by decide +kernel)
private lemma b54 : Slice 5455 101 := checked (by decide +kernel)
private lemma b55 : Slice 5556 101 := checked (by decide +kernel)
private lemma b56 : Slice 5657 101 := checked (by decide +kernel)
private lemma b57 : Slice 5758 101 := checked (by decide +kernel)
private lemma b58 : Slice 5859 101 := checked (by decide +kernel)
private lemma b59 : Slice 5960 101 := checked (by decide +kernel)
private lemma b60 : Slice 6061 101 := checked (by decide +kernel)
private lemma b61 : Slice 6162 101 := checked (by decide +kernel)
private lemma b62 : Slice 6263 101 := checked (by decide +kernel)
private lemma b63 : Slice 6364 101 := checked (by decide +kernel)
private lemma b64 : Slice 6465 101 := checked (by decide +kernel)
private lemma b65 : Slice 6566 101 := checked (by decide +kernel)
private lemma b66 : Slice 6667 101 := checked (by decide +kernel)
private lemma b67 : Slice 6768 101 := checked (by decide +kernel)
private lemma b68 : Slice 6869 101 := checked (by decide +kernel)
private lemma b69 : Slice 6970 101 := checked (by decide +kernel)
private lemma b70 : Slice 7071 101 := checked (by decide +kernel)
private lemma b71 : Slice 7172 101 := checked (by decide +kernel)
private lemma b72 : Slice 7273 101 := checked (by decide +kernel)
private lemma b73 : Slice 7374 101 := checked (by decide +kernel)
private lemma b74 : Slice 7475 101 := checked (by decide +kernel)
private lemma b75 : Slice 7576 101 := checked (by decide +kernel)
private lemma b76 : Slice 7677 101 := checked (by decide +kernel)
private lemma b77 : Slice 7778 101 := checked (by decide +kernel)
private lemma b78 : Slice 7879 101 := checked (by decide +kernel)
private lemma b79 : Slice 7980 101 := checked (by decide +kernel)
private lemma b80 : Slice 8081 101 := checked (by decide +kernel)
private lemma b81 : Slice 8182 101 := checked (by decide +kernel)
private lemma b82 : Slice 8283 101 := checked (by decide +kernel)
private lemma b83 : Slice 8384 101 := checked (by decide +kernel)
private lemma b84 : Slice 8485 101 := checked (by decide +kernel)
private lemma b85 : Slice 8586 101 := checked (by decide +kernel)
private lemma b86 : Slice 8687 101 := checked (by decide +kernel)
private lemma b87 : Slice 8788 101 := checked (by decide +kernel)
private lemma b88 : Slice 8889 101 := checked (by decide +kernel)
private lemma b89 : Slice 8990 101 := checked (by decide +kernel)
private lemma b90 : Slice 9091 101 := checked (by decide +kernel)
private lemma b91 : Slice 9192 101 := checked (by decide +kernel)
private lemma b92 : Slice 9293 101 := checked (by decide +kernel)
private lemma b93 : Slice 9394 101 := checked (by decide +kernel)
private lemma b94 : Slice 9495 101 := checked (by decide +kernel)
private lemma b95 : Slice 9596 101 := checked (by decide +kernel)
private lemma b96 : Slice 9697 101 := checked (by decide +kernel)
private lemma b97 : Slice 9798 101 := checked (by decide +kernel)
private lemma b98 : Slice 9899 101 := checked (by decide +kernel)
private lemma b99 : Slice 10000 101 := checked (by decide +kernel)

private lemma all_seeds : Slice 1 10100 :=
  (join (join (join (join (join (join b0 (join b1 b2)) (join b3 (join b4 b5)))
          (join (join b6 (join b7 b8)) (join b9 (join b10 b11))))
      (join (join (join b12 (join b13 b14)) (join b15 (join b16 b17)))
        (join (join b18 (join b19 b20)) (join (join b21 b22) (join b23 b24)))))
    (join (join (join (join b25 (join b26 b27)) (join b28 (join b29 b30)))
          (join (join b31 (join b32 b33)) (join b34 (join b35 b36))))
      (join (join (join b37 (join b38 b39)) (join b40 (join b41 b42)))
        (join (join b43 (join b44 b45)) (join (join b46 b47) (join b48 b49))))))
  (join (join (join (join (join b50 (join b51 b52)) (join b53 (join b54 b55)))
          (join (join b56 (join b57 b58)) (join b59 (join b60 b61))))
      (join (join (join b62 (join b63 b64)) (join b65 (join b66 b67)))
        (join (join b68 (join b69 b70)) (join (join b71 b72) (join b73 b74)))))
    (join (join (join (join b75 (join b76 b77)) (join b78 (join b79 b80)))
          (join (join b81 (join b82 b83)) (join b84 (join b85 b86))))
      (join (join (join b87 (join b88 b89)) (join b90 (join b91 b92)))
        (join (join b93 (join b94 b95)) (join (join b96 b97) (join b98 b99)))))))

end FiniteSeeds

open FiniteSeeds

theorem OMA.solution : OMA.R_oeis_a117846_R3.H1 := by
  intro n lo hi
  exact all_seeds n lo (by omega)
