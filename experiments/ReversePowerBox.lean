module
public import PowerRowCompatibility
public import ResidueDP
public import CompactPrime
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
private theorem revPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime5 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime11 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2, 2, 3, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime3 ((PrimeFactors.cons revPrime5 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime13421 : IsPrimeNat 13421 :=
  primeNatOfCompact 13421 10 14 [2, 2, 5, 11, 61] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime5 ((PrimeFactors.cons revPrime11 ((PrimeFactors.cons revPrime61 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime80527 : IsPrimeNat 80527 :=
  primeNatOfCompact 80527 3 17 [2, 3, 13421] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime3 ((PrimeFactors.cons revPrime13421 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime322109 : IsPrimeNat 322109 :=
  primeNatOfCompact 322109 2 19 [2, 2, 80527] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime80527 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2, 2, 2, 2] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2, 3, 11] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime3 ((PrimeFactors.cons revPrime11 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime269 : IsPrimeNat 269 :=
  primeNatOfCompact 269 2 9 [2, 2, 67] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime67 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime401 : IsPrimeNat 401 :=
  primeNatOfCompact 401 3 9 [2, 2, 2, 2, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime5 ((PrimeFactors.cons revPrime5 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime4813 : IsPrimeNat 4813 :=
  primeNatOfCompact 4813 2 13 [2, 2, 3, 401] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime3 ((PrimeFactors.cons revPrime401 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime115513 : IsPrimeNat 115513 :=
  primeNatOfCompact 115513 5 17 [2, 2, 2, 3, 4813] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime3 ((PrimeFactors.cons revPrime4813 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime25355565553 : IsPrimeNat 25355565553 :=
  primeNatOfCompact 25355565553 5 35 [2, 2, 2, 2, 3, 17, 269, 115513] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime3 ((PrimeFactors.cons revPrime17 ((PrimeFactors.cons revPrime269 ((PrimeFactors.cons revPrime115513 (PrimeFactors.nil)))))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime196014140753070649 : IsPrimeNat 196014140753070649 :=
  primeNatOfCompact 196014140753070649 17 58 [2, 2, 2, 3, 322109, 25355565553] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime3 ((PrimeFactors.cons revPrime322109 ((PrimeFactors.cons revPrime25355565553 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime3 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime251 : IsPrimeNat 251 :=
  primeNatOfCompact 251 6 8 [2, 5, 5, 5] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime5 ((PrimeFactors.cons revPrime5 ((PrimeFactors.cons revPrime5 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime503 : IsPrimeNat 503 :=
  primeNatOfCompact 503 5 9 [2, 251] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime251 (PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime3019 : IsPrimeNat 3019 :=
  primeNatOfCompact 3019 2 12 [2, 3, 503] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime3 ((PrimeFactors.cons revPrime503 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime301901 : IsPrimeNat 301901 :=
  primeNatOfCompact 301901 2 19 [2, 2, 5, 5, 3019] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime5 ((PrimeFactors.cons revPrime5 ((PrimeFactors.cons revPrime3019 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime3 ((PrimeFactors.cons revPrime3 (PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime163 : IsPrimeNat 163 :=
  primeNatOfCompact 163 2 8 [2, 3, 3, 3, 3] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime3 ((PrimeFactors.cons revPrime3 ((PrimeFactors.cons revPrime3 ((PrimeFactors.cons revPrime3 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime2609 : IsPrimeNat 2609 :=
  primeNatOfCompact 2609 3 12 [2, 2, 2, 2, 163] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime163 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime3271687 : IsPrimeNat 3271687 :=
  primeNatOfCompact 3271687 3 22 [2, 3, 11, 19, 2609] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime3 ((PrimeFactors.cons revPrime11 ((PrimeFactors.cons revPrime19 ((PrimeFactors.cons revPrime2609 (PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime414844742334541 : IsPrimeNat 414844742334541 :=
  primeNatOfCompact 414844742334541 2 49 [2, 2, 3, 5, 7, 301901, 3271687] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime3 ((PrimeFactors.cons revPrime5 ((PrimeFactors.cons revPrime7 ((PrimeFactors.cons revPrime301901 ((PrimeFactors.cons revPrime3271687 (PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime7467205362021739 : IsPrimeNat 7467205362021739 :=
  primeNatOfCompact 7467205362021739 3 53 [2, 3, 3, 414844742334541] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime3 ((PrimeFactors.cons revPrime3 ((PrimeFactors.cons revPrime414844742334541 (PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem revPrime1344096965163913021 : IsPrimeNat 1344096965163913021 :=
  primeNatOfCompact 1344096965163913021 6 61 [2, 2, 3, 3, 5, 7467205362021739] (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo ((PrimeFactors.cons primeNatTwo ((PrimeFactors.cons revPrime3 ((PrimeFactors.cons revPrime3 ((PrimeFactors.cons revPrime5 ((PrimeFactors.cons revPrime7467205362021739 (PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem confined_power_row_absent (p t A a K : Nat) (xs : List Nat)
    (hp : 1 < p) (prime : ∀ r, r ∣ p → 1 < r → r < p → False)
    (hg : smallGaps xs) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hcover : ∀ d ∈ xs, p^(t+1) ∣ d → d / p^(t+1) ∈ List.range' a K)
    (hweights : ∀ k ∈ List.range' a K, k ∣ A ∧ 0 < A/k)
    (hbudget : ((List.range' a K).map (fun k => A/k)).sum < p) :
    ∀ d ∈ xs, ¬ p^(t+1) ∣ d := by
  let H := p^(t+1)
  let ks := (xs.filter (fun d => decide (H ∣ d))).map (fun d => d/H)
  have hrow := confined_power_row_choices p t A a K xs hp prime hg hpos he hcover
    (fun k hk => (hweights k hk).1)
  have sub := choices_sublist hrow.1
  have sum_le (l r : List Nat) (h : l.Sublist r) : l.sum ≤ r.sum := by
    induction h with
    | slnil => simp
    | cons a h ih => simp only [List.sum_cons]; omega
    | cons_cons a h ih => simp only [List.sum_cons]; omega
  have hb := Nat.lt_of_le_of_lt (sum_le _ _ (sub.map (fun k => A/k))) hbudget
  have hz := Nat.mod_eq_zero_of_dvd hrow.2
  rw [Nat.mod_eq_of_lt hb] at hz
  intro d hd hv
  have hk : d/H ∈ ks := List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨hd,decide_eq_true hv⟩,rfl⟩
  have hpositive := (hweights _ (hcover d hd hv)).2
  change 0 < A/(d/H) at hpositive
  have hm : A/(d/H) ∈ ks.map (fun k => A/k) := List.mem_map.mpr ⟨d/H,hk,rfl⟩
  have hle := sum_le [A/(d/H)] (ks.map (fun k => A/k)) (List.singleton_sublist.mpr hm)
  change (ks.map (fun k => A/k)).sum = 0 at hz
  simp at hle
  omega
theorem reverse_middle_certificate : ∀ ks ∈ choices [5,6,7,8,9,10,11,12],
    23 ∣ (ks.map (fun k : Nat => 27720/k)).sum → 7 ∈ ks → 8 ∉ ks := by
  have ok : (choices [5,6,7,8,9,10,11,12]).all
      (fun ks => !(decide (23 ∣ (ks.map (fun k : Nat => 27720/k)).sum) &&
          ks.contains 7 && ks.contains 8)) = true := by decide +kernel
  intro ks hm hd h7 h8
  have h := (List.all_eq_true.mp ok) ks hm
  simp [hd,h7,h8] at h
theorem reverse_three_rows_box (xs : List Nat)
    (hg : smallGaps xs) (hlo : ∀ d ∈ xs, 2016145447745869533 ≤ d) (hhi : ∀ d ∈ xs, d ≤ 6552472705174075978)
    (hl : ∃ d ∈ xs, d ≤ 3528254533555271681) (hr : ∃ d ∈ xs, 4032290895491739064 ≤ d)
    (he : numer xs = denom xs) : False := by
  have hp : ∀ d ∈ xs, 0 < d := fun d hd => by have := hlo d hd; omega
  have cover (p a K : Nat) (hpa : p*(a-1) < 2016145447745869533) (hpk : 6552472705174075978 < p*(a+K)) (hp' : 0 < p)
      (d : Nat) (hd : d ∈ xs) (dvd : p ∣ d) : d/p ∈ List.range' a K := by
    have h1 := hlo d hd
    have h2 := hhi d hd
    have h3 := Nat.div_mul_cancel dvd
    have low : a ≤ d/p := by
      apply Nat.le_of_not_gt
      intro h
      have hl : d/p ≤ a-1 := by omega
      have hmul := Nat.mul_le_mul_left p hl
      rw [Nat.mul_comm p (d/p), h3] at hmul
      omega
    have high : d/p < a+K := (Nat.div_lt_iff_lt_mul hp').2 (by simpa [Nat.mul_comm] using (Nat.lt_of_le_of_lt h2 hpk))
    exact List.mem_range'.mpr ⟨d/p-a,by omega,by omega⟩

  have hx := confined_power_row_absent 196014140753070649 0 144403552893600 11 23 xs
    revPrime196014140753070649.1 revPrime196014140753070649.2 hg hp he
    (by simpa using cover 196014140753070649 11 23 (by decide) (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  have hy := confined_power_row_absent 1344096965163913021 0 12 2 3 xs
    revPrime1344096965163913021.1 revPrime1344096965163913021.2 hg hp he
    (by simpa using cover 1344096965163913021 2 3 (by decide) (by decide) (by decide)) (by decide +kernel) (by decide +kernel)
  have hm := confined_power_row_choices 23 12 27720 5 8 xs revPrime23.1 revPrime23.2 hg hp he
    (by simpa using cover 504036361936467383 5 8 (by decide) (by decide) (by decide)) (by decide +kernel)
  have hs : 3528254533555271682 ∉ xs := by
    intro hd
    exact hx _ hd (by decide)
  have ht : 3528254533555271681 ∈ xs := by
    by_cases h : 3528254533555271681 ∈ xs
    · exact h
    · exfalso
      obtain ⟨l,hlm,hll⟩ := hl
      obtain ⟨r,hrm,hrr⟩ := hr
      exact no_internal_two_omissions xs 3528254533555271681 hg ⟨l,hlm,by have : l ≠ 3528254533555271681 := fun e => h (e ▸ hlm); omega⟩
        ⟨r,hrm,by omega⟩ h hs
  have hu : 4032290895491739064 ∉ xs := by
    intro h
    apply reverse_middle_certificate _ hm.1 hm.2
      ((confined_row_mem_iff xs 504036361936467383 7 (by decide)).2 ht)
    exact (confined_row_mem_iff xs 504036361936467383 8 (by decide)).2 h
  have hv : 4032290895491739063 ∉ xs := by
    intro hd
    exact hy _ hd (by decide)
  obtain ⟨l,hlm,hll⟩ := hl
  obtain ⟨r,hrm,hrr⟩ := hr
  exact no_internal_two_omissions xs 4032290895491739063 hg ⟨l,hlm,by omega⟩
    ⟨r,hrm,by have : r ≠ 4032290895491739064 := fun e => hu (e ▸ hrm); omega⟩ hv hu
#print axioms confined_power_row_absent
#print axioms reverse_three_rows_box
end Erdos287
