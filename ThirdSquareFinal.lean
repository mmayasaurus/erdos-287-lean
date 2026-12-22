module

public import ThirdSquareBridge
public import ThirdSquareResidues
public import SmoothPocklington

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem lastFactorPrime : Nat.Prime 630613 :=
  Nat.prime_def_lt'.mpr ⟨by decide, fun d hlo hhi hd =>
    no_proper_divisor_by_trial 630613 795
      (by decide) (by decide) (by decide +kernel) d hd hlo hhi⟩
theorem thirdSquareP_prime : thirdSquareP.Prime := by
  by_contra H
  have hn : 1 < thirdSquareP := by decide +kernel
  let r := thirdSquareP.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ thirdSquareP := Nat.minFac_dvd _
  have hs : r^2 ≤ thirdSquareP := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness thirdSquareP r 2 1714 13 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    thirdP2.1 thirdP2.2
  have hF0 : 2^1715 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness thirdSquareP r 3 0 2 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    thirdP3.1 thirdP3.2
  have hF1 : 2^1715*3 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by exact h1)
  have h2 := primePower_dvd_sub_one_of_witness thirdSquareP r 5 0 2 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    thirdP5.1 thirdP5.2
  have hF2 : 2^1715*3*5 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by exact h2)
  have h3 := primePower_dvd_sub_one_of_witness thirdSquareP r 67 0 2 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    thirdP67.1 thirdP67.2
  have hF3 : 2^1715*3*5*67 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF2 (by exact h3)
  have h4 := primePower_dvd_sub_one_of_witness thirdSquareP r 630613 0 2 1800
    hn hr lastFactorPrime hd (by decide +kernel) (by decide +kernel)
    thirdP630613.1 thirdP630613.2
  have hF4 : 2^1715*3*5*67*630613 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF3 (by exact h4)
  let F : Nat := 2^1715*3*5*67*630613
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF4
  have hF : thirdSquareP < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
theorem thirdSquareQ_prime : thirdSquareQ.Prime := by
  by_contra H
  have hn : 1 < thirdSquareQ := by decide +kernel
  let r := thirdSquareQ.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ thirdSquareQ := Nat.minFac_dvd _
  have hs : r^2 ≤ thirdSquareQ := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness thirdSquareQ r 2 1714 7 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    thirdQ2.1 thirdQ2.2
  have hF0 : 2^1715 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness thirdSquareQ r 3 0 2 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    thirdQ3.1 thirdQ3.2
  have hF1 : 2^1715*3 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by exact h1)
  have h2 := primePower_dvd_sub_one_of_witness thirdSquareQ r 5 0 2 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    thirdQ5.1 thirdQ5.2
  have hF2 : 2^1715*3*5 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by exact h2)
  have h3 := primePower_dvd_sub_one_of_witness thirdSquareQ r 67 0 2 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    thirdQ67.1 thirdQ67.2
  have hF3 : 2^1715*3*5*67 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF2 (by exact h3)
  have h4 := primePower_dvd_sub_one_of_witness thirdSquareQ r 630613 0 2 3600
    hn hr lastFactorPrime hd (by decide +kernel) (by decide +kernel)
    thirdQ630613.1 thirdQ630613.2
  have hF4 : 2^1715*3*5*67*630613 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF3 (by exact h4)
  let F : Nat := 2^1715*3*5*67*630613
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF4
  have hF : thirdSquareQ < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
theorem verifiedThroughThirdSquare : intervalExcluded 2 thirdSquareU :=
  thirdSquareContinuous thirdSquareP_prime thirdSquareQ_prime
theorem gap_at_least_three_through_third_square (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ thirdSquareU) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughThirdSquare xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms gap_at_least_three_through_third_square
#print axioms thirdSquareP_prime
#print axioms thirdSquareQ_prime
#print axioms verifiedThroughThirdSquare
end Erdos287
