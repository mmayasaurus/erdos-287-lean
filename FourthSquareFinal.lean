module

public import FourthSquareBridge
public import FourthSquareResidues
public import SmoothPocklington

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem lastFactorPrime : Nat.Prime 557 :=
  Nat.prime_def_lt'.mpr ⟨by decide, fun d hlo hhi hd =>
    no_proper_divisor_by_trial 557 25
      (by decide) (by decide) (by decide +kernel) d hd hlo hhi⟩
theorem fourthSquareP_prime : fourthSquareP.Prime := by
  by_contra H
  have hn : 1 < fourthSquareP := by decide +kernel
  let r := fourthSquareP.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ fourthSquareP := Nat.minFac_dvd _
  have hs : r^2 ≤ fourthSquareP := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness fourthSquareP r 2 1713 3 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    fourthP2.1 fourthP2.2
  have hF0 : 2^1714 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness fourthSquareP r 47 0 2 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    fourthP47.1 fourthP47.2
  have hF1 : 2^1714*47 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by exact h1)
  have h2 := primePower_dvd_sub_one_of_witness fourthSquareP r 151 0 2 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    fourthP151.1 fourthP151.2
  have hF2 : 2^1714*47*151 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by exact h2)
  have h3 := primePower_dvd_sub_one_of_witness fourthSquareP r 523 0 2 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    fourthP523.1 fourthP523.2
  have hF3 : 2^1714*47*151*523 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF2 (by exact h3)
  have h4 := primePower_dvd_sub_one_of_witness fourthSquareP r 557 0 2 1800
    hn hr lastFactorPrime hd (by decide +kernel) (by decide +kernel)
    fourthP557.1 fourthP557.2
  have hF4 : 2^1714*47*151*523*557 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF3 (by exact h4)
  let F : Nat := 2^1714*47*151*523*557
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF4
  have hF : fourthSquareP < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
theorem fourthSquareQ_prime : fourthSquareQ.Prime := by
  by_contra H
  have hn : 1 < fourthSquareQ := by decide +kernel
  let r := fourthSquareQ.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ fourthSquareQ := Nat.minFac_dvd _
  have hs : r^2 ≤ fourthSquareQ := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness fourthSquareQ r 2 1713 7 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    fourthQ2.1 fourthQ2.2
  have hF0 : 2^1714 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness fourthSquareQ r 47 0 2 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    fourthQ47.1 fourthQ47.2
  have hF1 : 2^1714*47 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by exact h1)
  have h2 := primePower_dvd_sub_one_of_witness fourthSquareQ r 151 0 2 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    fourthQ151.1 fourthQ151.2
  have hF2 : 2^1714*47*151 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by exact h2)
  have h3 := primePower_dvd_sub_one_of_witness fourthSquareQ r 523 0 2 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    fourthQ523.1 fourthQ523.2
  have hF3 : 2^1714*47*151*523 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF2 (by exact h3)
  have h4 := primePower_dvd_sub_one_of_witness fourthSquareQ r 557 0 2 3600
    hn hr lastFactorPrime hd (by decide +kernel) (by decide +kernel)
    fourthQ557.1 fourthQ557.2
  have hF4 : 2^1714*47*151*523*557 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF3 (by exact h4)
  let F : Nat := 2^1714*47*151*523*557
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF4
  have hF : fourthSquareQ < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
theorem verifiedThroughFourthSquare : intervalExcluded 2 fourthSquareU :=
  fourthSquareContinuous fourthSquareP_prime fourthSquareQ_prime
theorem gap_at_least_three_through_fourth_square (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ fourthSquareU) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughFourthSquare xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms gap_at_least_three_through_fourth_square
#print axioms fourthSquareP_prime
#print axioms fourthSquareQ_prime
#print axioms verifiedThroughFourthSquare
end Erdos287
