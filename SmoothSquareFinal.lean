module

public import SmoothSquareBridge
public import SmoothSquareResidues
public import SmoothPocklington

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
theorem smoothSquareP_prime : smoothSquareP.Prime := by
  by_contra H
  have hn : 1 < smoothSquareP := by decide +kernel
  let r := smoothSquareP.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ smoothSquareP := Nat.minFac_dvd _
  have hs : r^2 ≤ smoothSquareP := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness smoothSquareP r 2 1708 17 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    smoothP2.1 smoothP2.2
  have hF0 : 2^1709 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness smoothSquareP r 3 0 3 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    smoothP3.1 smoothP3.2
  have hF1 : 2^1709*3 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by change _ ∣ r-1 at h1; exact h1)
  have h2 := primePower_dvd_sub_one_of_witness smoothSquareP r 5 0 2 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    smoothP5.1 smoothP5.2
  have hF2 : 2^1709*3*5 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by change _ ∣ r-1 at h2; exact h2)
  have h3 := primePower_dvd_sub_one_of_witness smoothSquareP r 11 0 2 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    smoothP11.1 smoothP11.2
  have hF3 : 2^1709*3*5*11 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF2 (by change _ ∣ r-1 at h3; exact h3)
  have h4 := primePower_dvd_sub_one_of_witness smoothSquareP r 19 0 2 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    smoothP19.1 smoothP19.2
  have hF4 : 2^1709*3*5*11*19 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF3 (by change _ ∣ r-1 at h4; exact h4)
  have h5 := primePower_dvd_sub_one_of_witness smoothSquareP r 61 0 2 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    smoothP61.1 smoothP61.2
  have hF5 : 2^1709*3*5*11*19*61 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF4 (by change _ ∣ r-1 at h5; exact h5)
  have h6 := primePower_dvd_sub_one_of_witness smoothSquareP r 71 0 2 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    smoothP71.1 smoothP71.2
  have hF6 : 2^1709*3*5*11*19*61*71 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF5 (by change _ ∣ r-1 at h6; exact h6)
  have h7 := primePower_dvd_sub_one_of_witness smoothSquareP r 1123 0 2 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    smoothP1123.1 smoothP1123.2
  have hF7 : 2^1709*3*5*11*19*61*71*1123 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF6 (by change _ ∣ r-1 at h7; exact h7)
  let F : Nat := 2^1709*3*5*11*19*61*71*1123
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF7
  have hF : smoothSquareP < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
theorem smoothSquareQ_prime : smoothSquareQ.Prime := by
  by_contra H
  have hn : 1 < smoothSquareQ := by decide +kernel
  let r := smoothSquareQ.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ smoothSquareQ := Nat.minFac_dvd _
  have hs : r^2 ≤ smoothSquareQ := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness smoothSquareQ r 2 1708 7 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    smoothQ2.1 smoothQ2.2
  have hF0 : 2^1709 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness smoothSquareQ r 3 0 2 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    smoothQ3.1 smoothQ3.2
  have hF1 : 2^1709*3 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by change _ ∣ r-1 at h1; exact h1)
  have h2 := primePower_dvd_sub_one_of_witness smoothSquareQ r 5 0 2 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    smoothQ5.1 smoothQ5.2
  have hF2 : 2^1709*3*5 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by change _ ∣ r-1 at h2; exact h2)
  have h3 := primePower_dvd_sub_one_of_witness smoothSquareQ r 11 0 3 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    smoothQ11.1 smoothQ11.2
  have hF3 : 2^1709*3*5*11 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF2 (by change _ ∣ r-1 at h3; exact h3)
  have h4 := primePower_dvd_sub_one_of_witness smoothSquareQ r 19 0 2 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    smoothQ19.1 smoothQ19.2
  have hF4 : 2^1709*3*5*11*19 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF3 (by change _ ∣ r-1 at h4; exact h4)
  have h5 := primePower_dvd_sub_one_of_witness smoothSquareQ r 61 0 2 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    smoothQ61.1 smoothQ61.2
  have hF5 : 2^1709*3*5*11*19*61 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF4 (by change _ ∣ r-1 at h5; exact h5)
  have h6 := primePower_dvd_sub_one_of_witness smoothSquareQ r 71 0 2 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    smoothQ71.1 smoothQ71.2
  have hF6 : 2^1709*3*5*11*19*61*71 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF5 (by change _ ∣ r-1 at h6; exact h6)
  have h7 := primePower_dvd_sub_one_of_witness smoothSquareQ r 1123 0 2 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    smoothQ1123.1 smoothQ1123.2
  have hF7 : 2^1709*3*5*11*19*61*71*1123 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF6 (by change _ ∣ r-1 at h7; exact h7)
  let F : Nat := 2^1709*3*5*11*19*61*71*1123
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF7
  have hF : smoothSquareQ < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
theorem verifiedThroughSmoothSquare : intervalExcluded 2 smoothSquareU :=
  smoothSquareContinuous smoothSquareP_prime smoothSquareQ_prime
theorem gap_at_least_three_through_smooth_square (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ smoothSquareU) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughSmoothSquare xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms gap_at_least_three_through_smooth_square
#print axioms smoothSquareP_prime
#print axioms smoothSquareQ_prime
#print axioms verifiedThroughSmoothSquare
end Erdos287
