module

public import SuccessorSquareBridge
public import SuccessorSquareResidues
public import SmoothPocklington

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem lastFactorPrime : Nat.Prime 14127637 :=
  Nat.prime_def_lt'.mpr ⟨by decide, fun d hlo hhi hd =>
    no_proper_divisor_by_trial 14127637 3759
      (by decide) (by decide) (by decide +kernel) d hd hlo hhi⟩
theorem successorSquareP_prime : successorSquareP.Prime := by
  by_contra H
  have hn : 1 < successorSquareP := by decide +kernel
  let r := successorSquareP.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ successorSquareP := Nat.minFac_dvd _
  have hs : r^2 ≤ successorSquareP := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness successorSquareP r 2 1713 3 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    successorP2.1 successorP2.2
  have hF0 : 2^1714 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness successorSquareP r 5 0 2 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    successorP5.1 successorP5.2
  have hF1 : 2^1714*5 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by exact h1)
  have h2 := primePower_dvd_sub_one_of_witness successorSquareP r 11 0 2 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    successorP11.1 successorP11.2
  have hF2 : 2^1714*5*11 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by exact h2)
  have h3 := primePower_dvd_sub_one_of_witness successorSquareP r 14127637 0 2 1800
    hn hr lastFactorPrime hd (by decide +kernel) (by decide +kernel)
    successorP14127637.1 successorP14127637.2
  have hF3 : 2^1714*5*11*14127637 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF2 (by exact h3)
  let F : Nat := 2^1714*5*11*14127637
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF3
  have hF : successorSquareP < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
theorem successorSquareQ_prime : successorSquareQ.Prime := by
  by_contra H
  have hn : 1 < successorSquareQ := by decide +kernel
  let r := successorSquareQ.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ successorSquareQ := Nat.minFac_dvd _
  have hs : r^2 ≤ successorSquareQ := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness successorSquareQ r 2 1713 7 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    successorQ2.1 successorQ2.2
  have hF0 : 2^1714 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness successorSquareQ r 5 0 5 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    successorQ5.1 successorQ5.2
  have hF1 : 2^1714*5 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by exact h1)
  have h2 := primePower_dvd_sub_one_of_witness successorSquareQ r 11 0 3 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    successorQ11.1 successorQ11.2
  have hF2 : 2^1714*5*11 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by exact h2)
  have h3 := primePower_dvd_sub_one_of_witness successorSquareQ r 14127637 0 2 3600
    hn hr lastFactorPrime hd (by decide +kernel) (by decide +kernel)
    successorQ14127637.1 successorQ14127637.2
  have hF3 : 2^1714*5*11*14127637 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF2 (by exact h3)
  let F : Nat := 2^1714*5*11*14127637
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF3
  have hF : successorSquareQ < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
theorem verifiedThroughSuccessorSquare : intervalExcluded 2 successorSquareU :=
  successorSquareContinuous successorSquareP_prime successorSquareQ_prime
theorem gap_at_least_three_through_successor_square (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ successorSquareU) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughSuccessorSquare xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms gap_at_least_three_through_successor_square
#print axioms successorSquareP_prime
#print axioms successorSquareQ_prime
#print axioms verifiedThroughSuccessorSquare
end Erdos287
