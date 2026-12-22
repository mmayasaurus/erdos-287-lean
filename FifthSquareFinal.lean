module

public import FifthSquareBridge
public import FifthSquareResidues
public import SmoothPocklington

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private theorem lastFactorPrime : Nat.Prime 220931 :=
  Nat.prime_def_lt'.mpr ⟨by decide, fun d hlo hhi hd =>
    no_proper_divisor_by_trial 220931 471
      (by decide) (by decide) (by decide +kernel) d hd hlo hhi⟩
theorem fifthSquareP_prime : fifthSquareP.Prime := by
  by_contra H
  have hn : 1 < fifthSquareP := by decide +kernel
  let r := fifthSquareP.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ fifthSquareP := Nat.minFac_dvd _
  have hs : r^2 ≤ fifthSquareP := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness fifthSquareP r 2 1716 3 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    fifthP2.1 fifthP2.2
  have hF0 : 2^1717 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness fifthSquareP r 23 0 2 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    fifthP23.1 fifthP23.2
  have hF1 : 2^1717*23 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by exact h1)
  have h2 := primePower_dvd_sub_one_of_witness fifthSquareP r 83 0 2 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    fifthP83.1 fifthP83.2
  have hF2 : 2^1717*23*83 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by exact h2)
  have h3 := primePower_dvd_sub_one_of_witness fifthSquareP r 220931 0 2 1800
    hn hr lastFactorPrime hd (by decide +kernel) (by decide +kernel)
    fifthP220931.1 fifthP220931.2
  have hF3 : 2^1717*23*83*220931 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF2 (by exact h3)
  let F : Nat := 2^1717*23*83*220931
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF3
  have hF : fifthSquareP < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
theorem fifthSquareQ_prime : fifthSquareQ.Prime := by
  by_contra H
  have hn : 1 < fifthSquareQ := by decide +kernel
  let r := fifthSquareQ.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ fifthSquareQ := Nat.minFac_dvd _
  have hs : r^2 ≤ fifthSquareQ := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness fifthSquareQ r 2 1716 11 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    fifthQ2.1 fifthQ2.2
  have hF0 : 2^1717 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness fifthSquareQ r 23 0 2 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    fifthQ23.1 fifthQ23.2
  have hF1 : 2^1717*23 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by exact h1)
  have h2 := primePower_dvd_sub_one_of_witness fifthSquareQ r 83 0 2 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    fifthQ83.1 fifthQ83.2
  have hF2 : 2^1717*23*83 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by exact h2)
  have h3 := primePower_dvd_sub_one_of_witness fifthSquareQ r 220931 0 2 3600
    hn hr lastFactorPrime hd (by decide +kernel) (by decide +kernel)
    fifthQ220931.1 fifthQ220931.2
  have hF3 : 2^1717*23*83*220931 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF2 (by exact h3)
  let F : Nat := 2^1717*23*83*220931
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF3
  have hF : fifthSquareQ < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
theorem verifiedThroughFifthSquare : intervalExcluded 2 fifthSquareU :=
  fifthSquareContinuous fifthSquareP_prime fifthSquareQ_prime
theorem gap_at_least_three_through_fifth_square (xs : List Nat) (M : Nat)
    (hm : xs.max? = some M) (hhi : M ≤ fifthSquareU) (hlen : 2 ≤ xs.length)
    (ho : xs.Pairwise (· < ·)) (hpos : ∀ d ∈ xs, 1 < d) (he : unitSum xs = 1) :
    ∃ (pre post : List Nat) (a b : Nat), xs = pre ++ a :: b :: post ∧ a + 3 ≤ b := by
  apply adjacent_large_gap_of_not_small xs ho
  intro hg
  obtain ⟨hmem,hmax⟩ := List.max?_eq_some_iff.mp hm
  exact verifiedThroughFifthSquare xs M
    ⟨hlen,hpos,hg,(unitSum_one_iff _ (fun d hd => by have := hpos d hd; omega)).mp he⟩
    hmem hmax (hpos M hmem) hhi
#print axioms gap_at_least_three_through_fifth_square
#print axioms fifthSquareP_prime
#print axioms fifthSquareQ_prime
#print axioms verifiedThroughFifthSquare
end Erdos287
