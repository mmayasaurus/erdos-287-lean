module

public import PowerCertificates
public import SmoothPocklington

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def afterSafeP : Nat := 1219463120 * 2^1719 + 1
def afterSafeQ : Nat := (afterSafeP^2+1)/2
private theorem afterSafeLeaf5 : Nat.Prime 5 :=
  Nat.prime_def_lt'.mpr ⟨by decide, fun d hlo hhi hd =>
    no_proper_divisor_by_trial 5 3
      (by decide) (by decide) (by decide +kernel) d hd hlo hhi⟩
private theorem afterSafeLeaf31 : Nat.Prime 31 :=
  Nat.prime_def_lt'.mpr ⟨by decide, fun d hlo hhi hd =>
    no_proper_divisor_by_trial 31 6
      (by decide) (by decide) (by decide +kernel) d hd hlo hhi⟩
private theorem afterSafeLeaf491719 : Nat.Prime 491719 :=
  Nat.prime_def_lt'.mpr ⟨by decide, fun d hlo hhi hd =>
    no_proper_divisor_by_trial 491719 702
      (by decide) (by decide) (by decide +kernel) d hd hlo hhi⟩
private theorem afterSafePW0 :
    powModFuel 3 afterSafeP 1800 (afterSafeP-1) = 1 ∧
    Nat.gcd ((powModFuel 3 afterSafeP 1800 ((afterSafeP-1)/2) + afterSafeP)-1) afterSafeP = 1 := by decide +kernel
private theorem afterSafePW1 :
    powModFuel 2 afterSafeP 1800 (afterSafeP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 afterSafeP 1800 ((afterSafeP-1)/5) + afterSafeP)-1) afterSafeP = 1 := by decide +kernel
private theorem afterSafePW2 :
    powModFuel 2 afterSafeP 1800 (afterSafeP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 afterSafeP 1800 ((afterSafeP-1)/31) + afterSafeP)-1) afterSafeP = 1 := by decide +kernel
private theorem afterSafePW3 :
    powModFuel 2 afterSafeP 1800 (afterSafeP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 afterSafeP 1800 ((afterSafeP-1)/491719) + afterSafeP)-1) afterSafeP = 1 := by decide +kernel
theorem afterSafeP_prime : afterSafeP.Prime := by
  by_contra H
  have hn : 1 < afterSafeP := by decide +kernel
  let r := afterSafeP.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ afterSafeP := Nat.minFac_dvd _
  have hs : r^2 ≤ afterSafeP := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness afterSafeP r 2 1722 3 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    afterSafePW0.1 afterSafePW0.2
  have hF0 : 2^1723 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness afterSafeP r 5 0 2 1800
    hn hr afterSafeLeaf5 hd (by decide +kernel) (by decide +kernel)
    afterSafePW1.1 afterSafePW1.2
  have hF1 : 2^1723*5 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by exact h1)
  have h2 := primePower_dvd_sub_one_of_witness afterSafeP r 31 0 2 1800
    hn hr afterSafeLeaf31 hd (by decide +kernel) (by decide +kernel)
    afterSafePW2.1 afterSafePW2.2
  have hF2 : 2^1723*5*31 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by exact h2)
  have h3 := primePower_dvd_sub_one_of_witness afterSafeP r 491719 0 2 1800
    hn hr afterSafeLeaf491719 hd (by decide +kernel) (by decide +kernel)
    afterSafePW3.1 afterSafePW3.2
  have hF3 : 2^1723*5*31*491719 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF2 (by exact h3)
  let F : Nat := 2^1723*5*31*491719
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF3
  have hF : afterSafeP < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
#print axioms afterSafeP_prime
private theorem afterSafeQW0 :
    powModFuel 7 afterSafeQ 3600 (afterSafeQ-1) = 1 ∧
    Nat.gcd ((powModFuel 7 afterSafeQ 3600 ((afterSafeQ-1)/2) + afterSafeQ)-1) afterSafeQ = 1 := by decide +kernel
private theorem afterSafeQW1 :
    powModFuel 3 afterSafeQ 3600 (afterSafeQ-1) = 1 ∧
    Nat.gcd ((powModFuel 3 afterSafeQ 3600 ((afterSafeQ-1)/5) + afterSafeQ)-1) afterSafeQ = 1 := by decide +kernel
private theorem afterSafeQW2 :
    powModFuel 2 afterSafeQ 3600 (afterSafeQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 afterSafeQ 3600 ((afterSafeQ-1)/31) + afterSafeQ)-1) afterSafeQ = 1 := by decide +kernel
private theorem afterSafeQW3 :
    powModFuel 2 afterSafeQ 3600 (afterSafeQ-1) = 1 ∧
    Nat.gcd ((powModFuel 2 afterSafeQ 3600 ((afterSafeQ-1)/491719) + afterSafeQ)-1) afterSafeQ = 1 := by decide +kernel
theorem afterSafeQ_prime : afterSafeQ.Prime := by
  by_contra H
  have hn : 1 < afterSafeQ := by decide +kernel
  let r := afterSafeQ.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ afterSafeQ := Nat.minFac_dvd _
  have hs : r^2 ≤ afterSafeQ := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness afterSafeQ r 2 1722 7 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    afterSafeQW0.1 afterSafeQW0.2
  have hF0 : 2^1723 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness afterSafeQ r 5 0 3 3600
    hn hr afterSafeLeaf5 hd (by decide +kernel) (by decide +kernel)
    afterSafeQW1.1 afterSafeQW1.2
  have hF1 : 2^1723*5 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by exact h1)
  have h2 := primePower_dvd_sub_one_of_witness afterSafeQ r 31 0 2 3600
    hn hr afterSafeLeaf31 hd (by decide +kernel) (by decide +kernel)
    afterSafeQW2.1 afterSafeQW2.2
  have hF2 : 2^1723*5*31 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by exact h2)
  have h3 := primePower_dvd_sub_one_of_witness afterSafeQ r 491719 0 2 3600
    hn hr afterSafeLeaf491719 hd (by decide +kernel) (by decide +kernel)
    afterSafeQW3.1 afterSafeQW3.2
  have hF3 : 2^1723*5*31*491719 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF2 (by exact h3)
  let F : Nat := 2^1723*5*31*491719
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF3
  have hF : afterSafeQ < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
#print axioms afterSafeQ_prime
end Erdos287
