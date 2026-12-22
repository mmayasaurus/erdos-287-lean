module

public import PowerCertificates
public import SmoothPocklington

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def recovery4P : Nat := 14311945 * 2^1724 + 1
def recovery4Q : Nat := (recovery4P^2+1)/2
private theorem recovery4Leaf5 : Nat.Prime 5 :=
  Nat.prime_def_lt'.mpr ⟨by decide, fun d hlo hhi hd =>
    no_proper_divisor_by_trial 5 3
      (by decide) (by decide) (by decide +kernel) d hd hlo hhi⟩
private theorem recovery4Leaf179 : Nat.Prime 179 :=
  Nat.prime_def_lt'.mpr ⟨by decide, fun d hlo hhi hd =>
    no_proper_divisor_by_trial 179 14
      (by decide) (by decide) (by decide +kernel) d hd hlo hhi⟩
private theorem recovery4Leaf15991 : Nat.Prime 15991 :=
  Nat.prime_def_lt'.mpr ⟨by decide, fun d hlo hhi hd =>
    no_proper_divisor_by_trial 15991 127
      (by decide) (by decide) (by decide +kernel) d hd hlo hhi⟩
private theorem recovery4PW0 :
    powModFuel 3 recovery4P 1800 (recovery4P-1) = 1 ∧
    Nat.gcd ((powModFuel 3 recovery4P 1800 ((recovery4P-1)/2) + recovery4P)-1) recovery4P = 1 := by decide +kernel
private theorem recovery4PW1 :
    powModFuel 2 recovery4P 1800 (recovery4P-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery4P 1800 ((recovery4P-1)/5) + recovery4P)-1) recovery4P = 1 := by decide +kernel
private theorem recovery4PW2 :
    powModFuel 2 recovery4P 1800 (recovery4P-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery4P 1800 ((recovery4P-1)/179) + recovery4P)-1) recovery4P = 1 := by decide +kernel
private theorem recovery4PW3 :
    powModFuel 2 recovery4P 1800 (recovery4P-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery4P 1800 ((recovery4P-1)/15991) + recovery4P)-1) recovery4P = 1 := by decide +kernel
theorem recovery4P_prime : recovery4P.Prime := by
  by_contra H
  have hn : 1 < recovery4P := by decide +kernel
  let r := recovery4P.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ recovery4P := Nat.minFac_dvd _
  have hs : r^2 ≤ recovery4P := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness recovery4P r 2 1723 3 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    recovery4PW0.1 recovery4PW0.2
  have hF0 : 2^1724 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness recovery4P r 5 0 2 1800
    hn hr recovery4Leaf5 hd (by decide +kernel) (by decide +kernel)
    recovery4PW1.1 recovery4PW1.2
  have hF1 : 2^1724*5 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by exact h1)
  have h2 := primePower_dvd_sub_one_of_witness recovery4P r 179 0 2 1800
    hn hr recovery4Leaf179 hd (by decide +kernel) (by decide +kernel)
    recovery4PW2.1 recovery4PW2.2
  have hF2 : 2^1724*5*179 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by exact h2)
  have h3 := primePower_dvd_sub_one_of_witness recovery4P r 15991 0 2 1800
    hn hr recovery4Leaf15991 hd (by decide +kernel) (by decide +kernel)
    recovery4PW3.1 recovery4PW3.2
  have hF3 : 2^1724*5*179*15991 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF2 (by exact h3)
  let F : Nat := 2^1724*5*179*15991
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF3
  have hF : recovery4P < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
#print axioms recovery4P_prime
private theorem recovery4QW0 :
    powModFuel 7 recovery4Q 3600 (recovery4Q-1) = 1 ∧
    Nat.gcd ((powModFuel 7 recovery4Q 3600 ((recovery4Q-1)/2) + recovery4Q)-1) recovery4Q = 1 := by decide +kernel
private theorem recovery4QW1 :
    powModFuel 3 recovery4Q 3600 (recovery4Q-1) = 1 ∧
    Nat.gcd ((powModFuel 3 recovery4Q 3600 ((recovery4Q-1)/5) + recovery4Q)-1) recovery4Q = 1 := by decide +kernel
private theorem recovery4QW2 :
    powModFuel 2 recovery4Q 3600 (recovery4Q-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery4Q 3600 ((recovery4Q-1)/179) + recovery4Q)-1) recovery4Q = 1 := by decide +kernel
private theorem recovery4QW3 :
    powModFuel 2 recovery4Q 3600 (recovery4Q-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery4Q 3600 ((recovery4Q-1)/15991) + recovery4Q)-1) recovery4Q = 1 := by decide +kernel
theorem recovery4Q_prime : recovery4Q.Prime := by
  by_contra H
  have hn : 1 < recovery4Q := by decide +kernel
  let r := recovery4Q.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ recovery4Q := Nat.minFac_dvd _
  have hs : r^2 ≤ recovery4Q := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness recovery4Q r 2 1723 7 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    recovery4QW0.1 recovery4QW0.2
  have hF0 : 2^1724 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness recovery4Q r 5 0 3 3600
    hn hr recovery4Leaf5 hd (by decide +kernel) (by decide +kernel)
    recovery4QW1.1 recovery4QW1.2
  have hF1 : 2^1724*5 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by exact h1)
  have h2 := primePower_dvd_sub_one_of_witness recovery4Q r 179 0 2 3600
    hn hr recovery4Leaf179 hd (by decide +kernel) (by decide +kernel)
    recovery4QW2.1 recovery4QW2.2
  have hF2 : 2^1724*5*179 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by exact h2)
  have h3 := primePower_dvd_sub_one_of_witness recovery4Q r 15991 0 2 3600
    hn hr recovery4Leaf15991 hd (by decide +kernel) (by decide +kernel)
    recovery4QW3.1 recovery4QW3.2
  have hF3 : 2^1724*5*179*15991 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF2 (by exact h3)
  let F : Nat := 2^1724*5*179*15991
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF3
  have hF : recovery4Q < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
#print axioms recovery4Q_prime
end Erdos287
