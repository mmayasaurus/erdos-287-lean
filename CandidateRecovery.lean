module

public import PowerCertificates
public import SmoothPocklington

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def recovery1P : Nat := 1377040120 * 2^1716 + 1
def recovery1Q : Nat := (recovery1P^2+1)/2
private theorem recovery1Leaf5 : Nat.Prime 5 :=
  Nat.prime_def_lt'.mpr ⟨by decide, fun d hlo hhi hd =>
    no_proper_divisor_by_trial 5 3
      (by decide) (by decide) (by decide +kernel) d hd hlo hhi⟩
private theorem recovery1Leaf17 : Nat.Prime 17 :=
  Nat.prime_def_lt'.mpr ⟨by decide, fun d hlo hhi hd =>
    no_proper_divisor_by_trial 17 5
      (by decide) (by decide) (by decide +kernel) d hd hlo hhi⟩
private theorem recovery1Leaf149 : Nat.Prime 149 :=
  Nat.prime_def_lt'.mpr ⟨by decide, fun d hlo hhi hd =>
    no_proper_divisor_by_trial 149 13
      (by decide) (by decide) (by decide +kernel) d hd hlo hhi⟩
private theorem recovery1Leaf13591 : Nat.Prime 13591 :=
  Nat.prime_def_lt'.mpr ⟨by decide, fun d hlo hhi hd =>
    no_proper_divisor_by_trial 13591 117
      (by decide) (by decide) (by decide +kernel) d hd hlo hhi⟩
private theorem recovery1PW0 :
    powModFuel 3 recovery1P 1800 (recovery1P-1) = 1 ∧
    Nat.gcd ((powModFuel 3 recovery1P 1800 ((recovery1P-1)/2) + recovery1P)-1) recovery1P = 1 := by decide +kernel
private theorem recovery1PW1 :
    powModFuel 2 recovery1P 1800 (recovery1P-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery1P 1800 ((recovery1P-1)/5) + recovery1P)-1) recovery1P = 1 := by decide +kernel
private theorem recovery1PW2 :
    powModFuel 2 recovery1P 1800 (recovery1P-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery1P 1800 ((recovery1P-1)/17) + recovery1P)-1) recovery1P = 1 := by decide +kernel
private theorem recovery1PW3 :
    powModFuel 2 recovery1P 1800 (recovery1P-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery1P 1800 ((recovery1P-1)/149) + recovery1P)-1) recovery1P = 1 := by decide +kernel
private theorem recovery1PW4 :
    powModFuel 2 recovery1P 1800 (recovery1P-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery1P 1800 ((recovery1P-1)/13591) + recovery1P)-1) recovery1P = 1 := by decide +kernel
theorem recovery1P_prime : recovery1P.Prime := by
  by_contra H
  have hn : 1 < recovery1P := by decide +kernel
  let r := recovery1P.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ recovery1P := Nat.minFac_dvd _
  have hs : r^2 ≤ recovery1P := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness recovery1P r 2 1718 3 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    recovery1PW0.1 recovery1PW0.2
  have hF0 : 2^1719 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness recovery1P r 5 0 2 1800
    hn hr recovery1Leaf5 hd (by decide +kernel) (by decide +kernel)
    recovery1PW1.1 recovery1PW1.2
  have hF1 : 2^1719*5 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by exact h1)
  have h2 := primePower_dvd_sub_one_of_witness recovery1P r 17 0 2 1800
    hn hr recovery1Leaf17 hd (by decide +kernel) (by decide +kernel)
    recovery1PW2.1 recovery1PW2.2
  have hF2 : 2^1719*5*17 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by exact h2)
  have h3 := primePower_dvd_sub_one_of_witness recovery1P r 149 0 2 1800
    hn hr recovery1Leaf149 hd (by decide +kernel) (by decide +kernel)
    recovery1PW3.1 recovery1PW3.2
  have hF3 : 2^1719*5*17*149 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF2 (by exact h3)
  have h4 := primePower_dvd_sub_one_of_witness recovery1P r 13591 0 2 1800
    hn hr recovery1Leaf13591 hd (by decide +kernel) (by decide +kernel)
    recovery1PW4.1 recovery1PW4.2
  have hF4 : 2^1719*5*17*149*13591 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF3 (by exact h4)
  let F : Nat := 2^1719*5*17*149*13591
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF4
  have hF : recovery1P < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
#print axioms recovery1P_prime
private theorem recovery1QW0 :
    powModFuel 7 recovery1Q 3600 (recovery1Q-1) = 1 ∧
    Nat.gcd ((powModFuel 7 recovery1Q 3600 ((recovery1Q-1)/2) + recovery1Q)-1) recovery1Q = 1 := by decide +kernel
private theorem recovery1QW1 :
    powModFuel 2 recovery1Q 3600 (recovery1Q-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery1Q 3600 ((recovery1Q-1)/5) + recovery1Q)-1) recovery1Q = 1 := by decide +kernel
private theorem recovery1QW2 :
    powModFuel 2 recovery1Q 3600 (recovery1Q-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery1Q 3600 ((recovery1Q-1)/17) + recovery1Q)-1) recovery1Q = 1 := by decide +kernel
private theorem recovery1QW3 :
    powModFuel 2 recovery1Q 3600 (recovery1Q-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery1Q 3600 ((recovery1Q-1)/149) + recovery1Q)-1) recovery1Q = 1 := by decide +kernel
private theorem recovery1QW4 :
    powModFuel 2 recovery1Q 3600 (recovery1Q-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery1Q 3600 ((recovery1Q-1)/13591) + recovery1Q)-1) recovery1Q = 1 := by decide +kernel
theorem recovery1Q_prime : recovery1Q.Prime := by
  by_contra H
  have hn : 1 < recovery1Q := by decide +kernel
  let r := recovery1Q.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ recovery1Q := Nat.minFac_dvd _
  have hs : r^2 ≤ recovery1Q := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness recovery1Q r 2 1718 7 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    recovery1QW0.1 recovery1QW0.2
  have hF0 : 2^1719 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness recovery1Q r 5 0 2 3600
    hn hr recovery1Leaf5 hd (by decide +kernel) (by decide +kernel)
    recovery1QW1.1 recovery1QW1.2
  have hF1 : 2^1719*5 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by exact h1)
  have h2 := primePower_dvd_sub_one_of_witness recovery1Q r 17 0 2 3600
    hn hr recovery1Leaf17 hd (by decide +kernel) (by decide +kernel)
    recovery1QW2.1 recovery1QW2.2
  have hF2 : 2^1719*5*17 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by exact h2)
  have h3 := primePower_dvd_sub_one_of_witness recovery1Q r 149 0 2 3600
    hn hr recovery1Leaf149 hd (by decide +kernel) (by decide +kernel)
    recovery1QW3.1 recovery1QW3.2
  have hF3 : 2^1719*5*17*149 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF2 (by exact h3)
  have h4 := primePower_dvd_sub_one_of_witness recovery1Q r 13591 0 2 3600
    hn hr recovery1Leaf13591 hd (by decide +kernel) (by decide +kernel)
    recovery1QW4.1 recovery1QW4.2
  have hF4 : 2^1719*5*17*149*13591 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF3 (by exact h4)
  let F : Nat := 2^1719*5*17*149*13591
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF4
  have hF : recovery1Q < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
#print axioms recovery1Q_prime
def recovery2P : Nat := 1122169595 * 2^1717 + 1
def recovery2Q : Nat := (recovery2P^2+1)/2
private theorem recovery2Leaf5 : Nat.Prime 5 :=
  Nat.prime_def_lt'.mpr ⟨by decide, fun d hlo hhi hd =>
    no_proper_divisor_by_trial 5 3
      (by decide) (by decide) (by decide +kernel) d hd hlo hhi⟩
private theorem recovery2Leaf599 : Nat.Prime 599 :=
  Nat.prime_def_lt'.mpr ⟨by decide, fun d hlo hhi hd =>
    no_proper_divisor_by_trial 599 25
      (by decide) (by decide) (by decide +kernel) d hd hlo hhi⟩
private theorem recovery2Leaf374681 : Nat.Prime 374681 :=
  Nat.prime_def_lt'.mpr ⟨by decide, fun d hlo hhi hd =>
    no_proper_divisor_by_trial 374681 613
      (by decide) (by decide) (by decide +kernel) d hd hlo hhi⟩
private theorem recovery2PW0 :
    powModFuel 3 recovery2P 1800 (recovery2P-1) = 1 ∧
    Nat.gcd ((powModFuel 3 recovery2P 1800 ((recovery2P-1)/2) + recovery2P)-1) recovery2P = 1 := by decide +kernel
private theorem recovery2PW1 :
    powModFuel 3 recovery2P 1800 (recovery2P-1) = 1 ∧
    Nat.gcd ((powModFuel 3 recovery2P 1800 ((recovery2P-1)/5) + recovery2P)-1) recovery2P = 1 := by decide +kernel
private theorem recovery2PW2 :
    powModFuel 2 recovery2P 1800 (recovery2P-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery2P 1800 ((recovery2P-1)/599) + recovery2P)-1) recovery2P = 1 := by decide +kernel
private theorem recovery2PW3 :
    powModFuel 2 recovery2P 1800 (recovery2P-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery2P 1800 ((recovery2P-1)/374681) + recovery2P)-1) recovery2P = 1 := by decide +kernel
theorem recovery2P_prime : recovery2P.Prime := by
  by_contra H
  have hn : 1 < recovery2P := by decide +kernel
  let r := recovery2P.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ recovery2P := Nat.minFac_dvd _
  have hs : r^2 ≤ recovery2P := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness recovery2P r 2 1716 3 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    recovery2PW0.1 recovery2PW0.2
  have hF0 : 2^1717 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness recovery2P r 5 0 3 1800
    hn hr recovery2Leaf5 hd (by decide +kernel) (by decide +kernel)
    recovery2PW1.1 recovery2PW1.2
  have hF1 : 2^1717*5 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by exact h1)
  have h2 := primePower_dvd_sub_one_of_witness recovery2P r 599 0 2 1800
    hn hr recovery2Leaf599 hd (by decide +kernel) (by decide +kernel)
    recovery2PW2.1 recovery2PW2.2
  have hF2 : 2^1717*5*599 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by exact h2)
  have h3 := primePower_dvd_sub_one_of_witness recovery2P r 374681 0 2 1800
    hn hr recovery2Leaf374681 hd (by decide +kernel) (by decide +kernel)
    recovery2PW3.1 recovery2PW3.2
  have hF3 : 2^1717*5*599*374681 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF2 (by exact h3)
  let F : Nat := 2^1717*5*599*374681
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF3
  have hF : recovery2P < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
#print axioms recovery2P_prime
private theorem recovery2QW0 :
    powModFuel 7 recovery2Q 3600 (recovery2Q-1) = 1 ∧
    Nat.gcd ((powModFuel 7 recovery2Q 3600 ((recovery2Q-1)/2) + recovery2Q)-1) recovery2Q = 1 := by decide +kernel
private theorem recovery2QW1 :
    powModFuel 5 recovery2Q 3600 (recovery2Q-1) = 1 ∧
    Nat.gcd ((powModFuel 5 recovery2Q 3600 ((recovery2Q-1)/5) + recovery2Q)-1) recovery2Q = 1 := by decide +kernel
private theorem recovery2QW2 :
    powModFuel 2 recovery2Q 3600 (recovery2Q-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery2Q 3600 ((recovery2Q-1)/599) + recovery2Q)-1) recovery2Q = 1 := by decide +kernel
private theorem recovery2QW3 :
    powModFuel 2 recovery2Q 3600 (recovery2Q-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery2Q 3600 ((recovery2Q-1)/374681) + recovery2Q)-1) recovery2Q = 1 := by decide +kernel
theorem recovery2Q_prime : recovery2Q.Prime := by
  by_contra H
  have hn : 1 < recovery2Q := by decide +kernel
  let r := recovery2Q.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ recovery2Q := Nat.minFac_dvd _
  have hs : r^2 ≤ recovery2Q := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness recovery2Q r 2 1716 7 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    recovery2QW0.1 recovery2QW0.2
  have hF0 : 2^1717 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness recovery2Q r 5 0 5 3600
    hn hr recovery2Leaf5 hd (by decide +kernel) (by decide +kernel)
    recovery2QW1.1 recovery2QW1.2
  have hF1 : 2^1717*5 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by exact h1)
  have h2 := primePower_dvd_sub_one_of_witness recovery2Q r 599 0 2 3600
    hn hr recovery2Leaf599 hd (by decide +kernel) (by decide +kernel)
    recovery2QW2.1 recovery2QW2.2
  have hF2 : 2^1717*5*599 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by exact h2)
  have h3 := primePower_dvd_sub_one_of_witness recovery2Q r 374681 0 2 3600
    hn hr recovery2Leaf374681 hd (by decide +kernel) (by decide +kernel)
    recovery2QW3.1 recovery2QW3.2
  have hF3 : 2^1717*5*599*374681 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF2 (by exact h3)
  let F : Nat := 2^1717*5*599*374681
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF3
  have hF : recovery2Q < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
#print axioms recovery2Q_prime
end Erdos287
