module

public import PowerCertificates
public import SmoothPocklington

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def recovery3P : Nat := 219127 * 2^1730 + 1
def recovery3Q : Nat := (recovery3P^2+1)/2
private theorem recovery3Leaf19 : Nat.Prime 19 :=
  Nat.prime_def_lt'.mpr ⟨by decide, fun d hlo hhi hd =>
    no_proper_divisor_by_trial 19 5
      (by decide) (by decide) (by decide +kernel) d hd hlo hhi⟩
private theorem recovery3Leaf607 : Nat.Prime 607 :=
  Nat.prime_def_lt'.mpr ⟨by decide, fun d hlo hhi hd =>
    no_proper_divisor_by_trial 607 25
      (by decide) (by decide) (by decide +kernel) d hd hlo hhi⟩
private theorem recovery3PW0 :
    powModFuel 3 recovery3P 1800 (recovery3P-1) = 1 ∧
    Nat.gcd ((powModFuel 3 recovery3P 1800 ((recovery3P-1)/2) + recovery3P)-1) recovery3P = 1 := by decide +kernel
private theorem recovery3PW1 :
    powModFuel 2 recovery3P 1800 (recovery3P-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery3P 1800 ((recovery3P-1)/19) + recovery3P)-1) recovery3P = 1 := by decide +kernel
private theorem recovery3PW2 :
    powModFuel 2 recovery3P 1800 (recovery3P-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery3P 1800 ((recovery3P-1)/607) + recovery3P)-1) recovery3P = 1 := by decide +kernel
theorem recovery3P_prime : recovery3P.Prime := by
  by_contra H
  have hn : 1 < recovery3P := by decide +kernel
  let r := recovery3P.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ recovery3P := Nat.minFac_dvd _
  have hs : r^2 ≤ recovery3P := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness recovery3P r 2 1729 3 1800
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    recovery3PW0.1 recovery3PW0.2
  have hF0 : 2^1730 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness recovery3P r 19 1 2 1800
    hn hr recovery3Leaf19 hd (by decide +kernel) (by decide +kernel)
    recovery3PW1.1 recovery3PW1.2
  have hF1 : 2^1730*19^2 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by exact h1)
  have h2 := primePower_dvd_sub_one_of_witness recovery3P r 607 0 2 1800
    hn hr recovery3Leaf607 hd (by decide +kernel) (by decide +kernel)
    recovery3PW2.1 recovery3PW2.2
  have hF2 : 2^1730*19^2*607 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by exact h2)
  let F : Nat := 2^1730*19^2*607
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF2
  have hF : recovery3P < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
#print axioms recovery3P_prime
private theorem recovery3QW0 :
    powModFuel 7 recovery3Q 3600 (recovery3Q-1) = 1 ∧
    Nat.gcd ((powModFuel 7 recovery3Q 3600 ((recovery3Q-1)/2) + recovery3Q)-1) recovery3Q = 1 := by decide +kernel
private theorem recovery3QW1 :
    powModFuel 2 recovery3Q 3600 (recovery3Q-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery3Q 3600 ((recovery3Q-1)/19) + recovery3Q)-1) recovery3Q = 1 := by decide +kernel
private theorem recovery3QW2 :
    powModFuel 2 recovery3Q 3600 (recovery3Q-1) = 1 ∧
    Nat.gcd ((powModFuel 2 recovery3Q 3600 ((recovery3Q-1)/607) + recovery3Q)-1) recovery3Q = 1 := by decide +kernel
theorem recovery3Q_prime : recovery3Q.Prime := by
  by_contra H
  have hn : 1 < recovery3Q := by decide +kernel
  let r := recovery3Q.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ recovery3Q := Nat.minFac_dvd _
  have hs : r^2 ≤ recovery3Q := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness recovery3Q r 2 1729 7 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    recovery3QW0.1 recovery3QW0.2
  have hF0 : 2^1730 ∣ r-1 := h0
  have h1 := primePower_dvd_sub_one_of_witness recovery3Q r 19 1 2 3600
    hn hr recovery3Leaf19 hd (by decide +kernel) (by decide +kernel)
    recovery3QW1.1 recovery3QW1.2
  have hF1 : 2^1730*19^2 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF0 (by exact h1)
  have h2 := primePower_dvd_sub_one_of_witness recovery3Q r 607 0 2 3600
    hn hr recovery3Leaf607 hd (by decide +kernel) (by decide +kernel)
    recovery3QW2.1 recovery3QW2.2
  have hF2 : 2^1730*19^2*607 ∣ r-1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide +kernel) hF1 (by exact h2)
  let F : Nat := 2^1730*19^2*607
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hF2
  have hF : recovery3Q < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF
#print axioms recovery3Q_prime
end Erdos287
