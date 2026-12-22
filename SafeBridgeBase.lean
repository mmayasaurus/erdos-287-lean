module

public import PowerCertificates
public import SmoothPocklington
public import CofactorCoverage
public import BridgeCore
public import GapRangeSecant

@[expose] public section


namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def safeQ : Nat := 1040646007 * 2^3466 + 1
def safeZ : Nat := 2*safeQ
def safeP : Nat := safeZ+1
def safeU : Nat := 8*safeZ/3

private theorem safeQWitness :
    powModFuel 3 safeQ 3600 (safeQ-1) = 1 ∧
    Nat.gcd ((powModFuel 3 safeQ 3600 ((safeQ-1)/2) + safeQ)-1) safeQ = 1 :=
  by decide +kernel

theorem safeQ_prime : safeQ.Prime := by
  by_contra H
  have hn : 1 < safeQ := by decide +kernel
  let r := safeQ.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ safeQ := Nat.minFac_dvd _
  have hs : r^2 ≤ safeQ := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness safeQ r 2 3465 3 3600
    hn hr (by decide) hd (by decide +kernel) (by decide +kernel)
    safeQWitness.1 safeQWitness.2
  let F : Nat := 2^3466
  have hFr : F ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) h0
  have hF : safeQ < F^2 := by decide +kernel
  have hFr' : F ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF

private theorem safePWitness :
    powModFuel 2 safeP 3600 (safeP-1) = 1 ∧
    Nat.gcd ((powModFuel 2 safeP 3600 ((safeP-1)/safeQ) + safeP)-1) safeP = 1 :=
  by decide +kernel

theorem safeP_prime : safeP.Prime := by
  by_contra H
  have hn : 1 < safeP := by decide +kernel
  let r := safeP.minFac
  have hr : r.Prime := Nat.minFac_prime (Nat.ne_of_gt hn)
  have hd : r ∣ safeP := Nat.minFac_dvd _
  have hs : r^2 ≤ safeP := Nat.minFac_sq_le_self (lt_trans Nat.zero_lt_one hn) H
  have h0 := primePower_dvd_sub_one_of_witness safeP r safeQ 0 2 3600
    hn hr safeQ_prime hd (by decide +kernel) (by decide +kernel)
    safePWitness.1 safePWitness.2
  have hFr : safeQ ≤ r-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt)
    (by simpa only [Nat.zero_add, pow_one] using h0)
  have hF : safeP < safeQ^2 := by decide +kernel
  have hFr' : safeQ ≤ r := hFr.trans (Nat.sub_le _ _)
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hFr' 2).trans hs)) hF

theorem safePair (xs : List Nat) (_hp : safeP.Prime) (_hq : safeQ.Prime)
    (hg : smallGaps xs) (hpos : ∀ d ∈ xs, 0 < d) (he : numer xs = denom xs)
    (hmax : ∀ d ∈ xs, d ≤ safeU) :
      safeZ ∉ xs ∧ safeZ+1 ∉ xs := by
  have pp (p : Nat) (h : p.Prime) : ∀ r, r ∣ p → 1 < r → r < p → False := by
    intro r hr hh hl
    rcases (Nat.dvd_prime h).mp hr with h1 | h2 <;> omega
  constructor
  · have h := absent_of_initial_cofactor_residue safeQ 0 60 2 5 xs
      safeQ_prime.one_lt (pp _ safeQ_prime) hg hpos he
      (by intro d hd; exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
    have e : safeQ^1*2 = safeZ := by decide +kernel
    rw [e] at h
    exact h
  · have h := absent_of_initial_cofactor_residue safeP 0 2 1 2 xs
      safeP_prime.one_lt (pp _ safeP_prime) hg hpos he
      (by intro d hd; exact lt_of_le_of_lt (hmax d hd) (by decide +kernel))
      (by decide +kernel) (by decide +kernel)
    simpa only [Nat.zero_add, pow_one, Nat.mul_one, safeP] using h
#print axioms safeQ_prime
#print axioms safeP_prime
#print axioms safePair
end Erdos287
