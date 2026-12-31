import XingCarrierCombined
import DivisorPowerBudget
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- The divisor multiplicity assumption follows from the elementary effective
divisor growth bound with any positive integer exponent. -/
theorem xing_multiplicity_from_divisors
    (A S:Finset ℕ) (M k R:ℕ)
    (hk:0<k) (hS:∀ n∈S,0<n∧n≤M)
    (hR:(k+1)^(k*2^k)*M≤R^k):
    ∀ n∈S,(A.filter fun a=>a∣n).card≤R := by
  intro n hn
  have hp:=hS n hn
  have hs:A.filter (fun a=>a∣n)⊆n.divisors:=by
    intro a ha
    exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp ha).2,hp.1.ne'⟩
  have hc:=Finset.card_le_card hs
  have hb:=divisor_power_budget n k hp.1 hk
  have hh:(A.filter fun a=>a∣n).card^k≤R^k:=
    (Nat.pow_le_pow_left hc k).trans (hb.trans ((Nat.mul_le_mul_left _ hp.2).trans hR))
  by_contra! h
  exact (not_lt_of_ge hh) (Nat.pow_lt_pow_left h (Nat.ne_of_gt hk))

#print axioms xing_multiplicity_from_divisors
end Erdos287

namespace Erdos287
/-- Uniform count-energy inequality with no independent multiplicity assumption. -/
theorem xing_count_energy_divisor
    (A S D P:Finset ℕ) (C:ℕ→ℕ→Finset ℕ)
    (Q K R H M k:ℕ) (h:ℤ)
    (hm:∀ a∈A,0<a ∧ (a:ℤ)<2*h ∧ 2*h+(a:ℤ)<2*(Q:ℤ))
    (hcover:∀ v:ℕ,(∀ q∈P,q∣v)→Q∣v)
    (hC:∀ a∈A,∀ q∈P,C a q⊆S)
    (hK:∀ a∈A,∀ q∈P,K≤(C a q).card)
    (hcar:∀ a∈A,∀ q∈P,∀ n∈C a q,0<n∧a∣n∧q∣n∧n≤a*H)
    (hdiv:∀ n∈S,0<n∧n∣Q)
    (hk:0<k) (hM:∀ n∈S,n≤M)
    (hR:(k+1)^(k*2^k)*M≤R^k):
    A.card*K*Q^2≤R*(D.card*Q^2+H^2*(∑ n∈S\D,(2*(xingDist h n).toNat)^2*(Q/n)^2)) := by
  apply xing_count_energy_join A S D P C Q K R H h hm hcover hC hK hcar
  · exact xing_multiplicity_from_divisors A S M k R hk (fun n hn=>⟨(hdiv n hn).1,hM n hn⟩) hR
  · exact hdiv

#print axioms xing_count_energy_divisor
end Erdos287
