import XingCarrierEnergy
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- The count and energy bounds combine into a single inequality, avoiding any
real division or asymptotic estimates. -/
theorem xing_count_energy_join
    (A S D P:Finset ℕ) (C:ℕ→ℕ→Finset ℕ)
    (Q K R H:ℕ) (h:ℤ)
    (hm:∀ a∈A,0<a ∧ (a:ℤ)<2*h ∧ 2*h+(a:ℤ)<2*(Q:ℤ))
    (hcover:∀ v:ℕ,(∀ q∈P,q∣v)→Q∣v)
    (hC:∀ a∈A,∀ q∈P,C a q⊆S)
    (hK:∀ a∈A,∀ q∈P,K≤(C a q).card)
    (hcar:∀ a∈A,∀ q∈P,∀ n∈C a q,0<n∧a∣n∧q∣n∧n≤a*H)
    (hR:∀ n∈S,(A.filter fun a=>a∣n).card≤R)
    (hdiv:∀ n∈S,0<n∧n∣Q):
    A.card*K*Q^2≤R*(D.card*Q^2+H^2*(∑ n∈S\D,(2*(xingDist h n).toNat)^2*(Q/n)^2)) := by
  have hc:=xing_carrier_count A S D P C Q K R H h hm hcover hC hK hcar hR
  have he:=xing_count_energy S D Q H h hdiv
  calc
    _≤R*(D.card+(S.filter fun n=>n∉D ∧ n≤2*H*(xingDist h n).toNat).card)*Q^2:=Nat.mul_le_mul_right _ hc
    _=R*(D.card*Q^2+(S.filter fun n=>n∉D ∧ n≤2*H*(xingDist h n).toNat).card*Q^2):=by ring
    _≤_:=Nat.mul_le_mul_left R (Nat.add_le_add_left he _)

#print axioms xing_count_energy_join
end Erdos287
