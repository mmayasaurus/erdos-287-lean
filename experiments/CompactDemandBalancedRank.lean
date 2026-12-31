import CompactReflectionZero
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem shifted_demand_card_powerset {α:Type*} [DecidableEq α]
    (R D:Finset α) (w:α→ℕ) (m:ℕ) (hD:D⊆R):
    (shiftedDemandResidues R D w m).card≤2^(R.card-D.card) := by
  unfold shiftedDemandResidues
  apply Finset.card_image_le.trans
  rw [Finset.card_powerset,Finset.card_sdiff_of_subset hD]

theorem inverse_demand_balanced_rank (p K k:ℕ) [Fact p.Prime] (R D:Finset ℕ)
    (w:ℕ→ℕ) (hK0:0 < K) (hp:2*K < p) (hK:∀ i∈D,0 < i ∧ i≤K)
    (hk:0 < k) (hD:D⊆R)
    (hbad:¬∃ S⊆R,D⊆S ∧ p∣∑ x∈S,w x)
    (hmin:∀ d∈D,∃ S⊆R,D.erase d⊆S ∧ p∣∑ x∈S,w x)
    (hw:∀ d∈D,(w d:ZMod p)=(d:ZMod p)⁻¹):
    (2*D.card-2^(R.card-D.card))^k
      ≤(2*(2*(6*K/(Nat.sqrt (p/K)))+1))^k*((k+1)^(k*2^k)*(25*K*p)) := by
  have h:=inverse_demand_balanced_all_centres p K k R D w hK0 hp hK hk hD hbad hmin hw
  exact (Nat.pow_le_pow_left (Nat.sub_le_sub_left (shifted_demand_card_powerset R D w p hD) _) k).trans h

theorem inverse_demand_zero_centre_rank (p K:ℕ) [Fact p.Prime] (R D:Finset ℕ)
    (w:ℕ→ℕ) (hp:2*K < p) (hK:∀ i∈D,0 < i ∧ i≤K)
    (hD:D⊆R) (hc:(demandCentre R D w:ZMod p)=0)
    (hbad:¬∃ S⊆R,D⊆S ∧ p∣∑ x∈S,w x)
    (hmin:∀ d∈D,∃ S⊆R,D.erase d⊆S ∧ p∣∑ x∈S,w x)
    (hw:∀ d∈D,(w d:ZMod p)=(d:ZMod p)⁻¹):
    2*D.card≤2^(R.card-D.card) := by
  have hr:=reflected_demand_zmod_rank p R D w hD hbad hmin hw
  rw [hc] at hr
  simp only [zero_sub] at hr
  rw [←inverse_reflection_zero_disjoint p K D hp hK] at hr
  exact hr.trans (shifted_demand_card_powerset R D w p hD)

#print axioms shifted_demand_card_powerset
#print axioms inverse_demand_balanced_rank
#print axioms inverse_demand_zero_centre_rank
end Erdos287
