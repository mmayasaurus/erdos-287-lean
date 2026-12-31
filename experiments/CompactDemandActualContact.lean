import CompactDemandActualRow
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem short_prime_row_contact_rank (p K k L:ℕ) [Fact p.Prime]
    (S R D:Finset ℕ) (w neighbor:ℕ→ℕ)
    (hK0:0 < K) (hp:2*K < p) (hK:∀ i∈D,0 < i ∧ i≤K)
    (hk:0 < k) (hD:D⊆R)
    (hbad:¬∃ T⊆R,D⊆T ∧ p∣∑ x∈T,w x)
    (hw:∀ d∈D,(w d:ZMod p)=(d:ZMod p)⁻¹)
    (hL:0 < L) (hcop:Nat.Coprime p L)
    (hpos:∀ d∈S,0 < d) (hdiv:∀ d∈S,d∣p*L)
    (hweights:∀ d∈S,(p*L)/d ≡ L*(if p∣d then w (d/p) else 0) [MOD p])
    (hR:(S.filter (fun d=>p∣d)).image (fun d=>d/p)⊆R)
    (h:(∑ d∈S,(1:ℚ)/d)=1)
    (hg:∀ i∈D,p*i∈S∨neighbor i∈S):
    ∃ C⊆D, (∃ i∈C,neighbor i∈S) ∧
      (2*C.card-2^(R.card-C.card))^k
        ≤(2*(2*(6*K/(Nat.sqrt (p/K)))+1))^k*((k+1)^(k*2^k)*(25*K*p)) := by
  obtain ⟨T,hT,hmem,hzero⟩:=short_prime_row_zero p L S R w hL hcop hpos hdiv hweights hR h
  obtain ⟨C,hC,hbadC,hminC⟩:=exists_minimal_incompatible_demand R D w p hD hbad
  have hCR:C⊆R:=hC.trans hD
  refine ⟨C,hC,?_,inverse_demand_balanced_rank p K k R C w hK0 hp (fun i hi=>hK i (hC hi)) hk hCR hbadC hminC (fun i hi=>hw i (hC hi))⟩
  by_contra! hn
  exact hbadC ⟨T,hT,fun i hi=>hmem i (hCR hi) ((hg i (hC hi)).resolve_right (hn i hi)),hzero⟩

#print axioms short_prime_row_contact_rank
end Erdos287
