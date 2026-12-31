import CompactDemandBalancedRank
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Any impossible demand contains an inclusion-minimal impossible subdemand. -/
theorem exists_minimal_incompatible_demand {α:Type*} [DecidableEq α]
    (R D:Finset α) (w:α→ℕ) (m:ℕ) (hD:D⊆R)
    (hbad:¬∃ S⊆R,D⊆S ∧ m∣∑ x∈S,w x):
    ∃ C⊆D,(¬∃ S⊆R,C⊆S ∧ m∣∑ x∈S,w x) ∧
      ∀ d∈C,∃ S⊆R,C.erase d⊆S ∧ m∣∑ x∈S,w x := by
  classical
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases hmin:∀ d∈D,∃ S⊆R,D.erase d⊆S ∧ m∣∑ x∈S,w x
    · exact ⟨D,Finset.Subset.rfl,hbad,hmin⟩
    · push_neg at hmin
      obtain ⟨d,hd,hn⟩:=hmin
      have hs:D.erase d⊂D:=Finset.erase_ssubset hd
      have hno:¬∃ S⊆R,D.erase d⊆S ∧ m∣∑ x∈S,w x:=by
        push_neg
        exact hn
      obtain ⟨C,hC,hbadC,hminC⟩:=ih (D.erase d) hs ((Finset.erase_subset _ _).trans hD) hno
      exact ⟨C,hC.trans (Finset.erase_subset _ _),hbadC,hminC⟩

/-- Transfer a minimal incompatible cofactor demand into a geometric neighbor clause.
The case of a zero reflection centre has an exact doubled rank bound. -/
theorem inverse_demand_contact_rank (p K k:ℕ) [Fact p.Prime] (R D S:Finset ℕ)
    (w neighbor:ℕ→ℕ) (hK0:0 < K) (hp:2*K < p) (hK:∀ i∈D,0 < i ∧ i≤K)
    (hk:0 < k) (hD:D⊆R)
    (hbad:¬∃ T⊆R,D⊆T ∧ p∣∑ x∈T,w x)
    (hw:∀ d∈D,(w d:ZMod p)=(d:ZMod p)⁻¹)
    (hrow:(S.filter (fun d=>d∈R))⊆R)
    (hs:p∣∑ d∈S.filter (fun d=>d∈R),w d)
    (hg:∀ d∈D,d∈S∨neighbor d∈S):
    ∃ C⊆D, (∃ d∈C,neighbor d∈S) ∧
      (2*C.card-2^(R.card-C.card))^k
        ≤(2*(2*(6*K/(Nat.sqrt (p/K)))+1))^k*((k+1)^(k*2^k)*(25*K*p)) := by
  classical
  obtain ⟨C,hC,hbadC,hminC⟩:=exists_minimal_incompatible_demand R D w p hD hbad
  have hCR:C⊆R:=hC.trans hD
  refine ⟨C,hC,?_,inverse_demand_balanced_rank p K k R C w hK0 hp (fun i hi=>hK i (hC hi)) hk hCR hbadC hminC (fun i hi=>hw i (hC hi))⟩
  by_contra! hn
  apply hbadC
  refine ⟨S.filter (fun d=>d∈R),hrow,?_,hs⟩
  intro d hd
  exact Finset.mem_filter.mpr ⟨(hg d (hC hd)).resolve_right (hn d hd),hCR hd⟩

#print axioms exists_minimal_incompatible_demand
#print axioms inverse_demand_contact_rank
end Erdos287
