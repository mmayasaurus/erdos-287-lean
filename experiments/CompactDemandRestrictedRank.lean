import CompactDemandForbidden
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Removing previously forbidden cofactors shrinks the complement in the
rank bound. A minimal new conflict forces a neighbor in the original list. -/
theorem short_interval_restricted_contact_rank (p a b k:ℕ) [Fact p.Prime] (S D E:Finset ℕ)
    (neighbor:ℕ→ℕ)
    (ha:0 < a) (hb:b < p^2) (hS:S⊆Finset.Icc a b)
    (h:(∑ d∈S,(1:ℚ)/d)=1)
    (hK0:0 < b/p) (hp:2*(b/p) < p) (hk:0 < k)
    (hD:D⊆shortRow p a b\E)
    (he:∀ i∈E,p*i∉S)
    (hbad:¬∃ T⊆shortRow p a b\E,D⊆T ∧ p∣∑ i∈T,shortInverse p i)
    (hg:∀ i∈D,p*i∈S∨neighbor i∈S):
    ∃ C⊆D,(∃ i∈C,neighbor i∈S) ∧
      (2*C.card-2^((shortRow p a b\E).card-C.card))^k
        ≤(2*(2*(6*(b/p)/(Nat.sqrt (p/(b/p))))+1))^k*
          ((k+1)^(k*2^k)*(25*(b/p)*p)) := by
  classical
  let R:=shortRow p a b\E
  let T:=(shortRow p a b).filter (fun i=>p*i∈S)
  have hT:T⊆R:=by
    intro i hi
    obtain ⟨hiR,hiS⟩:=Finset.mem_filter.mp hi
    exact Finset.mem_sdiff.mpr ⟨hiR,fun hiE=>he i hiE hiS⟩
  obtain ⟨C,hC,hbadC,hminC⟩:=exists_minimal_incompatible_demand R D (shortInverse p) p hD hbad
  have hCR:C⊆R:=hC.trans hD
  have hK:∀ i∈C,0 < i ∧ i≤b/p:=by
    intro i hi
    have hr:=short_row_bounds p a b ha i (Finset.mem_sdiff.mp (hCR hi)).1
    exact ⟨hr.1,hr.2.1⟩
  refine ⟨C,hC,?_,inverse_demand_balanced_rank p (b/p) k R C (shortInverse p)
    hK0 hp hK hk hCR hbadC hminC (fun i hi=>ZMod.natCast_zmod_val _)⟩
  by_contra! hn
  apply hbadC
  refine ⟨T,hT,?_,short_interval_selected_row_zero p a b S ha hb hS h⟩
  intro i hi
  exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hCR hi)).1,(hg i (hC hi)).resolve_right (hn i hi)⟩

#print axioms short_interval_restricted_contact_rank
end Erdos287
