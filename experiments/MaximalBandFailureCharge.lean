import MediumRowContactCharge
open scoped BigOperators
namespace Erdos287
/-- Instead of requiring all medium rows to be repairable, process
them from largest layer to smallest and freeze failures. Each
failed row can be charged to holes already present. The conclusion
is useful when an additional argument bounds those holes. -/
theorem weighted_failed_row_charge {ι:Type*} [DecidableEq ι]
    (I R:Finset ι) (P:ι→Finset ℕ) (H:Finset ℕ) (D:ℕ)
    (hpos:∀ i∈I,∀ d∈P i,0<d)
    (hdis:∀ i∈I,∀ j∈I,i≠j→Disjoint (P i) (P j))
    (hR:R⊆I) (mass:ι→ℕ)
    (hsize:∀ i∈R,mass i≤(P i).card)
    (hbad:∀ i∈R,(P i).card≤D*((P i).filter (fun d=>d-1∈H∨d+1∈H)).card):
    ∑ i∈R,mass i≤2*D*H.card :=
  (Finset.sum_le_sum hsize).trans (heavy_blocked_row_budget I P H D hpos hdis R hR hbad)

/-- The same counting argument charges a weighted family of
failure rows to only holes actually adjacent to some pool.
Irrelevant holes need not enter the accounting. -/
theorem localized_failed_row_charge {ι:Type*} [DecidableEq ι]
    (I R:Finset ι) (P:ι→Finset ℕ) (H:Finset ℕ) (D:ℕ)
    (hpos:∀ i∈I,∀ d∈P i,0<d)
    (hdis:∀ i∈I,∀ j∈I,i≠j→Disjoint (P i) (P j))
    (hR:R⊆I) (mass:ι→ℕ)
    (hsize:∀ i∈R,mass i≤(P i).card)
    (hbad:∀ i∈R,(P i).card≤D*((P i).filter (fun d=>d-1∈H∨d+1∈H)).card):
    ∑ i∈R,mass i≤2*D*(H.filter (fun h=>∃ d∈R.biUnion P,d-1=h∨d+1=h)).card := by
  classical
  let H':=H.filter (fun h=>∃ d∈R.biUnion P,d-1=h∨d+1=h)
  have he:∀ i∈R,(P i).filter (fun d=>d-1∈H∨d+1∈H)=
      (P i).filter (fun d=>d-1∈H'∨d+1∈H'):=by
    intro i hi
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd,hL|hR⟩
      · exact ⟨hd,Or.inl (Finset.mem_filter.mpr ⟨hL,d,Finset.mem_biUnion.mpr ⟨i,hi,hd⟩,Or.inl rfl⟩)⟩
      · exact ⟨hd,Or.inr (Finset.mem_filter.mpr ⟨hR,d,Finset.mem_biUnion.mpr ⟨i,hi,hd⟩,Or.inr rfl⟩)⟩
    · rintro ⟨hd,hL|hR⟩
      · exact ⟨hd,Or.inl (Finset.mem_filter.mp hL).1⟩
      · exact ⟨hd,Or.inr (Finset.mem_filter.mp hR).1⟩
  exact weighted_failed_row_charge I R P H' D hpos hdis hR mass hsize
    (fun i hi=>by rw [←he i hi];exact hbad i hi)

#print axioms weighted_failed_row_charge
#print axioms localized_failed_row_charge
end Erdos287
