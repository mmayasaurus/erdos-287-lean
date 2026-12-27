import ContactDebtActualTransfer
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

/-- The actual chosen contact sites cover all six disjoint edges. -/
theorem debt171_cover_card (S:Finset ℕ) (hg:gapSafe S 26 171):
    6≤(S∩debt171Sites).card:=by
  classical
  let f:=fun i:ℕ=>if i∈S then i else i+1
  have hf:∀ i∈debt171Edges,f i∈S∩debt171Sites:=by
    intro i hi
    have h : 26 ≤ i ∧ i < 171:=by
      have hi':i=92∨i=57∨i=115∨i=152∨i=68∨i=170:=by simpa [debt171Edges] using hi
      omega
    have hc:=hg.2.2 i h.1 h.2
    have hs:i∈debt171Sites ∧ i+1∈debt171Sites:=by
      have hi':i=92∨i=57∨i=115∨i=152∨i=68∨i=170:=by simpa [debt171Edges] using hi
      rcases hi' with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    by_cases hiS:i∈S
    · exact Finset.mem_inter.mpr ⟨by simpa [f,hiS] using hiS,by simpa [f,hiS] using hs.1⟩
    · exact Finset.mem_inter.mpr ⟨by simpa [f,hiS] using hc.resolve_left hiS,by simpa [f,hiS] using hs.2⟩
  have hinj:Set.InjOn f ↑debt171Edges:=by
    intro i hi j hj h
    have hsep:∀ a∈debt171Edges,∀ b∈debt171Edges,a≠b→a+1<b∨b+1<a:=by decide +kernel
    by_contra hn
    have hi':f i=i∨f i=i+1:=by unfold f;split <;> simp
    have hj':f j=j∨f j=j+1:=by unfold f;split <;> simp
    have hsp:=hsep i hi j hj hn
    omega
  have hsub:debt171Edges.image f⊆S∩debt171Sites:=by
    intro n hn
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hn
    exact hf i hi
  have h:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj] at h
  exact h

theorem debt171_site_owner :
    ∀ n∈debt171Sites,∃ p∈debt171Rows,p∣n:=by decide +kernel

theorem debt171_count_cover (S:Finset ℕ) (hS:S⊆Finset.Icc 26 171) (hg:gapSafe S 26 171):
    6≤∑ p∈debt171Rows,debt171Count p (debt171ActualRow S p):=by
  classical
  let A:=fun p=>(debt171ActualRow S p).filter (fun j=>p*j∈debt171Sites)
  let U:=debt171Rows.biUnion (fun p=>(A p).image (fun j=>p*j))
  have hsub:S∩debt171Sites⊆U:=by
    intro n hn
    obtain ⟨hnS,hnC⟩:=Finset.mem_inter.mp hn
    obtain ⟨p,hp,hpd⟩:=debt171_site_owner n hnC
    have hh:n∈(debt171ActualRow S p).image (fun j=>p*j):=by rw [debt171_row_image S p hp hS];exact Finset.mem_filter.mpr ⟨hnS,hpd⟩
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hh
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hnC⟩,rfl⟩⟩
  have hcard:U.card≤∑ p∈debt171Rows,(A p).card:=by
    exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun p hp=>Finset.card_image_le))
  have hh:6≤∑ p∈debt171Rows,(A p).card:=(debt171_cover_card S hg).trans ((Finset.card_le_card hsub).trans hcard)
  change (6:ℚ)≤∑ p∈debt171Rows,((A p).card:ℚ)
  exact_mod_cast hh

/-- Actual sum-one list exclusion conditional on the exact subtotal
of the five constrained prime rows. -/
theorem debt171_actual_exclusion (S:Finset ℕ) (hS:S⊆Finset.Icc 26 171)
    (hg:gapSafe S 26 171) (hs:gridMass S=1)
    (ht:∑ p∈debt171Rows,gridMass (S.filter (fun n=>p∣n))=debt171Target):False:=by
  apply debt171_dual_exclusion (debt171ActualRow S)
    (fun p hp=>debt171_actual_menu S p hp hS hs) _ (debt171_count_cover S hS hg)
  rw [←ht]
  apply Finset.sum_congr rfl
  intro p hp
  exact debt171_actual_row_mass S p hp hS

#print axioms debt171_cover_card
#print axioms debt171_count_cover
#print axioms debt171_actual_exclusion
end Erdos287
