import CompactDemandGridCircularTransfer
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem grid_interval_grow (E L M x:ℕ) (F:Finset ℕ)
    (hx:x∉F) (hM:0<M) (hw:E/x≤M)
    (hGrid:∀ j<M,L+j∈gridSubsetNumerators E F):
    ∀ j<M+E/x,L+j∈gridSubsetNumerators E (insert x F) := by
  classical
  intro j hj
  by_cases hjM:j<M
  · obtain ⟨U,hU,heq⟩:=Finset.mem_image.mp (hGrid j hjM)
    exact Finset.mem_image.mpr ⟨U,Finset.mem_powerset.mpr
      ((Finset.mem_powerset.mp hU).trans (Finset.subset_insert x F)),heq⟩
  · have hsub:j-E/x<M:=by omega
    obtain ⟨U,hU,heq⟩:=Finset.mem_image.mp (hGrid (j-E/x) hsub)
    have hUF:U⊆F:=Finset.mem_powerset.mp hU
    refine Finset.mem_image.mpr ⟨insert x U,Finset.mem_powerset.mpr
      (Finset.insert_subset_insert x hUF),?_⟩
    change gridNumerator E (insert x U)=L+j
    unfold gridNumerator at *
    rw [Finset.sum_insert (fun hm=>hx (hUF hm)),heq]
    omega

#print axioms grid_interval_grow
end Erdos287
