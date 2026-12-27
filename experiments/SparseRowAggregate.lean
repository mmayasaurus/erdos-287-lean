import SparseRowMassLower
open scoped BigOperators
namespace Erdos287

/-- For disjoint high rows, the new sparse-occupancy floors can
be summed. This is a conditional global bound on positive mass,
not a theorem guaranteeing that enough rows are occupied. -/
theorem sparse_high_row_aggregate (S P:Finset ℕ) (M K:ℕ) (e r:ℕ→ℕ)
    (hM:0<M) (hS:∀ n∈S,0<n∧n≤M)
    (hg:(gridMass S).den∣K)
    (hP:∀ p∈P,p.Prime∧0<e p∧¬p^e p∣K∧0<r p∧
       r p*(M/p^e p)^(r p-1)<p∧(∃ n∈S,p^e p∣n))
    (hdis:∀ p∈P,∀ q∈P,p≠q→Disjoint (S.filter (fun n=>p^e p∣n)) (S.filter (fun n=>q^e q∣n))):
    (∑ p∈P,((r p+1:ℕ):ℚ)/M)≤gridMass S:=by
  classical
  let T:=fun p=>S.filter (fun n=>p^e p∣n)
  have hsub:P.biUnion T⊆S:=by
    intro n hn
    obtain ⟨p,hp,hn'⟩:=Finset.mem_biUnion.mp hn
    exact (Finset.mem_filter.mp hn').1
  have hfloor:∀ p∈P,((r p+1:ℕ):ℚ)/M≤gridMass (T p):=by
    intro p h
    obtain ⟨hp,he,hK,hr,hsize,hn⟩:=hP p h
    exact positive_row_mass_floor S M p (e p) K (r p) hp he hM hS hK hg hr hsize hn
  calc
    _≤∑ p∈P,gridMass (T p):=Finset.sum_le_sum hfloor
    _=gridMass (P.biUnion T):=by
      unfold gridMass
      rw [Finset.sum_biUnion (by intro p hp q hq hne;exact hdis p hp q hq hne)]
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn hn' => by positivity)
#print axioms sparse_high_row_aggregate
end Erdos287
