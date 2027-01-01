import XingSparseRowExactLocal
namespace Erdos287
open scoped BigOperators
open Classical
noncomputable section
/-- Any family of protected prime-power rows freezes the union of
their carriers in a local grid-preserving repair. The parameters,
including each cofactor interval's exact width, can vary by row. -/
theorem xing_local_frozen_union (A B U I:Finset ℕ) (a L M K:ℕ)
    (p e H r:ℕ→ℕ)
    (hA:A⊆U) (hB:B⊆U) (hU:∀ n∈U,0<n∧n≤M)
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K)
    (hlocal:∀ n∈(A\B)∪(B\A),a≤n∧n≤a+L)
    (hrow:∀ i∈I,(p i).Prime∧0<e i∧¬p i^e i∣K∧M/(p i^e i)≤H i∧
      ((A\B).filter (fun n=>p i^e i∣n)).card*Nat.lcmUpto (H i)<p i∧
      ((B\A).filter (fun n=>p i^e i∣n)).card*Nat.lcmUpto (H i)<p i∧
      ((A\B).filter (fun n=>p i^e i∣n)).card≤r i∧
      ((B\A).filter (fun n=>p i^e i∣n)).card≤r i∧
      0<r i∧r i*(max 1 ((a+L)/(p i^e i)-(a+p i^e i-1)/(p i^e i)))^(r i)<(a+p i^e i-1)/(p i^e i)):
    (A\B)∪(B\A)⊆U\(I.biUnion fun i=>U.filter (fun n=>p i^e i∣n)) := by
  intro n hn
  have hnU:n∈U:=by
    rcases Finset.mem_union.mp hn with h|h
    · exact hA (Finset.mem_sdiff.mp h).1
    · exact hB (Finset.mem_sdiff.mp h).1
  refine Finset.mem_sdiff.mpr ⟨hnU,?_⟩
  intro hf
  obtain ⟨i,hi,hni⟩:=Finset.mem_biUnion.mp hf
  obtain ⟨hp,he,hK,hH,hpos,hneg,hsmall,hsmall',hr,hwidth⟩:=hrow i hi
  have hh:=xing_local_sparse_row_exact_frozen A B U a L M K (p i) (e i) (H i) (r i)
    hp he hA hB hU hK hH hpos hneg hgrid hsmall hsmall' hr hwidth hlocal n hnU (Finset.mem_filter.mp hni).2
  rcases Finset.mem_union.mp hn with h|h
  · exact (Finset.mem_sdiff.mp h).2 (hh.mp (Finset.mem_sdiff.mp h).1)
  · exact (Finset.mem_sdiff.mp h).2 (hh.mpr (Finset.mem_sdiff.mp h).1)
#print axioms xing_local_frozen_union
end
end Erdos287
