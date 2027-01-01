import XingLocalFrozenUnion
namespace Erdos287
open scoped BigOperators
open Classical
noncomputable section
/-- Any family of protected prime-power rows freezes the union of
their carriers in a local grid-preserving repair. The parameters,
including each cofactor interval's exact width, can vary by row. -/
theorem xing_local_full_cover_rigid (A B U I:Finset ℕ) (a L M K:ℕ)
    (p e H r:ℕ→ℕ)
    (hA:A⊆U) (hB:B⊆U) (hU:∀ n∈U,0<n∧n≤M)
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K)
    (hlocal:∀ n∈(A\B)∪(B\A),a≤n∧n≤a+L)
    (hrow:∀ i∈I,(p i).Prime∧0<e i∧¬p i^e i∣K∧M/(p i^e i)≤H i∧
      ((A\B).filter (fun n=>p i^e i∣n)).card*Nat.lcmUpto (H i)<p i∧
      ((B\A).filter (fun n=>p i^e i∣n)).card*Nat.lcmUpto (H i)<p i∧
      ((A\B).filter (fun n=>p i^e i∣n)).card≤r i∧
      ((B\A).filter (fun n=>p i^e i∣n)).card≤r i∧
      0<r i∧r i*(max 1 ((a+L)/(p i^e i)-(a+p i^e i-1)/(p i^e i)))^(r i)<(a+p i^e i-1)/(p i^e i))
    (hcover:∀ n∈U,a≤n∧n≤a+L→∃ i∈I,p i^e i∣n):
    A=B := by
  have hs:=xing_local_frozen_union A B U I a L M K p e H r hA hB hU hgrid hlocal hrow
  ext n
  constructor
  · intro hn
    by_contra hB'
    have hnS:n∈(A\B)∪(B\A):=Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hn,hB'⟩)
    have hnU:=Finset.mem_sdiff.mp (hs hnS)
    obtain ⟨i,hi,hd⟩:=hcover n hnU.1 (hlocal n hnS)
    exact hnU.2 (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hnU.1,hd⟩⟩)
  · intro hn
    by_contra hA'
    have hnS:n∈(A\B)∪(B\A):=Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hn,hA'⟩)
    have hnU:=Finset.mem_sdiff.mp (hs hnS)
    obtain ⟨i,hi,hd⟩:=hcover n hnU.1 (hlocal n hnS)
    exact hnU.2 (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hnU.1,hd⟩⟩)
#print axioms xing_local_full_cover_rigid
end
end Erdos287
