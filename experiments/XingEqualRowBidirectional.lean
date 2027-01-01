import XingEqualMassLogRow
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Equal reciprocal mass on a row forbids one-sided changes. -/
theorem xing_equal_row_bidirectional (A B R:Finset ℕ)
    (hpos:∀ n∈A∪B,0<n)
    (hmass:(∑ n∈A∩R,(1:ℚ)/n)=∑ n∈B∩R,(1:ℚ)/n)
    (hchanged:∃ n∈R,¬(n∈A↔n∈B)):
    (∃ x∈R,x∈A∧x∉B)∧(∃ y∈R,y∈B∧y∉A) := by
  let X:=A∩R
  let Y:=B∩R
  have hne:X≠Y:=by
    intro h
    obtain ⟨n,hn,hch⟩:=hchanged
    have hh:=congrArg (fun T:Finset ℕ=>n∈T) h
    exact hch (by simpa [X,Y,hn] using hh)
  have hp:∀ n∈X∪Y,0<(1:ℚ)/n:=by
    intro n hn
    have hn':n∈A∪B:=by
      rcases Finset.mem_union.mp hn with h|h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mp h).1
      · exact Finset.mem_union_right _ (Finset.mem_inter.mp h).1
    have hq:(0:ℚ)<n:=by exact_mod_cast hpos n hn'
    positivity
  have hnsub:∃ x∈X,x∉Y:=by
    by_contra! hh
    have sub:X⊆Y:=hh
    have hposY:(Y\X).Nonempty:=Finset.sdiff_nonempty.mpr (fun h=>hne (Finset.Subset.antisymm sub h))
    obtain ⟨y,hy⟩:=hposY
    have hys:0<∑ n∈Y\X,(1:ℚ)/n:=Finset.sum_pos (fun n hn=>hp n (Finset.mem_union_right _ (Finset.mem_sdiff.mp hn).1)) ⟨y,hy⟩
    have hs:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) sub
    change (∑ n∈X,(1:ℚ)/n)=∑ n∈Y,(1:ℚ)/n at hmass
    linarith
  have hnsub':∃ y∈Y,y∉X:=by
    by_contra! hh
    have sub:Y⊆X:=hh
    have hposX:(X\Y).Nonempty:=Finset.sdiff_nonempty.mpr (fun h=>hne (Finset.Subset.antisymm h sub))
    obtain ⟨x,hx⟩:=hposX
    have hxs:0<∑ n∈X\Y,(1:ℚ)/n:=Finset.sum_pos (fun n hn=>hp n (Finset.mem_union_left _ (Finset.mem_sdiff.mp hn).1)) ⟨x,hx⟩
    have hs:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) sub
    change (∑ n∈X,(1:ℚ)/n)=∑ n∈Y,(1:ℚ)/n at hmass
    linarith
  obtain ⟨x,hx,hx'⟩:=hnsub
  obtain ⟨y,hy,hy'⟩:=hnsub'
  exact ⟨⟨x,(Finset.mem_inter.mp hx).2,(Finset.mem_inter.mp hx).1,fun h=>hx' (Finset.mem_inter.mpr ⟨h,(Finset.mem_inter.mp hx).2⟩)⟩,
    ⟨y,(Finset.mem_inter.mp hy).2,(Finset.mem_inter.mp hy).1,fun h=>hy' (Finset.mem_inter.mpr ⟨h,(Finset.mem_inter.mp hy).2⟩)⟩⟩
#print axioms xing_equal_row_bidirectional
end
end Erdos287
