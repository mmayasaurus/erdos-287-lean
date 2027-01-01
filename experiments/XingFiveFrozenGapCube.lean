import XingFiveFrozenFiber
import XingFrozenGapCube
open scoped BigOperators
namespace Erdos287
open Classical

/-- The improved global freeze yields a larger gap-safe cube whose
different choices cannot share a smooth-grid residue. -/
theorem xing_five_frozen_gap_cube (a M K:ℕ) (F:Finset ℕ)
    (ha:0<a) (hab:a≤M)
    (hF:∀ n∈F,a<n∧n<M∧n%2=0)
    (hFactor:∀ n∈F,∃ p e:ℕ,p.Prime∧0<e∧M<6*p^e∧35<Real.log (p:ℝ)∧¬p^e∣K∧p^e∣n):
    ∃ D:Finset ℕ, D⊆Finset.Icc a M ∧ Disjoint D F ∧
      (∀ S⊆F,gapSafe (D∪S) a M) ∧
      (∀ S⊆F,∀ T⊆F,S≠T→
        ¬((∑ n∈D∪S,(1:ℚ)/n)-(∑ n∈D∪T,(1:ℚ)/n)).den∣K) := by
  let U:=Finset.Icc a M
  let D:=U\F
  have hFU:F⊆U:=fun n hn=>Finset.mem_Icc.mpr ⟨(hF n hn).1.le,(hF n hn).2.1.le⟩
  have hDU:D⊆U:=Finset.sdiff_subset
  have hd:Disjoint D F:=Finset.disjoint_left.mpr (fun n hn hf=> (Finset.mem_sdiff.mp hn).2 hf)
  refine ⟨D,hDU,hd,?_,?_⟩
  · intro S hS
    have hda:a∈D:=Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hab⟩,fun h=>by have hh:=hF a h;omega⟩
    have hdb:M∈D:=Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hab,le_rfl⟩,fun h=>by have hh:=hF M h;omega⟩
    refine ⟨Finset.mem_union_left _ hda,Finset.mem_union_left _ hdb,?_⟩
    intro i hi hiM
    by_cases hf:i∈F
    · right
      apply Finset.mem_union_left
      apply Finset.mem_sdiff.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
      intro h
      have h1: i%2=0:=(hF i hf).2.2
      have h2:(i+1)%2=0:=(hF (i+1) h).2.2
      omega
    · left
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hi,hiM.le⟩,hf⟩)
  · intro S hS T hT hne hgrid
    have hU:∀ n∈U,0<n∧n≤M:=fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2⟩
    apply hne
    ext n
    by_cases hn:n∈F
    · obtain ⟨p,e,hp,he,hM,hl,hK,hdiv⟩:=hFactor n hn
      have hh:=xing_five_cofactor_freeze (D∪S) (D∪T) U M K p e hp he
        (Finset.union_subset hDU (hS.trans hFU)) (Finset.union_subset hDU (hT.trans hFU)) hU hK hM hl hgrid n (hFU hn) hdiv
      have hnd:n∉D:=fun h=>Finset.disjoint_left.mp hd h hn
      simpa [hnd] using hh
    · exact iff_of_false (fun h=>hn (hS h)) (fun h=>hn (hT h))
#print axioms xing_five_frozen_gap_cube
end Erdos287
