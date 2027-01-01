import XingFrozenGridPacking
import IndependentGapGeometry
open scoped BigOperators
namespace Erdos287
open Classical
/-- A full binary cube of gap-safe denominator choices remains
separated modulo the smooth grid: all choices of even frozen sites
are independent when the odd sites and endpoints remain selected. -/
theorem xing_frozen_gap_cube (a M K:ℕ) (F:Finset ℕ)
    (ha:0<a) (hab:a≤M)
    (hF:∀ n∈F,a<n∧n<M∧n%2=0)
    (hFactor:∀ n∈F,∃ p e:ℕ,p.Prime∧4<p∧0<e∧M<3*p^e∧¬p^e∣K∧p^e∣n):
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
  · intro S hS T hT hne
    exact xing_frozen_grid_packing D F U M K hDU hFU hd
      (fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2⟩) hFactor S T hS hT hne
#print axioms xing_frozen_gap_cube
end Erdos287
