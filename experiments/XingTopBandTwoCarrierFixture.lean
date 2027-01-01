import XingTopBandReserveMassCap
import IndependentGapGeometry
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Two carriers at 31 and 62 can never change on the specified
grid, while 60 is allowed. The original pool can cross target 1,
but the remaining pool cannot. -/
theorem xing_top_band_two_carrier_fixture :
    let U:=Finset.Icc 24 64
    let P:Finset ℕ:={31,60,62}
    let A:=U\P
    gapSafe A 24 64 ∧
    (∀ T⊆P,gapSafe (A∪T) 24 64) ∧
    (∑ n∈A∪P,(1:ℚ)/n)≥1 ∧
    (∀ T⊆P, (-(∑ n∈T,(1:ℚ)/n)).den∣38137641422671686048753600 →
      (∑ n∈A∪T,(1:ℚ)/n)<1) := by
  dsimp
  let U:=Finset.Icc 24 64
  let P:Finset ℕ:={31,60,62}
  let A:=U\P
  have hgap:gapSafe A 24 64:=by
    refine ⟨by decide,by decide,?_⟩
    intro i hi hm
    interval_cases i <;> decide
  refine ⟨hgap,?_,?_,?_⟩
  · intro T hT
    refine ⟨Finset.mem_union_left _ hgap.1,Finset.mem_union_left _ hgap.2.1,?_⟩
    intro i hi hm
    rcases hgap.2.2 i hi hm with h|h
    · exact Or.inl (Finset.mem_union_left _ h)
    · exact Or.inr (Finset.mem_union_left _ h)
  · change (1:ℚ)≤∑ n∈A∪P,(1:ℚ)/n
    decide +kernel
  · intro T hT hg
    have ha:A⊆U:=Finset.sdiff_subset
    have hp:P⊆U:=by decide
    have hd:Disjoint A T:=(show Disjoint A P by decide).mono_right hT
    have hU:∀ n∈U,0<n∧n≤64:=fun n hn=>⟨by have h:24≤n:=(Finset.mem_Icc.mp hn).1;omega,(Finset.mem_Icc.mp hn).2⟩
    have hf:∀ n∈({31,62}:Finset ℕ),∃ p e:ℕ,p.Prime∧4<p∧0<e∧64<3*p^e∧¬p^e∣38137641422671686048753600∧p^e∣n:=by
      intro n hn
      have hn':n=31∨n=62:=by simpa using hn
      rcases hn' with rfl|rfl <;>
        exact ⟨31,1,by norm_num,by decide,by decide,by decide,by decide,by decide⟩
    have h:=xing_top_band_reserve_mass_cap A T U P {31,62} 64 38137641422671686048753600 ha (hT.trans hp) hd hT hU hf hg
    change (∑ n∈A∪T,(1:ℚ)/n)<1
    rw [Finset.sum_union hd]
    have hh:(∑ n∈A,(1:ℚ)/n)+(∑ n∈P\({31,62}:Finset ℕ),(1:ℚ)/n)<1:=by decide +kernel
    linarith
#print axioms xing_top_band_two_carrier_fixture
end
end Erdos287
