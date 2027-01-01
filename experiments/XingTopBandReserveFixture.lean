import XingTopBandReserveMassCap
import IndependentGapGeometry
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- The 4–10 gap-safe baseline and two optional sites demonstrate a
strict mass pruning: the whole pool reaches 1, but deleting the
grid-forbidden site 7 leaves even the maximum mass below 1. -/
theorem xing_top_band_reserve_fixture :
    let A:Finset ℕ:={4,6,8,9,10}
    let P:Finset ℕ:={5,7}
    gapSafe A 4 10 ∧
    (∀ T⊆P,gapSafe (A∪T) 4 10) ∧
    (∑ n∈A∪P,(1:ℚ)/n)≥1 ∧
    (∀ T⊆P, (-(∑ n∈T,(1:ℚ)/n)).den∣60 →
      (∑ n∈A∪T,(1:ℚ)/n)<1) := by
  dsimp
  let A:Finset ℕ:={4,6,8,9,10}
  let P:Finset ℕ:={5,7}
  have hgap:gapSafe A 4 10:=by
    refine ⟨by decide,by decide,?_⟩
    intro i hi hm
    interval_cases i <;> decide
  refine ⟨hgap,?_,by norm_num,?_⟩
  · intro T hT
    refine ⟨Finset.mem_union_left _ hgap.1,Finset.mem_union_left _ hgap.2.1,?_⟩
    intro i hi hm
    rcases hgap.2.2 i hi hm with h|h
    · exact Or.inl (Finset.mem_union_left _ h)
    · exact Or.inr (Finset.mem_union_left _ h)
  · intro T hT hg
    let U:=Finset.Icc 4 10
    have ha:A⊆U:=by decide
    have hp:P⊆U:=by decide
    have hd:Disjoint A T:=(show Disjoint A P by decide).mono_right hT
    have hU:∀ n∈U,0<n∧n≤10:=fun n hn=>⟨by have h:4≤n:=(Finset.mem_Icc.mp hn).1;omega,(Finset.mem_Icc.mp hn).2⟩
    have hf:∀ n∈({7}:Finset ℕ),∃ p e:ℕ,p.Prime∧4<p∧0<e∧10<3*p^e∧¬p^e∣60∧p^e∣n:=by
      intro n hn
      have hn':n=7:=Finset.mem_singleton.mp hn
      subst n
      exact ⟨7,1,by norm_num,by decide,by decide,by decide,by decide,by decide⟩
    have h:=xing_top_band_reserve_mass_cap A T U P {7} 10 60 ha (hT.trans hp) hd hT hU hf hg
    change (∑ n∈A∪T,(1:ℚ)/n)<1
    rw [Finset.sum_union hd]
    have hh:(∑ n∈A,(1:ℚ)/n)+(∑ n∈P\({7}:Finset ℕ),(1:ℚ)/n)<1:=by norm_num [A,P]
    linarith
#print axioms xing_top_band_reserve_fixture
end
end Erdos287
