import XingMiddleGrid
import IndependentGapGeometry
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- Restoring any subset of a reserve of isolated holes preserves every
gap-safe configuration. Conversely, removing an arbitrary subset of
protected interior odd sites also preserves the gap rule. -/
theorem xing_protected_reserve_gap (A S:Finset ℕ) (a b:ℕ)
    (hA:gapSafe (A∪S) a b) (hdis:Disjoint A S)
    (hS:∀ n∈S,a<n∧n<b∧Odd n∧n-1∈A∧n+1∈A):
    ∀ T⊆S,gapSafe (A∪T) a b := by
  intro T hT
  have ha:a∈A:=by
    rcases Finset.mem_union.mp hA.1 with ha|ha
    · exact ha
    · have :=(hS a ha).1;omega
  have hb:b∈A:=by
    rcases Finset.mem_union.mp hA.2.1 with hb|hb
    · exact hb
    · have :=(hS b hb).2.1;omega
  refine ⟨Finset.mem_union_left _ ha,Finset.mem_union_left _ hb,?_⟩
  intro i hi hib
  rcases hA.2.2 i hi hib with h|h
  · rcases Finset.mem_union.mp h with h|h
    · exact Or.inl (Finset.mem_union_left _ h)
    · exact Or.inr (Finset.mem_union_left _ (hS i h).2.2.2.2)
  · rcases Finset.mem_union.mp h with h|h
    · exact Or.inr (Finset.mem_union_left _ h)
    · exact Or.inl (Finset.mem_union_left _ (by simpa using (hS (i+1) h).2.2.2.1))

/-- The exact correction can now be carried out inside any protected
reserve with a residual on its odd LCM grid. This is a conditional
sum-one construction, not a claimed counterexample. -/
theorem xing_protected_exact_correction (k:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ B A:Finset ℕ,∀ r a b:ℕ,
      B.card≤2^(5*h/2) →
      let Q:=xingOddLCM (2^y)
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q)\B
      gapSafe (A∪S) a b → Disjoint A S →
      (∀ n∈S,a<n∧n<b∧Odd n∧n-1∈A∧n+1∈A) →
      0<r → (∑ n∈S,(1:ℚ)/n)/4≤(r:ℚ)/Q →
      (r:ℚ)/Q≤3*(∑ n∈S,(1:ℚ)/n)/4 →
      (∑ n∈A,(1:ℚ)/n)+(r:ℚ)/Q=1 →
      ∃ T⊆S,gapSafe (A∪T) a b ∧ ∑ n∈A∪T,(1:ℚ)/n=1 := by
  filter_upwards [xing_middle_grid k hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro B A r a b hB
  dsimp
  intro hA hd hS hr hlo hhi hsum
  obtain ⟨T,hT,he⟩:=hs B r hB hr hlo hhi
  refine ⟨T,hT,xing_protected_reserve_gap _ _ a b hA hd hS T hT,?_⟩
  rw [Finset.sum_union (hd.mono_right hT),he]
  exact hsum

#print axioms xing_protected_reserve_gap
#print axioms xing_protected_exact_correction
end Erdos287
