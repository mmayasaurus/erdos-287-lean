import XingFiveFrozenEvenDensity
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- At all sufficiently large endpoints the gap-safe family contains
an exact residue-separated cube with at least M/(9 log M) switches. -/
theorem xing_five_gap_uniform_cube :
    ∃ B:ℕ,∀ M≥B,∀ K Y a:ℕ,
      0<a→2*a≤M→6*Y≤M→(∀ p:ℕ,p.Prime→Y<p→¬p∣K)→
      ∃ F D:Finset ℕ,
        (M:ℝ)/9≤(F.card:ℝ)*Real.log M∧
        D⊆Finset.Icc a M∧Disjoint D F∧
        (∀ S⊆F,gapSafe (D∪S) a M)∧
        (∀ S⊆F,∀ T⊆F,S≠T→
          ¬((∑ n∈D∪S,(1:ℚ)/n)-(∑ n∈D∪T,(1:ℚ)/n)).den∣K) := by
  obtain ⟨B,hB⟩:=xing_five_even_density
  refine ⟨B,?_⟩
  intro M hM K Y a ha haM hy hk
  obtain ⟨F,hF,hFactor,hcount⟩:=hB M hM K Y a ha haM hy hk
  obtain ⟨D,hD,hd,hgap,hsep⟩:=xing_five_frozen_gap_cube a M K F ha (by omega) hF hFactor
  exact ⟨F,D,hcount,hD,hd,hgap,hsep⟩
#print axioms xing_five_gap_uniform_cube
end
end Erdos287
