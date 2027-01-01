import XingFrozenGridFiber
open scoped BigOperators
namespace Erdos287
open Classical
/-- Independently toggling frozen sites gives pairwise different
smooth-grid congruence classes, regardless of the common background.
Consequently the large-prime obstruction cannot be detected solely
from a small collection of smooth-grid mass corrections. -/
theorem xing_frozen_grid_packing (D F U:Finset ℕ) (M K:ℕ)
    (hD:D⊆U) (hF:F⊆U) (hdis:Disjoint D F)
    (hU:∀ n∈U,0<n∧n≤M)
    (hFactor:∀ n∈F,∃ p e:ℕ,p.Prime∧4<p∧0<e∧M<3*p^e∧¬p^e∣K∧p^e∣n)
    (S T:Finset ℕ) (hS:S⊆F) (hT:T⊆F) (hne:S≠T):
    ¬((∑ n∈D∪S,(1:ℚ)/n)-(∑ n∈D∪T,(1:ℚ)/n)).den∣K := by
  intro hgrid
  have h:=xing_exchange_global_top_band_agree (D∪S) (D∪T) U F M K
    (Finset.union_subset hD (hS.trans hF)) (Finset.union_subset hD (hT.trans hF)) hU hFactor hgrid
  apply hne
  ext n
  by_cases hn:n∈F
  · have hnd:n∉D:=fun hd=>Finset.disjoint_left.mp hdis hd hn
    simpa [hnd] using h n hn
  · have hns:n∉S:=fun hs=>hn (hS hs)
    have hnt:n∉T:=fun ht=>hn (hT ht)
    simp [hns,hnt]
#print axioms xing_frozen_grid_packing
end Erdos287
