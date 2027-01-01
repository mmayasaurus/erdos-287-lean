import XingShortExchangeMassBound
import IndependentGapGeometry
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- Frozen sites force their neighboring denominator if omitted.
Any permitted short exchange must also retain these pins. -/
theorem xing_short_exchange_frozen_neighbors (A B U F:Finset ℕ) (a b L K Y:ℕ)
    (hA:A⊆U) (hB:B⊆U) (hU:∀ n∈U,0<n∧a≤n∧n≤a+L)
    (hF:F⊆U) (hKY:∀ p:ℕ,p.Prime→Y<p→¬p∣K)
    (hFactor:∀ n∈F,∃ p:ℕ,p.Prime∧L<p∧Y<p∧p∣n)
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K)
    (hgapA:gapSafe A a b) (hgapB:gapSafe B a b):
    ∀ n∈F,n∉A→a<n→n<b→n-1∈A∩B∧n+1∈A∩B := by
  have hagree:=xing_short_grid_exchange_agreement A B U F a L K Y hA hB hU hF hKY hFactor hgrid
  intro n hn hna hal hnb
  have hnb':n∉B:=fun h=>hna ((hagree n hn).mpr h)
  have hprev:n-1+1=n:=by omega
  have ha' :=(hgapA.2.2 (n-1) (by omega) (by omega)).resolve_right (by rwa [hprev])
  have hb' :=(hgapB.2.2 (n-1) (by omega) (by omega)).resolve_right (by rwa [hprev])
  exact ⟨Finset.mem_inter.mpr ⟨ha',hb'⟩,
    Finset.mem_inter.mpr ⟨(hgapA.2.2 n hal.le hnb).resolve_left hna,(hgapB.2.2 n hal.le hnb).resolve_left hnb'⟩⟩

#print axioms xing_short_exchange_frozen_neighbors
end
end Erdos287
