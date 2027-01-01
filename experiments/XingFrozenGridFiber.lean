import XingExchangeTopBandDensity
import Mathlib.Data.Finset.Powerset
open scoped BigOperators
namespace Erdos287
open Finset Classical
noncomputable section

/-- The grid condition forces an entire fiber of patterns into a
single assignment on frozen sites, rather than merely restricting
the total count of available moves. -/
theorem xing_frozen_grid_fiber_card (C:Finset (Finset ℕ)) (A U F:Finset ℕ)
    (M K:ℕ) (hF:F⊆U) (hA:A⊆U)
    (hU:∀ n∈U,0<n∧n≤M)
    (hFactor:∀ n∈F,∃ p e:ℕ,p.Prime∧4<p∧0<e∧M<3*p^e∧¬p^e∣K∧p^e∣n)
    (hC:∀ T∈C,T⊆U∧((∑ n∈A,(1:ℚ)/n)-(∑ n∈T,(1:ℚ)/n)).den∣K):
    C.card ≤ 2^(U.card-F.card) := by
  rw [← card_sdiff_of_subset hF, ←card_powerset]
  apply card_le_card_of_injOn (fun T:Finset ℕ=>T\F)
  · intro T hT
    have hTc:T∈C:=hT
    exact mem_powerset.mpr (fun n hn =>mem_sdiff.mpr ⟨(hC T hTc).1 (mem_sdiff.mp hn).1,(mem_sdiff.mp hn).2⟩)
  · intro T hT V hV heq
    have hTc:T∈C:=hT
    have hVc:V∈C:=hV
    have htf:=xing_exchange_global_top_band_agree A T U F M K hA (hC T hTc).1 hU hFactor (hC T hTc).2
    have hvf:=xing_exchange_global_top_band_agree A V U F M K hA (hC V hVc).1 hU hFactor (hC V hVc).2
    ext n
    by_cases hn:n∈F
    · exact (htf n hn).symm.trans (hvf n hn)
    · have e:=congrArg (fun S:Finset ℕ=>n∈S) heq
      simpa [hn] using e

#print axioms xing_frozen_grid_fiber_card
end
end Erdos287
