import ReserveCorrection
import CanonicalHighMassDensity
open scoped BigOperators
namespace Erdos287

/-- Interpolation can supply a starting mass for a certified correction
reserve, provided the reserve is still clear and the final grid
contains the residual. Explicit margin is required on both ends. -/
theorem interpolation_reserve_bridge (A C:Finset ℕ) (a b F r u v:ℕ) (z m ε:ℚ)
    (hF:0<F) (hA:gapSafe A a b)
    (hC:∀ i∈C,ClearSite A a b i ∧ i%2=r ∧ 0 < i ∧ (i ∣ F))
    (hinterval:attainsInterval C (fun i=>F/i) u v)
    (happrox:|(∑ i∈A,(1:ℚ)/i)-m|≤ε)
    (hgrid:∃ n:ℤ,(∑ i∈A,(1:ℚ)/i)-z=(n:ℚ)/F)
    (hlo:(u:ℚ)/F+ε≤m-z) (hhi:m-z≤(v:ℚ)/F-ε) :
    ∃ V⊆A,gapSafe V a b ∧ (∑ i∈V,(1:ℚ)/i)=z := by
  apply exact_reserve_correction_grid A C a b F r u v z hF hA hC hinterval hgrid
  · have hh:=abs_le.mp happrox
    linarith
  · have hh:=abs_le.mp happrox
    linarith
#print axioms interpolation_reserve_bridge
end Erdos287
