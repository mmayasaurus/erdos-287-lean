import Cascade114Data
open scoped BigOperators
namespace BlockCascade114
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem base_exact :
    (D:ℚ)*((fixed.map fun d=>(1:ℚ)/d).sum +
       ∑ i : Fin 114,(1:ℚ)/(start i+1:ℕ))=(base:ℚ) := by decide +kernel

#print axioms base_exact
end BlockCascade114
