import DyadicPhysicalLocation
import Mathlib.Tactic
namespace Erdos287
theorem wide_even_backbone_generic (S:Finset ℕ) (a M:ℕ)
    (hM:2≤M) (hwide:2*a≤M)
    (hrow:∀ e:ℕ,0<e→M<2*2^e→2^e∉S)
    (hall:∀ d,a≤d→d≤M→d%2=0→d∈S):False := by
  obtain ⟨e,he,ha,hu,hh,hp⟩:=top_dyadic_in_wide_interval a M hM hwide
  exact hrow e he hh (hall _ ha hu hp)
#print axioms wide_even_backbone_generic
end Erdos287
