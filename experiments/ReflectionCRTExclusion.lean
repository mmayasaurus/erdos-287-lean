import ReflectionContactUnique
open scoped BigOperators
namespace Erdos287
/-- If the canonical residue witness for a reflection path lies
outside the allowable interval, all starts are excluded. -/
theorem reflection_residue_outside (P:Finset ℕ) (L:ℕ→List (ℤ×ℤ)) (a M z x:ℕ)
    (hp:∀ p∈P,p.Prime)
    (hz:z<∏ p∈P,p) (hM:M<∏ p∈P,p)
    (hout:z<a∨M<z) (hx:a≤x∧x≤M)
    (hZ:∀ p∈P,(p:ℤ)∣reflectPath (L p) z)
    (hX:∀ p∈P,(p:ℤ)∣reflectPath (L p) x):False:=by
  let B:=max z M
  have hB:B<∏ p∈P,p:=max_lt hz hM
  have he:=reflection_path_crt_unique P L x z B hp
    (hx.2.trans (le_max_right _ _)) (le_max_left _ _) hB hX hZ
  omega
#print axioms reflection_residue_outside
end Erdos287
