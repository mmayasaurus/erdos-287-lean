import ReflectionProductLarge
open scoped BigOperators
namespace Erdos287
/-- Two fixed oriented contacts between high prime rows in the
same interval must be identical. A pair of reflection cycles
therefore cannot branch on the same directed contact. -/
theorem reflection_oriented_contact_unique (p q M x y:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hne:p≠q)
    (hph:M<p*p) (hqh:M<q*q)
    (hx:x≤M) (hy:y≤M)
    (hpx:p∣x) (hpy:p∣y) (hqx:q∣x+1) (hqy:q∣y+1):x=y:=by
  have hpx':(p:ℤ)∣reflectPath [] x:=by simpa [reflectPath] using (show (p:ℤ)∣(x:ℤ) by exact_mod_cast hpx)
  have hpy':(p:ℤ)∣reflectPath [] y:=by simpa [reflectPath] using (show (p:ℤ)∣(y:ℤ) by exact_mod_cast hpy)
  -- A two-reflection path with centers 0 and 1 realizes x+1.
  have hqx':(q:ℤ)∣reflectPath [(0,0),(0,1)] x:=by simpa [reflectPath] using (show (q:ℤ)∣(x:ℤ)+1 by exact_mod_cast hqx)
  have hqy':(q:ℤ)∣reflectPath [(0,0),(0,1)] y:=by simpa [reflectPath] using (show (q:ℤ)∣(y:ℤ)+1 by exact_mod_cast hqy)
  exact high_pair_reflection_start_unique p q M x y [] [(0,0),(0,1)] hp hq hne hph hqh hx hy hpx' hqx' hpy' hqy'
#print axioms reflection_oriented_contact_unique
end Erdos287
