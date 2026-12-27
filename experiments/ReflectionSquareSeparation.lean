import ReflectionPairBound
open scoped BigOperators
namespace Erdos287
/-- Distinct odd prime squares are more than two apart, so two
ordinary reflection rows cannot be joined by two local contacts
of length one (independent of signs). -/
theorem ordinary_reflection_two_cycle_impossible (p q a b c d:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hne:p≠q)
    (h1:a+b=p^2) (h2:c+d=q^2)
    (h3:a≤c+1∧c≤a+1) (h4:b≤d+1∧d≤b+1):False:=by
  have hp2:=hp.two_le
  have hq2:=hq.two_le
  rcases lt_or_gt_of_ne hne with h|h
  · have he:p+1≤q:=by omega
    have hd:(p+1)^2≤q^2:=Nat.pow_le_pow_left he 2
    nlinarith
  · have he:q+1≤p:=by omega
    have hd:(q+1)^2≤p^2:=Nat.pow_le_pow_left he 2
    nlinarith
#print axioms ordinary_reflection_two_cycle_impossible
end Erdos287
