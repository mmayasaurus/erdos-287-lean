import QuadrupleSignClassification
open scoped BigOperators
namespace Erdos287
theorem quadruple_narrow_exact_example:
    signedRecip true 5+signedRecip false 6+signedRecip false 10+signedRecip true 15=0 ∧
    ¬Nat.Coprime 5 15 ∧ ¬Nat.Coprime 6 10:=by decide +kernel

/-- A narrow cofactor family with both extreme and inner pair
coprime cannot support any exact four-carrier switch, not merely
one prescribed choice of signs. -/
theorem narrow_quad_no_coprime_switch (a b c d:ℕ) (s t u v:Bool)
    (ha:0<a) (hab:a<b) (hbc:b<c) (hcd:c<d) (hspan:d≤3*a)
    (h1:a.Coprime d) (h2:b.Coprime c):
    signedRecip s a+signedRecip t b+signedRecip u c+signedRecip v d≠0:=by
  intro h
  exact (narrow_quad_shared_factor a b c d s t u v ha hab hbc hcd hspan h).2.2.2.elim
    (fun hn=>hn h1) (fun hn=>hn h2)
theorem narrow_quad_coprime_fixture (s t u v:Bool):
    signedRecip s 11+signedRecip t 13+signedRecip u 17+signedRecip v 19≠0:=by
  exact narrow_quad_no_coprime_switch 11 13 17 19 s t u v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
#print axioms quadruple_narrow_exact_example
#print axioms narrow_quad_no_coprime_switch
#print axioms narrow_quad_coprime_fixture
end Erdos287
