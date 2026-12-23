module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Basic
@[expose] public section
namespace Erdos287
/-- If the cofactor height is K, two reciprocal differences have
cleared numerators of size at most K³. Above that (not K⁴) modulus,
modular coincidence must already be rational equality. -/
theorem reciprocal_difference_no_wrap (p K a b c d : ℕ)
    (ha : a≤b) (hc : c≤d) (hbK : b≤K) (hdK : d≤K)
    (hp : K^3<p)
    (hm : ((b-a)*c*d)%p=((d-c)*a*b)%p) :
    (b-a)*c*d=(d-c)*a*b := by
  have h1 : (b-a)*c*d≤K^3 := by
    have hb : b-a≤K := by omega
    have hcc : c≤K := hc.trans hdK
    have h := Nat.mul_le_mul (Nat.mul_le_mul hb hcc) hdK
    simpa [pow_succ] using h
  have h2 : (d-c)*a*b≤K^3 := by
    have hd : d-c≤K := by omega
    have haa : a≤K := ha.trans hbK
    have h := Nat.mul_le_mul (Nat.mul_le_mul hd haa) hbK
    simpa [pow_succ] using h
  rwa [Nat.mod_eq_of_lt (h1.trans_lt hp),Nat.mod_eq_of_lt (h2.trans_lt hp)] at hm
#print axioms reciprocal_difference_no_wrap
end Erdos287
