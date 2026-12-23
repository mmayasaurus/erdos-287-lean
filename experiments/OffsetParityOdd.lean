module
public import Mathlib.Algebra.Field.ZMod
public import OffsetParityMod
public import Mathlib.Data.ZMod.Basic
@[expose] public section
namespace Erdos287
open Finset
/-- The anchored parity identity for every odd prime modulus. -/
theorem odd_prime_anchored_parity (p : ℕ) [Fact p.Prime] (hodd : p≠2)
    (H : Finset (ZMod p)) (V t : ZMod p)
    (hsym : ∀ x,x∈H↔V-x∈H) :
    ((H.filter (fun x=>x-(t+t-V)∈H)).card)%2 =
      if t∈H then 1 else 0 := by
  apply anchored_correlation_parity p H V t hsym
  intro x he
  have htwo : (2:ZMod p)≠0 := by
    intro h
    have hh : p∣2 := by
      simpa using (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact hodd ((Nat.dvd_prime Nat.prime_two).mp hh |>.resolve_left (Fact.out : p.Prime).ne_one)
  have hm : (2:ZMod p)*x=2*t := by simpa [two_mul] using he
  exact mul_left_cancel₀ htwo hm
#print axioms odd_prime_anchored_parity
end Erdos287
