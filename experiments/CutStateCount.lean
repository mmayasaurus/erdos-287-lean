module
public import CutStateEquivalence
@[expose] public section
namespace Erdos287

/-- Equality of local states is a genuine equivalence relation. -/
theorem local_state_refl (r : Rat) (p e : Nat) (hp : p.Prime) (he : 0<e) :
    ¬p^e∣(r-r).den := by
  rw [sub_self]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (one_lt_pow₀ hp.one_lt (by omega : e≠0))

theorem local_state_symm (r s : Rat) (p e : Nat)
    (h : ¬p^e∣(r-s).den) : ¬p^e∣(s-r).den := by
  rw [show s-r= -(r-s) by ring, Rat.neg_den]
  exact h

theorem local_state_trans (r s t : Rat) (p e : Nat) (hp : p.Prime)
    (h1 : ¬p^e∣(r-s).den) (h2 : ¬p^e∣(s-t).den) :
    ¬p^e∣(r-t).den := by
  have h := low_level_add (r-s) (s-t) p e hp h1 h2
  rwa [show r-s+(s-t)=r-t by ring] at h

/-- A cut with fixed common multiple D has a finite exact state
encoding. If the difference in the cleared numerator is a
multiple of D, the states agree at every positive prime level.
The stronger statement using a specific divisor of D needs
a p-local restriction and is treated separately. -/
theorem common_integer_difference_state (r s : Rat) (z : Int)
    (p e : Nat) (hp : p.Prime) (he : 0<e)
    (h : r-s=(z:Rat)) : ¬p^e∣(r-s).den := by
  rw [h]
  simp only [Rat.den_intCast]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (one_lt_pow₀ hp.one_lt (by omega : e≠0))

#print axioms local_state_refl
#print axioms local_state_symm
#print axioms local_state_trans
#print axioms common_integer_difference_state
end Erdos287

namespace Erdos287
/-- Exact finite encoding of a state difference by a common
positive denominator and a single gcd. No enumeration of prefixes
or suffixes is needed to compare the states. -/
theorem cleared_local_state (r s : Rat) (a : Int) (D p e : Nat)
    (hD : 0<D) (h : r-s=Rat.divInt a (D:Int)) :
    (¬p^e∣(r-s).den) ↔ ¬p^e∣D/(D.gcd a.natAbs) := by
  rw [h,Rat.den_divInt]
  simp [hD.ne',Int.gcd]

#print axioms cleared_local_state
end Erdos287
