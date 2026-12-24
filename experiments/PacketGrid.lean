module
public import TwoPatternMass
public import BlockRationalTransport
public import SplitDenominators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Erdos287
/-- For a predetermined rational packet contribution, the remaining
mass must have a compatible reduced denominator. -/
theorem packet_complement_grid (u : Rat) (ys : List Nat) (D : Nat)
    (hD : 0<D) (hp : ∀ d∈ys,0<d) (hd : ∀ d∈ys,d∣D)
    (he : u+unitSum ys=1) : u.den∣D := by
  exact dvd_trans (complement_den_dvd (unitSum ys) u (by rwa [add_comm]))
    (reduced_den_divides_common_multiple ys D hD hp hd)
/-- If a packet's reduced denominator contains a factor absent from
all other contributions, that packet must be switched off. -/
theorem packet_unique_denominator (u v : Rat) (D : Nat)
    (hD : v.den∣D) (hu : ¬u.den∣D)
    (h : u+v=1) : False := by
  exact hu (dvd_trans (complement_den_dvd v u (by rwa [add_comm])) hD)
/-- The same exclusion works when the complement is a list of rational
packets as well as ordinary reciprocals. -/
theorem blockRatSum_eq_sum (vs : List Rat) : blockRatSum vs=vs.sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [blockRatSum,ih]
theorem packet_unique_in_rational_list (u : Rat) (vs : List Rat) (D : Nat)
    (hD : 0<D) (hd : ∀ v∈vs,v.den∣D) (hu : ¬u.den∣D)
    (he : u+vs.sum=1) : False := by
  exact packet_unique_denominator u vs.sum D (by simpa [blockRatSum_eq_sum] using blockRatSum_den_dvd vs D hD hd) hu he
#print axioms packet_unique_in_rational_list
end Erdos287
