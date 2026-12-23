module
public import ConflictNumeratorGCD
@[expose] public section
namespace Erdos287
open Finset
/-- Both hits imply their numerator difference is a multiple of p.
If distinct cleared numerators differ by less than p, they cannot
both hit.  This is a precise finite obstruction independent of pins. -/
theorem separated_hits_distance (p a b : ℕ) (ha : p∣a) (hb : p∣b)
    (hne : a≠b) (hp : 0<p) :
    p≤max a b-min a b := by
  by_cases h : a≤b
  · rw [max_eq_right h,min_eq_left h]
    exact Nat.le_of_dvd (by omega) (Nat.dvd_sub hb ha)
  · have hh : b≤a := by omega
    rw [max_eq_left hh,min_eq_right hh]
    exact Nat.le_of_dvd (by omega) (Nat.dvd_sub ha hb)

/-- The base pin contribution appears in both lists and cancels
from the difference.  A bounded nonzero difference can never
give competing hits at a larger prime. -/
theorem competing_hits_pin_cancellation (p k a b : ℕ)
    (ha : p∣k+a) (hb : p∣k+b) (hne : a≠b) (hp : 0<p) :
    p≤max a b-min a b := by
  have h := separated_hits_distance p (k+a) (k+b) ha hb (by omega) hp
  by_cases hh : a≤b
  · rw [max_eq_right hh,min_eq_left hh]
    rw [max_eq_right (by omega : k+a≤k+b),min_eq_left (by omega : k+a≤k+b)] at h
    omega
  · have he : b≤a := by omega
    rw [max_eq_left he,min_eq_right he]
    rw [max_eq_left (by omega : k+b≤k+a),min_eq_right (by omega : k+b≤k+a)] at h
    omega
#print axioms competing_hits_pin_cancellation
end Erdos287
