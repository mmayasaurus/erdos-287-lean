module
public import LocalValuationCarry
@[expose] public section
open scoped BigOperators
namespace Erdos287

/-- Local cleared weights are bounded by the reciprocal mass bound
using only the selected high-valuation sites. -/
theorem local_weight_sum_bound {ι : Type*} (S : Finset ι)
    (d w : ι → ℕ) (a X : ℕ)
    (ha : ∀ i ∈ S, a ≤ d i)
    (hw : ∀ i ∈ S, d i * w i = X) :
    a * (∑ i ∈ S, w i) ≤ S.card * X := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ S, X := Finset.sum_le_sum (fun i hi => by
      rw [← hw i hi]
      exact Nat.mul_le_mul_right _ (ha i hi))
    _ = _ := by simp [Nat.mul_comm]

/-- If the next h layers are empty, positivity supplies an explicit
height inequality involving the high-layer cofactor LCM alone.
Here X is p^e times that local LCM, and r is the coprime clearing
factor for the complementary denominators. -/
theorem local_carry_height {ι : Type*} (S : Finset ι)
    (d w : ι → ℕ) (a X p H h r R B : ℕ)
    (ha : ∀ i ∈ S, a ≤ d i)
    (hw : ∀ i ∈ S, d i * w i = X)
    (hpos : 0 < ∑ i ∈ S, w i)
    (hc : (p^(H+h)).Coprime r)
    (he : r*(∑ i ∈ S, w i)+p^(H+h)*R=p^(H+h)*B) :
    a*p^(H+h) ≤ S.card*X := by
  have hd := local_carry_divides p (H+h) (∑ i ∈ S, w i) r R B hc he
  exact le_trans (Nat.mul_le_mul_left a (Nat.le_of_dvd hpos hd))
    (local_weight_sum_bound S d w a X ha hw)

/-- Strict failure of the height inequality excludes any completion
with the stipulated empty valuation layers. -/
theorem local_carry_height_exclusion {ι : Type*} (S : Finset ι)
    (d w : ι → ℕ) (a X p H h r R B : ℕ)
    (ha : ∀ i ∈ S, a ≤ d i)
    (hw : ∀ i ∈ S, d i * w i = X)
    (hpos : 0 < ∑ i ∈ S, w i)
    (hc : (p^(H+h)).Coprime r)
    (hgt : S.card*X < a*p^(H+h)) :
    r*(∑ i ∈ S, w i)+p^(H+h)*R ≠ p^(H+h)*B := by
  intro he
  exact (not_le_of_gt hgt) (local_carry_height S d w a X p H h r R B ha hw hpos hc he)

#print axioms local_weight_sum_bound
#print axioms local_carry_height
#print axioms local_carry_height_exclusion
end Erdos287
