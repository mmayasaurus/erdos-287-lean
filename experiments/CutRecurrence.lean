module
public import CutJoint
public import Mathlib.Data.Nat.Factorization.Basic
@[expose] public section
namespace Erdos287

/-- If a prime power is a factor of a cut grid it must recur on both sides. -/
theorem cut_prime_power_two_sides (xs ys : List Nat) (p e : Nat)
    (hp : p.Prime) (he : 0<e)
    (hx : ∀ d ∈ xs, 0<d) (hy : ∀ d ∈ ys, 0<d)
    (h : p^e ∣ cutLCM xs ys) :
    (∃ d ∈ xs, p^e ∣ d) ∧ (∃ d ∈ ys, p^e ∣ d) := by
  exact ⟨prime_power_lcm_member xs p e hp he hx (Nat.dvd_trans h (Nat.gcd_dvd_left _ _)),
    prime_power_lcm_member ys p e hp he hy (Nat.dvd_trans h (Nat.gcd_dvd_right _ _))⟩

/-- Splitting an exact representation into more than one component whose
    LCMs are coprime cannot work: both positive partial sums would be integers. -/
theorem arbitrary_split_not_coprime (xs ys : List Nat)
    (hx : xs≠[]) (hy : ys≠[])
    (hpx : ∀ d ∈ xs, 0<d) (hpy : ∀ d ∈ ys, 0<d)
    (hs : unitSum (xs++ys)=1) :
    ¬ (listLCM xs).Coprime (listLCM ys) := by
  intro hc
  have hcap := cut_capacity xs ys hx hy hpx hpy hs
  have hG : cutLCM xs ys=1 := hc
  rw [hG] at hcap
  simp at hcap
  rw [unitSum_append] at hs
  linarith [hcap.1,hcap.2]

/-- A bipartition of positive denominators with common denominator-grid
    equal to two must split the total unit mass exactly in half. -/
theorem split_grid_two_half (xs ys : List Nat)
    (hx : xs≠[]) (hy : ys≠[])
    (hpx : ∀ d ∈ xs, 0<d) (hpy : ∀ d ∈ ys, 0<d)
    (hs : unitSum (xs++ys)=1)
    (hG : cutLCM xs ys=2) :
    unitSum xs=1/2 ∧ unitSum ys=1/2 := by
  have hcap := cut_capacity xs ys hx hy hpx hpy hs
  rw [hG] at hcap
  norm_num at hcap
  rw [unitSum_append] at hs
  constructor <;> linarith [hcap.1,hcap.2]

#print axioms cut_prime_power_two_sides
#print axioms arbitrary_split_not_coprime
#print axioms split_grid_two_half
end Erdos287
