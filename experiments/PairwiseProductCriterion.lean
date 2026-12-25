import Mathlib.Tactic
open scoped BigOperators
namespace PairwiseProductCriterion

/-- If a local distribution is supported on exact row assignments,
every local polynomial valid on those assignments remains valid in
expectation. This is the common-product counterpart of the first
moment mixture lemma. -/
theorem weighted_inequality {ι : Type*} (S : Finset ι) (prob P : ι→ℚ)
    (t : ℚ) (hp : ∀ i∈S,0≤prob i)
    (hs : (∑ i∈S,prob i)=1)
    (hP : ∀ i∈S,P i≤t) :
    (∑ i∈S,prob i*P i)≤t := by
  calc
    _ ≤ ∑ i∈S,prob i*t := Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (hP i hi) (hp i hi)
    _ = t := by rw [←Finset.sum_mul,hs,one_mul]

theorem weighted_identity {ι : Type*} (S : Finset ι) (prob P : ι→ℚ)
    (t : ℚ) (hs : (∑ i∈S,prob i)=1) (hP : ∀ i∈S,P i=t) :
    (∑ i∈S,prob i*P i)=t := by
  calc
    _ = ∑ i∈S,prob i*t := Finset.sum_congr rfl fun i hi=>by rw [hP i hi]
    _ = t := by rw [←Finset.sum_mul,hs,one_mul]

/-- For a Boolean triple, z=1 requires a≠b exactly when
z≤(a−b)^2. This is a real degree-two inequality. -/
def bval (a : Bool) : ℚ := if a then 1 else 0
theorem conditional_ineq : ∀ a b z : Bool,(z=true→a≠b) →
    bval z≤(bval a-bval b)^2 := by decide +kernel
theorem equality_ineq : ∀ a b z : Bool,(z=true∧a=b) →
    bval z=1 ∧ (bval a-bval b)^2=0 := by decide +kernel

/-- If two row distributions agree on the first and the shared
pair moment, the opposite conditional relations cannot coexist. -/
theorem moment_conflict (Ez Ea Eb Eab : ℚ)
    (h1 : Ez≤Ea+Eb-2*Eab) (h2 : Ez=1)
    (h3 : Ea+Eb-2*Eab=0) : False := by linarith

#print axioms weighted_inequality
#print axioms weighted_identity
#print axioms moment_conflict
end PairwiseProductCriterion
