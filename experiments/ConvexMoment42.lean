import ConvexMassBarrier42
import PairwiseProductCriterion
open scoped BigOperators
namespace ConvexMoment42
open NonlinearParity42
open PairwiseProductCriterion

def menu121 : Finset (Fin 7→Bool) := Finset.univ.filter fun x=>row121 x=112
def menu169 : Finset (Fin 5→Bool) := Finset.univ.filter fun x=>row169 x=91

theorem row121_poly : ∀ x∈menu121,
    bval (x 6) ≤ bval (x 0)+bval (x 1)-2*bval (x 0)*bval (x 1) := by decide +kernel
theorem row169_poly : ∀ x∈menu169,
    bval (x 4)=1 ∧ bval (x 1)+bval (x 2)-2*bval (x 1)*bval (x 2)=0 := by decide +kernel

/-- Any two normalized local distributions agreeing on common first
and second moments would violate the row inequalities. -/
theorem no_second_moment_glue (p : (Fin 7→Bool)→ℚ) (q : (Fin 5→Bool)→ℚ)
    (hp : ∀ x∈menu121,0≤p x)
    (hpn : (∑ x∈menu121,p x)=1)
    (hqn : (∑ x∈menu169,q x)=1)
    (hz : (∑ x∈menu121,p x*bval (x 6))=∑ x∈menu169,q x*bval (x 4))
    (ha : (∑ x∈menu121,p x*bval (x 0))=∑ x∈menu169,q x*bval (x 1))
    (hb : (∑ x∈menu121,p x*bval (x 1))=∑ x∈menu169,q x*bval (x 2))
    (hab : (∑ x∈menu121,p x*(bval (x 0)*bval (x 1)))=
      ∑ x∈menu169,q x*(bval (x 1)*bval (x 2))) : False := by
  have hle : (∑ x∈menu121,p x*bval (x 6)) ≤
      ∑ x∈menu121,p x*(bval (x 0)+bval (x 1)-2*bval (x 0)*bval (x 1)) := by
    exact Finset.sum_le_sum fun i hi=>mul_le_mul_of_nonneg_left (row121_poly i hi) (hp i hi)
  have h1 : (∑ x∈menu169,q x*bval (x 4))=1 :=
    weighted_identity menu169 q _ 1 hqn fun i hi=>(row169_poly i hi).1
  have h0 : (∑ x∈menu169,q x*(bval (x 1)+bval (x 2)-2*bval (x 1)*bval (x 2)))=0 :=
    weighted_identity menu169 q _ 0 hqn fun i hi=>(row169_poly i hi).2
  have exp121 : (∑ x∈menu121,p x*(bval (x 0)+bval (x 1)-2*bval (x 0)*bval (x 1))) =
      (∑ x∈menu121,p x*bval (x 0))+(∑ x∈menu121,p x*bval (x 1))-2*(∑ x∈menu121,p x*(bval (x 0)*bval (x 1))) := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have exp169 : (∑ x∈menu169,q x*(bval (x 1)+bval (x 2)-2*bval (x 1)*bval (x 2))) =
      (∑ x∈menu169,q x*bval (x 1))+(∑ x∈menu169,q x*bval (x 2))-2*(∑ x∈menu169,q x*(bval (x 1)*bval (x 2))) := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [exp121,ha,hb,hab,hz,h1,←exp169,h0] at hle
  norm_num at hle

#print axioms no_second_moment_glue
end ConvexMoment42
