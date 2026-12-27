import PrunedDenseAbsorber
open scoped BigOperators
namespace Erdos287

/-- Equal-cardinality choices in a pruned reserve preserve the
affine residue class of the common integer numerator. -/
theorem pruned_count_affine_residue (U A:Finset ℕ) (D g w0:ℕ)
    (hA:A⊆U)
    (hW:∀ d∈U,Nat.ModEq g (D/d) w0):
    Nat.ModEq g (∑ d∈A,D/d) (A.card*w0):=by
  classical
  have h:Nat.ModEq g (∑ d∈A,D/d) (∑ _d∈A,w0):=Nat.ModEq.sum (fun d hd=>hW d (hA hd))
  simpa using h

/-- A pruned reserve can have the same LCM but lose a cardinality
class of exact target masses. -/
def countReserveBefore:Finset ℕ:={12,20,30}
def countReserveAfter:Finset ℕ:={12,20}
theorem count_reserve_grid_persists :
    countReserveBefore.lcm id=60 ∧ countReserveAfter.lcm id=60:=by decide +kernel
theorem count_reserve_affine_forbid (A:Finset ℕ)
    (hA:A⊆countReserveAfter) (hc:A.card=1)
    (ht:gridMass A=4/60):False:=by
  have h:=pruned_count_affine_residue countReserveAfter A 60 2 1 hA
    (by decide +kernel)
  have hnum:(∑ d∈A,60/d)=4:=by
    have hdiv:∀ d∈A,d∣60:=fun d hd=>(show ∀ d∈countReserveAfter,d∣60 from by decide +kernel) d (hA hd)
    have hpos:∀ d∈A,0<d:=fun d hd=>(show ∀ d∈countReserveAfter,0<d from by decide +kernel) d (hA hd)
    have he:(∑ d∈A,((60/d:ℕ):ℚ))=60*gridMass A:=by
      rw [gridMass,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Nat.cast_div (hdiv d hd) (by exact_mod_cast (hpos d hd).ne')]
      ring
    rw [ht] at he
    norm_num at he
    exact_mod_cast he
  rw [hnum,hc] at h
  exact (by decide : ¬Nat.ModEq 2 4 1) h

#print axioms pruned_count_affine_residue
#print axioms count_reserve_affine_forbid
end Erdos287
