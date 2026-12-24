module
public import TwoPatternMass
public import BlockRationalTransport
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Erdos287
/-- If several packet rows have the same nonzero contribution, their
combined contribution is an integer multiple of one rational. -/
theorem binary_packet_coalesce (xs : List Rat) (r : Rat)
    (h : ∀ x∈xs,x=0 ∨ x=r) :
    ∃ k : Nat, k≤xs.length ∧ xs.sum=(k:Rat)*r := by
  induction xs with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons a as ih =>
    obtain ⟨k,hk,hs⟩ := ih (fun x hx=>h x (by simp [hx]))
    rcases h a (by simp) with ha|ha
    · refine ⟨k,by simp;omega,?_⟩
      simp [ha,hs]
    · refine ⟨k+1,by simp;omega,?_⟩
      simp [ha,hs,Nat.cast_add,add_mul,add_comm]
/-- Exact rational compression can be used without claiming that
the replacement unit denominator belongs to the original gap-constrained list. -/
theorem packet_coalesce_unit (xs : List Rat) (D : Nat)
    (h : ∀ x∈xs,x=0 ∨ x=(1:Rat)/D) :
    ∃ k : Nat,k≤xs.length ∧ xs.sum=(k:Rat)/(D:Rat) := by
  obtain ⟨k,hk,hs⟩ := binary_packet_coalesce xs ((1:Rat)/D) h
  exact ⟨k,hk,by simpa [div_eq_mul_inv] using hs⟩
#print axioms binary_packet_coalesce
#print axioms packet_coalesce_unit
end Erdos287
