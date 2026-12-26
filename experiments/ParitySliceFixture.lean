import ParityQuotaSlice
open scoped BigOperators
namespace Erdos287

/-- If the row must retain cofactor 2 and choose two additional sites,
the coarse cardinality interval [13,22] includes a multiple of 11.
Prescribing one odd and one even optional site shrinks it to
[13,21], excluding that multiple without testing the subsets. -/
theorem parity_slice_fixture (S:Finset ℕ) (hF:({2}:Finset ℕ)⊆S)
    (hS:S⊆{2,1,3,4})
    (hodd:((S\{2})∩{1,3}).card=1)
    (heven:((S\{2})∩{4}).card=1)
    (hpass:11∣∑ c∈S,12/c) : False := by
  apply two_class_slice_row_allowed (kGoal:=fun k j=>k=1 ∧ j=1) 11 12 {2} {1,3} {4} S
    (fun k=>4*k) (fun k=>12*k) (fun k=>3*k) (fun k=>3*k)
    (by decide) hF (hS.trans (by decide +kernel)) (by decide +kernel)
  · intro T hT
    calc
      _=∑ c∈T,4:=by simp [Nat.mul_comm]
      _≤_:=Finset.sum_le_sum (fun c hc=>by have h:=hT hc; simp only [Finset.mem_insert,Finset.mem_singleton] at h;rcases h with rfl|rfl <;> decide)
  · intro T hT
    calc
      _≤∑ c∈T,12:=Finset.sum_le_sum (fun c hc=>Nat.div_le_self _ _)
      _=_:=by simp [Nat.mul_comm]
  · intro T hT
    calc
      _=∑ c∈T,3:=by simp [Nat.mul_comm]
      _≤_:=Finset.sum_le_sum (fun c hc=>by have h:=Finset.mem_singleton.mp (hT hc);subst c;decide)
  · intro T hT
    calc
      _≤∑ c∈T,3:=Finset.sum_le_sum (fun c hc=>by have h:=Finset.mem_singleton.mp (hT hc);subst c;decide)
      _=_:=by simp [Nat.mul_comm]
  · exact ⟨hodd,heven⟩
  · intro k hk j hj h
    obtain ⟨rfl,rfl⟩:=h
    decide +kernel
  · exact hpass

#print axioms parity_slice_fixture
end Erdos287
