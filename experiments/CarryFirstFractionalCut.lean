import AlternatingCarryComponents
open scoped BigOperators
namespace Erdos287

/-- Every nonintegral vector has an explicit violated carry
threshold: the first fractional coordinate in weight order. -/
theorem first_fractional_cut (n:ℕ) (W:ℕ→ℕ) (x:ℕ→ℚ)
    (hp:∀ i<n,0<W i)
    (ho:∀ i<n,∀ j<n,i<j→W j<W i)
    (h:∃ i<n,¬carryInteger (x i)):
    ∃ i<n,¬carryInteger (∑ j∈Finset.range n,((W j/W i:ℕ):ℚ)*x j):=by
  classical
  let i:=Nat.find h
  have hi:i<n∧¬carryInteger (x i):=Nat.find_spec h
  have hprev:∀ j < i,carryInteger (x j):=by
    intro j hj
    by_contra! hnot
    exact Nat.find_min h hj ⟨by omega,hnot⟩
  refine ⟨i,hi.1,?_⟩
  intro hrow
  let J:=Finset.range i
  have hI:∀ j∈J,carryInteger (x j):=fun j hj=>hprev j (Finset.mem_range.mp hj)
  let z:ℕ→ℤ:=fun j=>if h:j∈J then Classical.choose (hI j h) else 0
  have hz:∀ j∈J,x j=z j:=by
    intro j hj
    simp only [z,dite_eq_left hj]
    exact Classical.choose_spec (hI j hj)
  let Q:ℤ:=∑ j∈J,((W j/W i:ℕ):ℤ)*z j
  have hQ:(∑ j∈J,((W j/W i:ℕ):ℚ)*x j)=(Q:ℚ):=by
    rw [show Q=∑ j∈J,((W j/W i:ℕ):ℤ)*z j by rfl,Int.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Int.cast_mul,Int.cast_natCast,hz j hj]
  have hsub:Finset.range (i+1)⊆Finset.range n:=Finset.range_mono (by omega)
  have hs:(∑ j∈Finset.range n,((W j/W i:ℕ):ℚ)*x j)=(Q:ℚ)+x i:=by
    rw [←Finset.sum_subset hsub (fun j hj hnot=>?_),Finset.sum_range_succ,hQ,Nat.div_self (hp i hi.1),Nat.cast_one,one_mul]
    have hji:i<j:=by simp [Finset.mem_range] at hnot;omega
    rw [Nat.div_eq_of_lt (ho i hi.1 j (Finset.mem_range.mp hj) hji)]
    simp
  obtain ⟨v,hv⟩:=hrow
  rw [hs] at hv
  exact hi.2 ⟨v-Q,by rw [Int.cast_sub];linarith only [hv]⟩

/-- A nonintegral carry value splits the feasible cube into two
branches. Every integral candidate lies in one of the branches,
and the offending vertex itself lies in neither. -/
theorem integer_carry_split (v:ℚ) (hv:¬carryInteger v):
    ∃ k:ℤ,(k:ℚ)<v ∧ v<(k:ℚ)+1 ∧
      ∀ z:ℚ,carryInteger z→z≤(k:ℚ)∨(k:ℚ)+1≤z:=by
  let k:=⌊v⌋
  have hl:(k:ℚ)≤v:=Int.floor_le v
  have hr:v<(k:ℚ)+1:=Int.lt_floor_add_one v
  have hlt:(k:ℚ)<v:=lt_of_le_of_ne hl (fun h=>hv ⟨k,h.symm⟩)
  refine ⟨k,hlt,hr,?_⟩
  intro z hz
  obtain ⟨j,hj⟩:=hz
  rw [hj]
  rcases (show j≤k∨k+1≤j by omega) with h|h
  · left;exact_mod_cast h
  · right;exact_mod_cast h

#print axioms first_fractional_cut
#print axioms integer_carry_split
end Erdos287
