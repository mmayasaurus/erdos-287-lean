import TripleBinaryCarryBarrier
open scoped BigOperators
namespace Erdos287

/-- Adaptive threshold recovery needs only as many carry rows as
potentially fractional coordinates if the support is already known.
All other coordinates contribute known integers independently of
their positions in the weight ordering. -/
theorem adaptive_sparse_integrality (X F:Finset ℕ) (W:ℕ→ℕ) (x:ℕ→ℚ)
    (hF:F⊆X) (hp:∀ i∈F,0<W i)
    (hinj:Set.InjOn W (↑F:Set ℕ))
    (hI:∀ i∈X,i∉F→carryInteger (x i))
    (hrow:∀ i∈F,carryInteger (∑ j∈X,((W j/W i:ℕ):ℚ)*x j)):
    ∀ i∈F,carryInteger (x i):=by
  classical
  have hsmall:∀ i∈F,carryInteger (∑ j∈F,((W j/W i:ℕ):ℚ)*x j):=
    fun i hi=>restrict_integer_form X F (fun j=>W j/W i) x hF hI (hrow i hi)
  let M:=F.sup W
  have hbound:∀ i∈F,W i≤M:=fun i hi=>Finset.le_sup (f:=W) hi
  have hstrong:∀ w:ℕ,∀ i∈F,M-W i=w→carryInteger (x i):=by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro i hi hw
      let T:=F.filter (fun j=>W i<W j)
      have hT:T⊆F:=Finset.filter_subset _ _
      have ht:∀ j∈T,carryInteger (x j):=by
        intro j hj
        have hm:=Finset.mem_filter.mp hj
        have hb:=hbound j hm.1
        have hbi:=hbound i hi
        exact ih (M-W j) (by omega) j hm.1 rfl
      let A:ℕ→ℤ:=fun j=>if h:j∈T then Classical.choose (ht j h) else 0
      have hA:∀ j∈T,x j=A j:=by
        intro j hj
        simp only [A,dite_eq_left hj]
        exact Classical.choose_spec (ht j hj)
      let Q:ℤ:=∑ j∈T,((W j/W i:ℕ):ℤ)*A j
      have hQ:(∑ j∈T,((W j/W i:ℕ):ℚ)*x j)=(Q:ℚ):=by
        rw [show Q=∑ j∈T,((W j/W i:ℕ):ℤ)*A j by rfl,Int.cast_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Int.cast_mul,Int.cast_natCast,hA j hj]
      have hnot:i∉T:=by simp [T]
      have hsub:insert i T⊆F:=Finset.insert_subset_iff.mpr ⟨hi,hT⟩
      have hsum:(∑ j∈F,((W j/W i:ℕ):ℚ)*x j)=x i+(Q:ℚ):=by
        rw [←Finset.sum_subset hsub (fun j hj hn=>?_),Finset.sum_insert hnot,hQ,Nat.div_self (hp i hi),Nat.cast_one,one_mul]
        have hlt:W j<W i:=by
          have hne:j≠i:=fun h=>hn (by simp [h])
          have hneq:W j≠W i:=fun h=>hne (hinj hj hi h)
          by_contra! hle
          have hgt:W i<W j:=lt_of_le_of_ne hle (Ne.symm hneq)
          exact hn (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hj,hgt⟩))
        simp [Nat.div_eq_of_lt hlt]
      obtain ⟨z,hz⟩:=hsmall i hi
      rw [hsum] at hz
      exact ⟨z-Q,by rw [Int.cast_sub];linarith only [hz]⟩
  exact fun i hi=>hstrong _ i hi rfl

theorem adaptive_sparse_carry_budget (X F:Finset ℕ) (W:ℕ→ℕ) (x:ℕ→ℚ)
    (hF:F⊆X) (hp:∀ i∈F,0<W i)
    (hinj:Set.InjOn W (↑F:Set ℕ))
    (hI:∀ i∈X,i∉F→carryInteger (x i))
    (hrow:∀ c∈F.image W,carryInteger (∑ j∈X,((W j/c:ℕ):ℚ)*x j)):
    (F.image W).card=F.card ∧ ∀ i∈F,carryInteger (x i):=by
  refine ⟨Finset.card_image_of_injOn hinj,?_⟩
  exact adaptive_sparse_integrality X F W x hF hp hinj hI
    (fun i hi=>hrow _ (Finset.mem_image_of_mem W hi))
#print axioms adaptive_sparse_integrality
#print axioms adaptive_sparse_carry_budget
end Erdos287
