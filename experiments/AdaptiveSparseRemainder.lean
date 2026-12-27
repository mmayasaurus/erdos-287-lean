import AdaptiveSparseCarry
open scoped BigOperators
namespace Erdos287

/-- Exact cleared mass transfers the sparse adaptive quotient
certificate back to the integer remainder carry constraints. -/
theorem adaptive_sparse_remainder (n D:ℕ) (F:Finset ℕ) (W:ℕ→ℕ) (x:ℕ→ℚ)
    (hF:F⊆Finset.range n) (hp:∀ i∈F,0<W i)
    (hinj:Set.InjOn W (↑F:Set ℕ))
    (hI:∀ i<n,i∉F→carryInteger (x i))
    (hmass:∑ j∈Finset.range n,(W j:ℚ)*x j=D)
    (hrow:∀ c∈F.image W,∃ z:ℤ,
      ∑ j∈Finset.range n,((W j%c:ℕ):ℚ)*x j =
        (D%c:ℕ)+(c:ℚ)*(z:ℚ)):
    (F.image W).card=F.card ∧ ∀ i∈F,carryInteger (x i):=by
  apply adaptive_sparse_carry_budget (Finset.range n) F W x hF hp hinj
    (fun i hi=>hI i (Finset.mem_range.mp hi))
  intro c hc
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hc
  exact fractional_carry_implies_quotient n D (W i) W x (hp i hi) hmass (hrow _ (Finset.mem_image_of_mem W hi))

/-- For reciprocal weights, the clearing denominator gives unique
positive weights at distinct positive denominators. -/
theorem reciprocal_sparse_weight_injective (F:Finset ℕ) (D:ℕ) (v:ℕ→ℕ)
    (hD:0<D) (hv:∀ i∈F,0<v i∧v i∣D)
    (hinj:Set.InjOn v (↑F:Set ℕ)):
    (∀ i∈F,0<D/v i) ∧ Set.InjOn (fun i=>D/v i) (↑F:Set ℕ):=by
  have hp:∀ i∈F,0<D/v i:=fun i hi=>Nat.div_pos (Nat.le_of_dvd hD (hv i hi).2) (hv i hi).1
  refine ⟨hp,?_⟩
  intro i hi j hj h
  have hi':i∈F:=hi
  have hj':j∈F:=hj
  apply hinj hi hj
  have h1:=Nat.div_mul_cancel (hv i hi').2
  have h2:=Nat.div_mul_cancel (hv j hj').2
  change D/v i=D/v j at h
  rw [←h] at h2
  exact Nat.eq_of_mul_eq_mul_left (hp i hi') (h1.trans h2.symm)

#print axioms adaptive_sparse_remainder
#print axioms reciprocal_sparse_weight_injective
end Erdos287
