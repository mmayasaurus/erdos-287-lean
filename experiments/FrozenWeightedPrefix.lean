import FrozenEnvelopePrefix
open scoped BigOperators
theorem prefix_weight_local_bound (x y w : ℕ→ℚ) (n : ℕ) (C : ℕ→ℚ)
    (hw : ∀ i < n,w (i+1)≤w i)
    (hcount : (∑ i∈Finset.range n,x i)=∑ i∈Finset.range n,y i)
    (hp : ∀ i < n,0≤(∑ j∈Finset.range (i+1),(x j-y j)) ∧
      (∑ j∈Finset.range (i+1),(x j-y j))≤C i) :
    0≤(∑ i∈Finset.range n,x i*w i)-(∑ i∈Finset.range n,y i*w i) ∧
    (∑ i∈Finset.range n,x i*w i)-(∑ i∈Finset.range n,y i*w i)≤∑ i∈Finset.range n,C i*(w i-w (i+1)) := by
  have hz := prefix_weight_identity (fun i=>x i-y i) w n
  have he : (∑ j∈Finset.range n,(x j-y j))=0 := by rw [Finset.sum_sub_distrib,hcount,sub_self]
  rw [he,zero_mul,add_zero] at hz
  simp only [sub_mul,Finset.sum_sub_distrib] at hz
  have hlow : 0≤∑ i∈Finset.range n,((∑ j∈Finset.range (i+1),x j)-(∑ j∈Finset.range (i+1),y j))*(w i-w (i+1)) := by
    apply Finset.sum_nonneg
    intro i hi
    have h := (hp i (Finset.mem_range.mp hi)).1
    rw [Finset.sum_sub_distrib] at h
    exact mul_nonneg h (sub_nonneg.mpr (hw i (Finset.mem_range.mp hi)))
  have hhigh : (∑ i∈Finset.range n,((∑ j∈Finset.range (i+1),x j)-(∑ j∈Finset.range (i+1),y j))*(w i-w (i+1)))≤
      ∑ i∈Finset.range n,C i*(w i-w (i+1)) := by
    apply Finset.sum_le_sum
    intro i hi
    have h := (hp i (Finset.mem_range.mp hi)).2
    rw [Finset.sum_sub_distrib] at h
    exact mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (hw i (Finset.mem_range.mp hi)))
  simp only [sub_mul,Finset.sum_sub_distrib] at hlow hhigh
  constructor <;> linarith
#print axioms prefix_weight_local_bound
