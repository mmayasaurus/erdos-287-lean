import Mathlib.Tactic
open scoped BigOperators
/-- Numeric capacity transfer: an old prefix can lose at most d
deleted optional sites and two per newly forced hole in the prefix,
plus the possible next-site forced hole. -/
theorem frozen_prefix_shift (h x d f e old new : ℕ)
    (hx : x≤h) (hfe : f+e≤x)
    (hcap : old≤new+d+2*f+e)
    (hsub : f+min (h-x) new≤min h old) :
    min h old-(f+min (h-x) new)≤d+x := by omega
#print axioms frozen_prefix_shift

/-- A prefix-count representation of weighted mass. This is the exact
summation-by-parts identity, so a uniform count deficit translates to
a telescoping reciprocal mass bound. -/
theorem prefix_weight_identity (x : ℕ→ℚ) (w : ℕ→ℚ) (n : ℕ) :
    (∑ i∈Finset.range n,x i*w i)=
      (∑ i∈Finset.range n,(∑ j∈Finset.range (i+1),x j)*(w i-w (i+1)))+
      (∑ j∈Finset.range n,x j)*w n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ,Finset.sum_range_succ]
    ring
#print axioms prefix_weight_identity

theorem prefix_weight_bound (x y w : ℕ→ℚ) (n : ℕ) (C : ℚ)
    (hC : 0≤C) (hw : ∀ i < n,w (i+1)≤w i)
    (hcount : (∑ i∈Finset.range n,x i)=∑ i∈Finset.range n,y i)
    (hp : ∀ i < n,0≤(∑ j∈Finset.range (i+1),(x j-y j)) ∧
      (∑ j∈Finset.range (i+1),(x j-y j))≤C) :
    0≤(∑ i∈Finset.range n,x i*w i)-(∑ i∈Finset.range n,y i*w i) ∧
    (∑ i∈Finset.range n,x i*w i)-(∑ i∈Finset.range n,y i*w i)≤C*(w 0-w n) := by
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
      ∑ i∈Finset.range n,C*(w i-w (i+1)) := by
    apply Finset.sum_le_sum
    intro i hi
    have h := (hp i (Finset.mem_range.mp hi)).2
    rw [Finset.sum_sub_distrib] at h
    exact mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (hw i (Finset.mem_range.mp hi)))
  have htelAux : ∀ m : ℕ,(∑ i∈Finset.range m,C*(w i-w (i+1)))=C*(w 0-w m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,ih]
      ring
  have htel := htelAux n
  rw [htel] at hhigh
  simp only [sub_mul,Finset.sum_sub_distrib] at hlow hhigh
  constructor <;> linarith
#print axioms prefix_weight_bound
