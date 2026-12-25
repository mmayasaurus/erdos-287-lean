import SpacedMenuLYM
open scoped BigOperators
/-- Combine local rank windows with independent upper bounds on each rank.
The latter can come from a conflict graph, without assuming LYM in its poset. -/
theorem rank_conflict_dual {J K : Type*} [Fintype J] [Fintype K]
    (f w v u : J→ℚ) (d : K→ℚ) (R : J→K→Prop) [DecidableRel R]
    (hf : ∀ j,0≤f j) (hu : ∀ j,f j≤u j) (hv : ∀ j,0≤v j)
    (hd : ∀ k,0≤d k)
    (hw : ∀ j,w j≤v j+∑ k,if R j k then d k else 0)
    (hwin : ∀ k,(∑ j,if R j k then f j else 0)≤1) :
    ∑ j,w j*f j≤(∑ k,d k)+∑ j,v j*u j := by
  have h := window_dual_bound f (fun j=>w j-v j) d R hf hd
    (fun j=>by have hh:=hw j; linarith) hwin
  simp only [sub_mul,Finset.sum_sub_distrib] at h
  have hh : (∑ j,v j*f j)≤∑ j,v j*u j :=
    Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hu j) (hv j)
  linarith
#print axioms rank_conflict_dual

/-- A two-row compressed residual is an exclusive choice when the two
changes agree and the target is that common nonzero change. -/
theorem coupled_equal_increment {G : Type*} [AddCommGroup G]
    (a : G) (ha : a≠0) (x y : Bool) :
    (if x then a else 0)+(if y then a else 0)=a ↔ x≠y := by
  cases x <;> cases y <;> simp_all [eq_comm]
#print axioms coupled_equal_increment
