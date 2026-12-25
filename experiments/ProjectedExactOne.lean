import Mathlib.Tactic
/-! Exact two-site relation obtained by eliminating private row variables.
The remaining set can depend on both exposed choices. -/
section
variable {G : Type*} [AddCommGroup G]
def admitted (a b t : G) (R : Bool→Bool→Set G) (x y : Bool) : Prop :=
    ∃ r∈R x y, (if x then a else 0)+(if y then b else 0)+r=t
theorem admitted_iff (a b t : G) (R : Bool→Bool→Set G) (x y : Bool) :
    admitted a b t R x y ↔ t-(if x then a else 0)-(if y then b else 0)∈R x y := by
  constructor
  · rintro ⟨r,hr,he⟩
    have h : t-(if x then a else 0)-(if y then b else 0)=r := by rw [←he]; abel
    rwa [h]
  · intro h
    refine ⟨_,h,?_⟩
    abel
theorem projected_exact_one_iff (a b t : G) (R : Bool→Bool→Set G) :
    (∀ x y, admitted a b t R x y ↔ x≠y) ↔
      t-a∈R true false ∧ t-b∈R false true ∧ t∉R false false ∧ t-a-b∉R true true := by
  constructor
  · intro h
    have h10 := h true false
    have h01 := h false true
    have h00 := h false false
    have h11 := h true true
    simp only [admitted_iff,Bool.false_eq_true,ite_false,ite_true,sub_zero] at h10 h01 h00 h11
    simp_all
  · rintro ⟨h10,h01,h00,h11⟩ x y
    cases x <;> cases y <;> simp [admitted_iff,h10,h01,h00,h11]
theorem projected_difference_witness (a b t : G) (R : Set G)
    (h : ∀ x y, admitted a b t (fun _ _=>R) x y ↔ x≠y) :
    ∃ u∈R, ∃ v∈R, u-v=a-b := by
  obtain ⟨ha,hb,_,_⟩ := (projected_exact_one_iff a b t (fun _ _=>R)).mp h
  exact ⟨t-b,hb,t-a,ha,by abel⟩
theorem saturated_no_exact_one (a b t : G) :
    ¬ (∀ x y,admitted a b t (fun _ _=>Set.univ) x y ↔ x≠y) := by
  intro h
  exact ((projected_exact_one_iff a b t (fun _ _=>Set.univ)).mp h).2.2.1 (Set.mem_univ _)
end
#print axioms projected_exact_one_iff
#print axioms projected_difference_witness
#print axioms saturated_no_exact_one
