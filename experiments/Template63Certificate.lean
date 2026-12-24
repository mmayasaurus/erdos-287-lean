module
public import Template63Offsets
@[expose] public section
namespace Erdos287

def template63Constraints : List (Nat × Nat) := offsetConstraints template63Offsets

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem template63_offsets_shape :
    template63Offsets.length=63 ∧ template63Offsets.Pairwise (· < ·) := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem template63_constraint_checks :
    template63Constraints.length=1953 ∧
    (∀ e∈template63Constraints,0<e.2) ∧
    (∀ e∈template63Constraints,
      template63SharedResidue≡e.1 [MOD Nat.gcd e.2 template63SharedModulus]) := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem template63_residual_check :
    (coprimeTreeCheck 12 (crtResiduals template63SharedModulus template63Constraints)).2=true := by
  decide +kernel

theorem template63_compatible :
    template63Constraints.Pairwise
      (fun a b=>a.1≡b.1 [MOD Nat.gcd a.2 b.2]) := by
  apply crtList_shared_gcd _ template63SharedResidue template63SharedModulus
    template63_constraint_checks.2.2
  apply crt_residuals_pairwise _ _ (by decide +kernel) template63_constraint_checks.2.1
  exact (coprimeTreeCheck_sound _ _).2 template63_residual_check

theorem template63_exists :
    ∃ C : List Nat,C.length=63 ∧
      C.Pairwise (fun a b=>0<a ∧ a<b ∧ b-a∣a) := by
  obtain ⟨t,ht,hs⟩:=crtList_exists _ template63_constraint_checks.2.1 template63_compatible
  let M := crtListLcm template63Constraints
  have hm : 0<M := crtList_lcm_pos _ template63_constraint_checks.2.1
  have hs' : crtListSatisfies template63Constraints (t+M) := by
    intro e he
    have hd := crtList_lcm_dvd _ e he
    have he' : t+M≡t [MOD e.2] := by
      change (t+M)%e.2=t%e.2
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,add_zero,Nat.mod_mod]
    exact he'.trans (hs e he)
  refine ⟨template63Offsets.map (fun a=>t+M+a),by simp [template63_offsets_shape.1],?_⟩
  exact shift_template_pairwise _ _ (by omega)
    (offset_constraint_mem template63Offsets template63_offsets_shape.2 _ hs')

#print axioms template63_offsets_shape
#print axioms template63_constraint_checks
#print axioms template63_residual_check
#print axioms template63_compatible
#print axioms template63_exists
end Erdos287
