import JointSweepMassBudget
open scoped BigOperators
namespace Erdos287

/-- Explicit upper bounds suffice uniformly even if the watched
prime set varies with the endpoint. -/
theorem joint_growing_prime_budget (P:Finset ℕ) (a M B R:ℕ)
    (ha:0<a) (hwide:2*a<M)
    (hP:∀ p∈P,p.Prime ∧ p≤B) (hPne:P.Nonempty)
    (hR:P.card≤R) (hB:1≤B)
    (hM:16*R*(64*B^R*R)^2*B^R≤M) :
    ∃ h:ℕ→ℕ,
      let I:=Finset.Icc a M
      let H:=highCarrierSupport I P (fun p=>p^h p)
      H.card≤R*(64*B^R*R)^2 ∧
      ((∃ A⊆I,gapSafe A a M ∧
        (∀ p∈P,p^Nat.log p M∣∑ n∈A,Nat.lcmUpto M/n) ∧
        (I\A).card≤R*(64*B^R*R)^2+∑ p∈P,(h p-1)) ↔
       (∃ F⊆H,a∉F ∧ M∉F ∧ separatedHoles F ∧
         ∀ p∈P,p^(Nat.log p M-h p+1)∣∑ n∈H\F,Nat.lcmUpto M/n)) := by
  classical
  let C:=∏ p∈P,p
  let K:=(64*C*P.card)^2
  have hC:C≤B^R:=by
    calc
      C≤∏ p∈P,B := Finset.prod_le_prod (fun p hp=>(hP p hp).2)
      _=B^P.card := by simp
      _≤B^R := Nat.pow_le_pow_right (by omega) hR
  have hK:K≤(64*B^R*R)^2:=by
    apply Nat.pow_le_pow_left
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hC) hR
  have hM':16*P.card*K*C≤M:=
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 16 hR) hK) hC).trans hM
  obtain ⟨h,hh⟩:=joint_cutoff_exists P M K (fun p hp=>(hP p hp).1) hPne rfl hM'
  refine ⟨h,?_,?_⟩
  · exact (joint_cutoff_card P a M K h ha (fun p hp=>⟨(hh p hp).1,(hh p hp).2.2.2.1⟩)).trans (Nat.mul_le_mul hR hK)
  · 
    constructor
    · rintro ⟨A,hA,hgap,hpass,_⟩
      exact joint_high_test_necessary A (Finset.Icc a M) P M a h rfl ha hA hgap
        (fun p hp=>⟨(hh p hp).1,(hh p hp).2.1,(hh p hp).2.2.1⟩) hpass
    · intro hF
      obtain ⟨A,hA,hgap,hpass,hcard⟩:=
        (joint_fixed_prime_sparse_feasibility P h a M K ha hwide hh rfl hM').mpr hF
      exact ⟨A,hA,hgap,hpass,hcard.trans (Nat.add_le_add_right (Nat.mul_le_mul hR hK) _)⟩
#print axioms joint_growing_prime_budget
end Erdos287
