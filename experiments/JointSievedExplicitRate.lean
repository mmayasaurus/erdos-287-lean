import JointSievedCutoff
open scoped BigOperators
namespace Erdos287

/-- Uniform explicit cost for any watched set, even when the set
changes with M. The exponential term depends only on cardinality. -/
theorem joint_sieved_explicit_rate (P:Finset ℕ) (a M B R:ℕ)
    (ha:0<a) (hwide:2*a<M)
    (hP:∀ p∈P,p.Prime ∧ p≤B) (hPne:P.Nonempty)
    (hR:P.card≤R) (hB:0<B)
    (hM:16*R*(max ((64*(4*B*R)*R)^2) (16*(4*B*R)*2^R))*(4*B*R)≤M) :
    ∃ h:ℕ→ℕ,
      let I:=Finset.Icc a M
      let H:=highCarrierSupport I P (fun p=>p^h p)
      let K:=max ((64*(4*B*R)*R)^2) (16*(4*B*R)*2^R)
      H.card≤R*K ∧
      ((∃ A⊆I,gapSafe A a M ∧
        (∀ p∈P,p^Nat.log p M∣∑ n∈A,Nat.lcmUpto M/n) ∧
        (I\A).card≤R*K+∑ p∈P,(h p-1)) ↔
       (∃ F⊆H,a∉F ∧ M∉F ∧ separatedHoles F ∧
         ∀ p∈P,p^(Nat.log p M-h p+1)∣∑ n∈H\F,Nat.lcmUpto M/n)) := by
  classical
  let A:=4*B*R
  let K:=max ((64*A*R)^2) (16*A*2^R)
  have hA:∀ p∈P,4*p*P.card≤A:=fun p hp=>Nat.mul_le_mul (Nat.mul_le_mul_left 4 (hP p hp).2) hR
  have hK:(64*A*P.card)^2≤K:=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left (64*A) hR) 2).trans (le_max_left _ _)
  have hKexp:16*A*2^P.card≤K:=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hR)).trans (le_max_right _ _)
  have hM':16*P.card*K*A≤M:=
    (Nat.mul_le_mul_right A (Nat.mul_le_mul_right K (Nat.mul_le_mul_left 16 hR))).trans hM
  obtain ⟨h,hh⟩:=joint_sieved_cutoff_exists P M K A (fun p hp=>(hP p hp).1) hPne hA hK hM'
  refine ⟨h,?_,?_⟩
  · exact (joint_cutoff_card P a M K h ha (fun p hp=>⟨(hh p hp).1,(hh p hp).2.2.2.1⟩)).trans (Nat.mul_le_mul_right K hR)
  · constructor
    · rintro ⟨S,hS,hgap,hpass,_⟩
      exact joint_high_test_necessary S (Finset.Icc a M) P M a h rfl ha hS hgap
        (fun p hp=>⟨(hh p hp).1,(hh p hp).2.1,(hh p hp).2.2.1⟩) hpass
    · intro hF
      obtain ⟨S,hS,hgap,hpass,hcount⟩:=(joint_sieved_sparse_feasibility P h a M K A ha hwide hh hA hK hKexp hM').mpr hF
      exact ⟨S,hS,hgap,hpass,hcount.trans (Nat.add_le_add_right (Nat.mul_le_mul_right K hR) _)⟩
#print axioms joint_sieved_explicit_rate
end Erdos287
