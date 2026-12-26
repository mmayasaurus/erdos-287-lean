import JointSweepStep
open scoped BigOperators
namespace Erdos287

/-- For a fixed finite set of watched primes, simultaneous full
prime-adic endpoint feasibility is equivalent to a bounded
joint high-support test. Every remaining positive valuation
layer can be repaired in decreasing physical-scale order. -/
theorem joint_fixed_prime_iff (P:Finset ℕ) (h:ℕ→ℕ) (a M K:ℕ)
    (ha:0<a) (hwide:2*a<M)
    (hP:∀ p∈P,p.Prime ∧ 1≤h p ∧ h p≤Nat.log p M ∧ M≤K*p^h p ∧
      ∀ j<h p,K*p^j<M)
    (hK:K=(64*(∏ p∈P,p)*P.card)^2)
    (hMK:16*P.card*K*(∏ p∈P,p)≤M) :
    let I:=Finset.Icc a M
    let H:=highCarrierSupport I P (fun p=>p^h p)
    (∃ A⊆I,gapSafe A a M ∧ ∀ p∈P,p^Nat.log p M∣∑ n∈A,Nat.lcmUpto M/n) ↔
    (∃ F⊆H,a∉F ∧ M∉F ∧ separatedHoles F ∧
      ∀ p∈P,p^(Nat.log p M-h p+1)∣∑ n∈H\F,Nat.lcmUpto M/n) := by
  classical
  dsimp only
  let I:=Finset.Icc a M
  let H:=highCarrierSupport I P (fun p=>p^h p)
  constructor
  · rintro ⟨A,hA,hgap,hpass⟩
    exact joint_high_test_necessary A I P M a h rfl ha hA hgap
      (fun p hp=>⟨(hP p hp).1,(hP p hp).2.1,(hP p hp).2.2.1⟩) hpass
  · rintro ⟨F,hF,haF,hMF,hsep,hpass⟩
    obtain ⟨_,hstart⟩:=joint_high_mask_start I H F P M a h rfl ha (by omega) rfl hF hsep haF hMF
      (fun p hp=>⟨(hP p hp).1,(hP p hp).2.1,(hP p hp).2.2.1⟩) hpass
    have hpass':∀ p∈P,p^(Nat.log p M-(h p-1))∣∑ n∈I\F,Nat.lcmUpto M/n:=by
      intro p hp
      have he:Nat.log p M-(h p-1)=Nat.log p M-h p+1:=by have hh:=hP p hp;omega
      rw [he]
      exact hstart p hp
    have hs:=joint_sweep_initial P I F h a M (fun p hp=>by have hh:=hP p hp;omega) hsep haF hMF hpass'
    obtain ⟨k,hk,hzero⟩:=maximal_layer_induction P (fun p=>h p-1) (jointSweepState P I F h a M) hs
      (fun k state p hp hkp hmax=>joint_sweep_step P I F h k a M K rfl ha hwide hP hK hMK hF state p hp hkp hmax)
    exact joint_sweep_finish P I F h k a M rfl (by omega) hk hzero
#print axioms joint_fixed_prime_iff
end Erdos287
