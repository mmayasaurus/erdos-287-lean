import JointSievedExplicitRate
open scoped BigOperators
namespace Erdos287

/-- If the high carriers are separated and miss the endpoints,
the entire high mask can be removed. This supplies a genuine
passing high test, rather than assuming one passes. -/
theorem joint_sieved_separated_high (P:Finset ℕ) (h:ℕ→ℕ) (a M K A:ℕ)
    (ha:0<a) (hwide:2*a<M)
    (hP:∀ p∈P,p.Prime ∧ 1≤h p ∧ h p≤Nat.log p M ∧ M≤K*p^h p ∧
      ∀ j<h p,K*p^j<M)
    (hA:∀ p∈P,4*p*P.card≤A)
    (hK:(64*A*P.card)^2≤K) (hKexp:16*A*2^P.card≤K)
    (hMK:16*P.card*K*A≤M) :
    let I:=Finset.Icc a M
    let H:=highCarrierSupport I P (fun p=>p^h p)
    a∉H → M∉H → separatedHoles H →
      ∃ S⊆I,gapSafe S a M ∧
      (∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n) ∧
      (I\S).card≤P.card*K+∑ p∈P,(h p-1) := by
  classical
  dsimp only
  intro haH hMH hsep
  apply (joint_sieved_sparse_feasibility P h a M K A ha hwide hP hA hK hKexp hMK).mpr
  exact ⟨_,Finset.Subset.refl _,haH,hMH,hsep,by simp⟩

/-- Restricting the set to a smaller interval preserves separation.
Only a bounded number of lower endpoints can lie in the high set. -/
theorem high_endpoint_exceptions (P:Finset ℕ) (h:ℕ→ℕ) (M K:ℕ)
    (hP:∀ p∈P,p.Prime ∧ M≤K*p^h p) :
    let H:=highCarrierSupport (Finset.Icc 1 M) P (fun p=>p^h p)
    ((Finset.Icc 1 (M/2)).filter (fun a=>a∈H)).card≤P.card*K := by
  classical
  dsimp only
  exact (Finset.card_le_card (fun a ha=>(Finset.mem_filter.mp ha).2)).trans
    (joint_cutoff_card P 1 M K h (by decide) hP)
#print axioms joint_sieved_separated_high
#print axioms high_endpoint_exceptions
end Erdos287
