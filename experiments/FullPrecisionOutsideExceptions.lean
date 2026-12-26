import TopSeparationArithmeticBridge
open scoped BigOperators
namespace Erdos287

/-- Conditional density-type bridge: given a uniform arithmetic
gap bound for sufficiently high powers and a scale X, every
endpoint outside a single small product pool admits full
simultaneous integrality. This is not exact reciprocal sum one. -/
theorem full_precision_outside_exceptions (P:Finset ℕ) (a M K A B L:ℕ)
    (ha:0<a) (hwide:2*a<M) (hP:∀ p∈P,p.Prime) (hPne:P.Nonempty)
    (hA:∀ p∈P,4*p*P.card≤A)
    (hK:(64*A*P.card)^2≤K) (hKexp:16*A*2^P.card≤K)
    (hMK:16*P.card*K*A≤M) (hM:K*K<M)
    (hB:∀ p∈P,4*(p+2*P.card+1)≤B)
    (hL:∀ p∈P,Nat.log p M+1≤L)
    (haE:a∉highPowerProductPool P B L) (hME:M∉highPowerProductPool P B L)
    (hgap:∀ p∈P,∀ q∈P,p≠q → ∀ (i j u v:ℕ),
      (1 ≤ i) → (i ≤ L) → (1 ≤ j) → (j ≤ L) → (0 < u) → (u ≤ B) → (0 < v) → (v ≤ B) →
      (M ≤ B*p^i) → (M ≤ B*q^j) → (u*p^i+1 ≠ v*q^j)) :
    ∃ S⊆Finset.Icc a M,gapSafe S a M ∧ ∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n := by
  classical
  obtain ⟨h,t,ht,_,hfinish⟩:=full_precision_separated_top P a M K A ha hwide hP hPne hA hK hKexp hMK hM
  let T:=highCarrierSupport (Finset.Icc a M) P (fun p=>p^t p)
  have htB:∀ p∈P,p.Prime ∧ 1≤t p ∧ t p≤L ∧ M≤B*p^t p:=by
    intro p hp
    obtain ⟨_,h1,h2,h3⟩:=ht p hp
    exact ⟨hP p hp,h3,h1.trans (hL p hp),h2.trans (Nat.mul_le_mul_right _ (hB p hp))⟩
  have hsub:T⊆highCarrierSupport (Finset.Icc 1 M) P (fun p=>p^t p):=by
    intro n hn
    obtain ⟨p,hp,hnp⟩:=Finset.mem_biUnion.mp hn
    obtain ⟨hnI,hnd⟩:=Finset.mem_filter.mp hnp
    obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp hnI
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hu⟩,hnd⟩⟩
  have haT:a∉T:=fun hn=>haE (high_top_endpoint_in_pool P t a M B L ⟨ha,by omega⟩ htB (hsub hn))
  have hMT:M∉T:=fun hn=>hME (high_top_endpoint_in_pool P t M M B L ⟨by omega,le_rfl⟩ htB (hsub hn))
  have hsep:=separated_top_from_power_gap P t M a B L ha htB hgap
  obtain ⟨S,hS,hgapS,hpass,_⟩:=hfinish haT hMT hsep
  exact ⟨S,hS,hgapS,hpass⟩
#print axioms full_precision_outside_exceptions
end Erdos287
