import ProtectedMassCutoff
import FullPrecisionOutsideExceptions
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

/-- Outside the stated top-power exceptions and with explicit mass
brackets, the protected interpolation achieves the target up to
O(r log M / a) while all watched primes pass at full precision. -/
theorem protected_mass_outside_exceptions (P:Finset ℕ) (a M K A B C L:ℕ) (z:ℚ)
    (ha:0<a) (hwide:2*a<M) (hA0:0<A)
    (hP:∀ p∈P,p.Prime) (hPne:P.Nonempty)
    (hA:∀ p∈P,4*p*P.card≤A)
    (hK:(64*A*P.card)^2≤K) (hKexp:16*A*2^P.card≤K)
    (hMK:16*P.card*K*A≤M) (hM:K*K<M)
    (hJ:32*A*(2*P.card+2*(P.card*Nat.log 2 M)+1)≤K)
    (hB:∀ p∈P,4*(p+2*P.card+1)≤B) (hC:∀ p∈P,p≤C)
    (hL:∀ p∈P,Nat.log p M+1≤L)
    (haE:a∉highPowerProductPool P B L) (hME:M∉highPowerProductPool P B L)
    (hgap:∀ p∈P,∀ q∈P,p≠q → ∀ (i j u v:ℕ),
      (1 ≤ i) → (i ≤ L) → (1 ≤ j) → (j ≤ L) → (0 < u) → (u ≤ B) → (0 < v) → (v ≤ B) →
      (M ≤ B*p^i) → (M ≤ B*q^j) → (u*p^i+1 ≠ v*q^j))
    (hhi:z+((P.card*K+P.card*Nat.log 2 M:ℕ):ℚ)/a≤∑ d∈Finset.Icc a M,(1:ℚ)/d)
    (hlo:(∑ d∈(Finset.Icc a M)\((Finset.Icc a M).filter (fun n=>n%2=0 ∧ a<n ∧ n<M)),(1:ℚ)/d)
      + ((3*(P.card*K+
        (2*(P.card*Nat.log 2 M)+1)*C*(P.card*Nat.log 2 M)) :ℕ):ℚ)/a≤z) :
    ∃ S⊆Finset.Icc a M,gapSafe S a M ∧
      (∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n) ∧
      |(∑ d∈S,(1:ℚ)/d)-z|≤((P.card*Nat.log 2 M+1:ℕ):ℚ)/a := by
  classical
  obtain ⟨h,hh⟩:=joint_sieved_cutoff_exists P M K A hP hPne hA hK hMK
  obtain ⟨t,ht,hfinish⟩:=top_separation_high_feasible P h a M K ha hwide hM
    (fun p hp=>⟨(hh p hp).1,(hh p hp).2.1,(hh p hp).2.2.1,(hh p hp).2.2.2.1⟩)
  let I:=Finset.Icc a M
  let H:=highCarrierSupport I P (fun p=>p^h p)
  let T:=highCarrierSupport I P (fun p=>p^t p)
  have htB:∀ p∈P,p.Prime ∧ 1≤t p ∧ t p≤L ∧ M≤B*p^t p:=by
    intro p hp
    obtain ⟨h1,h2,h3⟩:=ht p hp
    exact ⟨hP p hp,(hh p hp).2.1.trans h1,h2.trans (hL p hp),h3.trans (Nat.mul_le_mul_right _ (hB p hp))⟩
  have hsub:T⊆highCarrierSupport (Finset.Icc 1 M) P (fun p=>p^t p):=by
    intro n hn
    obtain ⟨p,hp,hnp⟩:=Finset.mem_biUnion.mp hn
    obtain ⟨hnI,hnd⟩:=Finset.mem_filter.mp hnp
    obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp hnI
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hu⟩,hnd⟩⟩
  have haT:a∉T:=fun hn=>haE (high_top_endpoint_in_pool P t a M B L ⟨ha,by omega⟩ htB (hsub hn))
  have hMT:M∉T:=fun hn=>hME (high_top_endpoint_in_pool P t M M B L ⟨by omega,le_rfl⟩ htB (hsub hn))
  have hsep:=separated_top_from_power_gap P t M a B L ha htB hgap
  obtain ⟨S,hS,haS,hMS,hsepS,hpS⟩:=hfinish haT hMT hsep
  have he:H\(H\S)=S:=by
    ext n
    simp only [Finset.mem_sdiff]
    constructor
    · tauto
    · intro hn;exact ⟨hS hn,fun h=>h.2 hn⟩
  apply protected_mass_from_high P h a M K A C z ha hwide hA0 hh hC hA hK hKexp hMK hJ
    (H\S) Finset.sdiff_subset hsepS haS hMS _ hhi hlo
  intro p hp
  rw [he,show Nat.log p M-h p+1=Nat.log p M+1-h p by have hh':h p≤Nat.log p M:=(hh p hp).2.2.1;omega]
  exact hpS p hp
#print axioms protected_mass_outside_exceptions
end Erdos287
