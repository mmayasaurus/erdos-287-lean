import ProtectedBudgetFromCutoff
import JointSievedCutoff
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1500000

/-- A passing high-row mask can be completed near any target
strictly between the full and alternating mass, with explicit
uniform error and no separate digit-pool assumption. -/
theorem protected_mass_from_high (P:Finset ℕ) (h:ℕ→ℕ) (a M K A B:ℕ) (z:ℚ)
    (ha:0<a) (hwide:2*a<M) (hA:0<A)
    (hp:∀ p∈P,p.Prime ∧ 1≤h p ∧ h p≤Nat.log p M ∧ M≤K*p^h p ∧
      ∀ j<h p,K*p^j<M)
    (hB:∀ p∈P,p≤B)
    (hC:∀ p∈P,4*p*P.card≤A)
    (hK:(64*A*P.card)^2≤K) (hKexp:16*A*2^P.card≤K)
    (hMK:16*P.card*K*A≤M)
    (hJ:32*A*(2*P.card+2*(P.card*Nat.log 2 M)+1)≤K)
    (F:Finset ℕ)
    (hF:F⊆highCarrierSupport (Finset.Icc a M) P (fun p=>p^h p))
    (hsep:separatedHoles F) (haF:a∉F) (hMF:M∉F)
    (hpass:∀ p∈P,p^(Nat.log p M-h p+1)∣
      ∑ n∈highCarrierSupport (Finset.Icc a M) P (fun q=>q^h q)\F,Nat.lcmUpto M/n)
    (hhi:z+((P.card*K+P.card*Nat.log 2 M:ℕ):ℚ)/a≤∑ d∈Finset.Icc a M,(1:ℚ)/d)
    (hlo:(∑ d∈(Finset.Icc a M)\((Finset.Icc a M).filter (fun n=>n%2=0 ∧ a<n ∧ n<M)),(1:ℚ)/d)
      + ((3*(P.card*K+
        (2*(P.card*Nat.log 2 M)+1)*B*(P.card*Nat.log 2 M)) :ℕ):ℚ)/a≤z) :
    ∃ S⊆Finset.Icc a M,gapSafe S a M ∧
      (∀ p∈P,p^Nat.log p M∣∑ n∈S,Nat.lcmUpto M/n) ∧
      |(∑ d∈S,(1:ℚ)/d)-z|≤((P.card*Nat.log 2 M+1:ℕ):ℚ)/a := by
  classical
  let I:=Finset.Icc a M
  let H:=highCarrierSupport I P (fun p=>p^h p)
  let J:=∑ p∈P,(h p-1)
  let L:=P.card*Nat.log 2 M
  have hj:J≤L:=protected_digit_count_le P h M (fun p hpP=>⟨(hp p hpP).1,(hp p hpP).2.2.1⟩)
  have hc:H.card≤P.card*K:=joint_cutoff_card P a M K h ha (fun p hpP=>⟨(hp p hpP).1,(hp p hpP).2.2.2.1⟩)
  have hFI:F⊆I:=by
    intro n hn
    obtain ⟨q,hq,hnq⟩:=Finset.mem_biUnion.mp (hF hn)
    exact (Finset.mem_filter.mp hnq).1
  obtain ⟨_,hstart⟩:=joint_high_mask_start I H F P M a h rfl ha (by omega) rfl hF hsep haF hMF
    (fun p hpP=>⟨(hp p hpP).1,(hp p hpP).2.1,(hp p hpP).2.2.1⟩) hpass
  have hdiff:I\(I\F)=F:=by
    ext n
    simp only [Finset.mem_sdiff]
    constructor
    · tauto
    · intro hn;exact ⟨hFI hn,fun hh=>hh.2 hn⟩
  have hmass:=sparse_mask_mass_loss I (I\F) a (P.card*K) ha
    (fun n hn=>(Finset.mem_Icc.mp hn).1) Finset.sdiff_subset (by rw [hdiff];exact (Finset.card_le_card hF).trans hc)
  have hhi':z+(J:ℚ)/a≤∑ d∈I\F,(1:ℚ)/d:=by
    have hh:((J:ℕ):ℚ)/a≤(L:ℚ)/a:=div_le_div_of_nonneg_right (by exact_mod_cast hj) (by positivity)
    push_cast at hhi
    dsimp [I,L] at *
    have he:((P.card:ℚ)*K+(P.card:ℚ)*Nat.log 2 M)/a=(P.card:ℚ)*K/a+(P.card:ℚ)*Nat.log 2 M/a:=by ring
    push_cast at hmass hh
    rw [he] at hhi
    linarith [hmass.2]
  have hpool:3*(H.card+(2*J+1)*B*J)≤3*(P.card*K+(2*L+1)*B*L):=by gcongr
  have hlo':(∑ d∈I\(I.filter (fun n=>n%2=0 ∧ a<n ∧ n<M)),(1:ℚ)/d)
      + ((3*(H.card+(2*J+1)*B*J):ℕ):ℚ)/a≤z:=by
    have hle:((3*(H.card+(2*J+1)*B*J):ℕ):ℚ)/a≤((3*(P.card*K+(2*L+1)*B*L):ℕ):ℚ)/a:=
      div_le_div_of_nonneg_right (by exact_mod_cast hpool) (by positivity)
    exact (add_le_add_right hle _).trans hlo
  obtain ⟨S,hS,hgap,hpS,herr⟩:=sieved_mass_target P I F h a M B z rfl ha hwide
    (fun p hpP=>⟨(hp p hpP).1,(hp p hpP).2.1,(hp p hpP).2.2.1,hB p hpP⟩)
    hF hsep haF hMF (fun p hpP=>by
      rw [show Nat.log p M-(h p-1)=Nat.log p M-h p+1 by have hh:1≤h p:=(hp p hpP).2.1;have hh2:h p≤Nat.log p M:=(hp p hpP).2.2.1;omega]
      exact hstart p hpP) (protected_budget_from_cutoff P h a M K A hwide hA hp hC hK hKexp hMK hJ) hhi' hlo'
  exact ⟨S,hS,hgap,hpS,herr.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hj 1) (by positivity))⟩
#print axioms protected_mass_from_high
end Erdos287
