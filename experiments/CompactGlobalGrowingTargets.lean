import CompactGlobalEndpointBridge
import CompactFinalMassMargin
import CompactTrimFamilyBudget
import CompactLogLinearBudget
open scoped BigOperators
namespace Erdos287.FreeLayerLift
open TrimFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- An absolute supply bound and an explicit endpoint separation upper
bound, uniformly in the cutoff H. -/
theorem uniform_growing_prime_targets_global (U:ℕ)
    (global:∀ p q:ℕ,p.Prime→q.Prime→p≠q→∀ k l:ℕ,0<k→0<l→∀ c:ℤ,c=1∨c= -1→
      ∀ V:Finset (ℕ×ℕ),(∀ t∈V,(k:ℤ)*p^t.1-(l:ℤ)*q^t.2=c)→V.card≤U) :
    ∃ A F:ℕ,∀ H:ℕ,∀ I:Finset ℕ,3≤H→(∀ p∈I,p.Prime∧p≤H)→
    ∀ N:ℕ,∀ z:ℚ,49/50≤z∧z≤6/5→
      let K:=∑ p∈I,max 1 (deepBase p).card
      let Q:=10000*(N+1)
      let m:=(2*A^2+1)*(H+1)^10*(U+1)
      let G:=2*H
      let X:=1000+H+F*(H+1)^15+A*(H+1)^5*Q+Q+N+
        16*(K*Q+1)*(Nat.log 2 (K*Q+1)+1)
      ∃ B>N,B≤40*H^(H+1)*G^(Nat.log 2 (A*(H+1)^4)+3)*(X+1)*G^m+20 ∧
      ∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
        (∀ p∈I,(p:ℤ)^Nat.log p B∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧ |bandMass S-z|≤1/((N:ℚ)+1) := by
  obtain ⟨F,A,hF⟩:=uniform_polynomial_trim_family
  refine ⟨A,F,?_⟩
  intro H I hH hI N z hz K Q m G X
  obtain ⟨R,hR,hfam⟩:=hF H I hH hI
  obtain ⟨B,hBX,h20,hup,h8,hA8,hend,hsep⟩:=bounded_trim_endpoint_global I R H A X U (by omega) hI hR (fun p hp q hq hn=>global p q (hI p hp).1 (hI q hq).1 hn)
  have hB:1000≤B:=by dsimp [X] at hBX;omega
  have hHB:H≤B:=by dsimp [X] at hBX;omega
  have hFB:F*(H+1)^15≤B:=by dsimp [X] at hBX;omega
  have hBQ:Q≤B:=by dsimp [X] at hBX;omega
  have hNB:N<B:=by dsimp [X] at hBX;omega
  have hZQB:A*(H+1)^5*Q≤B:=by dsimp [X] at hBX;omega
  have hJ:16*(K*Q+1)*(Nat.log 2 (K*Q+1)+1)≤B:=by dsimp [X] at hBX;omega
  have h5:5∣B:=dvd_trans (by decide:5∣20) h20
  have hcard:I.card≤H+1:=by
    have hs:I⊆Finset.range (H+1):=fun p hp=>Finset.mem_range.mpr (by have :=(hI p hp).2;omega)
    simpa using Finset.card_le_card hs
  have hZc:(∑ p∈I,p^R p)≤A*(H+1)^5:=by
    calc
      _≤∑ p∈I,A*(H+1)^4:=Finset.sum_le_sum hR
      _=I.card*(A*(H+1)^4):=by simp
      _≤(H+1)*(A*(H+1)^4):=Nat.mul_le_mul_right _ hcard
      _=A*(H+1)^5:=by ring
  have hZB:(∑ p∈I,p^R p)≤B:=by
    have hQ:1≤Q:=by dsimp [Q];omega
    exact hZc.trans ((by simpa using Nat.mul_le_mul_left (A*(H+1)^5) hQ : A*(H+1)^5≤A*(H+1)^5*Q).trans hZQB)
  have hq:∀ p∈I,p.Prime∧p≤B∧R p≤Nat.log p B:=by
    intro p hp
    have hpow:p^R p≤∑ q∈I,q^R q:=Finset.single_le_sum (f:=fun p=>p^R p) (fun _ _=>Nat.zero_le _) hp
    exact ⟨(hI p hp).1,(hI p hp).2.trans hHB,Nat.le_log_of_pow_le (hI p hp).1.one_lt (hpow.trans hZB)⟩
  obtain ⟨F'⟩:=hfam B hFB h5
  let a:=(B+4)/5
  let O:=I.biUnion F'.row
  let Z:=I.biUnion (fun p=>multiTopTrim a B p (R p))
  have hO:O.card≤K*Nat.log 2 B:=F'.pool_card (fun p hp=>(hI p hp).1)
  have hZ:Z.card≤∑ q∈I,q^R q:=trim_union_card a B I R (by dsimp [a];omega) (fun p hp=>⟨(hq p hp).1,(hq p hp).2.2⟩)
  have hQ:10000≤Q:=by dsimp [Q];omega
  have hOQ:O.card*Q≤B:=by
    calc
      _≤K*Nat.log 2 B*Q:=Nat.mul_le_mul_right Q hO
      _=K*Q*Nat.log 2 B:=by ring
      _≤B:=log_linear_budget (K*Q) B hJ
  have hZQ:Z.card*Q≤B:=(Nat.mul_le_mul_right Q (hZ.trans hZc)).trans hZQB
  have hVQ:((O∪Z).card)*Q≤3*B:=by
    have hh:=Nat.mul_le_mul_right Q (Finset.card_union_le O Z)
    rw [Nat.add_mul] at hh
    omega
  have hZI:∀ d∈Z,a<d∧d<B:=by
    intro d hd
    obtain ⟨p,hp,hd⟩:=Finset.mem_biUnion.mp hd
    obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    refine ⟨lt_of_le_of_ne hl ?_,lt_of_le_of_ne hu ?_⟩
    · intro h
      apply (hend p hp).1
      change a∈multiTopTrim a B p (R p)
      exact h.symm ▸ hd
    · intro h
      apply (hend p hp).2
      exact (fun hd'=>hd') (show B∈multiTopTrim a B p (R p) from Eq.mp (congrArg (fun x=>x∈multiTopTrim a B p (R p)) h) hd)
  have hsepZ:∀ d∈Z,d+1∉Z:=by
    have hsub:Z⊆I.biUnion (fun p=>multiTopTrim 1 B p (R p)):=by
      intro d hd
      obtain ⟨p,hp,hd⟩:=Finset.mem_biUnion.mp hd
      obtain ⟨hI,hdiv⟩:=Finset.mem_filter.mp hd
      obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp hI
      exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [a] at hl;omega,hu⟩,hdiv⟩⟩
    intro d hd hn
    exact hsep d (hsub hd) (hsub hn)
  have hVF:O∪Z⊆Finset.Icc a B:=by
    intro d hd
    rcases Finset.mem_union.mp hd with hd|hd
    · obtain ⟨p,hp,hd⟩:=Finset.mem_biUnion.mp hd
      have hh:=F'.row_geometry p hp d hd (fun q hq=>(hI q hq).1)
      exact Finset.mem_Icc.mpr ⟨hh.1.le,hh.2.1.le⟩
    · exact (Finset.mem_Icc.mpr ⟨(hZI d hd).1.le,(hZI d hd).2.le⟩)
  obtain ⟨hm,hf⟩:=final_target_margins B Q (O∪Z) z hz hB h20 hQ hVQ hVF
  obtain ⟨S,hS,hg,hmod,herr⟩:=F'.joint_target z hB hq hZI hsepZ hm hf
  refine ⟨B,hNB,hup,S,hS,hg,hmod,herr.trans ?_⟩
  have hh:=final_error_bound B N O.card 0 0 hB h20 hOQ (by simp) hBQ
  simpa using hh
#print axioms uniform_growing_prime_targets_global
end Erdos287.FreeLayerLift
