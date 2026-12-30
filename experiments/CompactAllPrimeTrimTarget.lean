import CompactTrimFamilyBudget
import CompactFinalMassMargin
open scoped BigOperators
namespace Erdos287.FreeLayerLift
open TrimFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem sum_bounds (a b c d e f g h B:ℕ) (hn:a+b+c+d+e+f+g+h<B):
    b≤B∧c≤B∧a≤B∧d≤B∧e≤B∧f≤B∧g<B∧h≤B := by omega

/-- Full finite prime-target approximation with endpoint selection
by separated multi-digit trims rather than simultaneous phase alignment. -/
theorem all_prime_trim_target (I:Finset ℕ) (H:ℕ) (hH:3≤H)
    (hP:∀ p∈I,p.Prime∧p≤H):
    ∃ C:ℕ,∀ N:ℕ,∀ z:ℚ,49/50≤z∧z≤6/5→
      ∃ B>N, B≤C*2^(2*(∑ p∈I,max 1 (deepBase p).card)*(10000*(N+1))+4)+C*(N+1) ∧
      ∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
        (∀ p∈I,(p:ℤ)^Nat.log p B∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧
        |bandMass S-z|≤1/((N:ℚ)+1) := by
  obtain ⟨R,Bmin,hFam⟩:=trim_family_exists H I hH hP
  let K:=∑ p∈I,max 1 (deepBase p).card
  let Zc:=∑ p∈I,p^R p
  let m:=1+∑ t∈I.product I,2*(t.1^R t.1-1)*(t.2^R t.2-1)
  let G:=2*H
  let L:=40*(∏ p∈I,p)*G^(m*G+I.sup R+3)*G^m
  let C:= L*(Bmin+1000+H+Zc+10000*Zc+10000+10)+100
  refine ⟨C,?_⟩
  intro N z hz
  let Q:=10000*(N+1)
  let J:=2^(2*K*Q+4)
  let n:=Bmin+1000+H+Zc+Zc*Q+Q+N+J
  obtain ⟨B,hBn,h20,hupper,h8,hA8,hend,hsep⟩:=arbitrary_safe_multi_endpoints I R H n (by omega) hP
  have hparts : 1000≤B ∧ H≤B ∧ Bmin≤B ∧ Zc≤B ∧ Zc*Q≤B ∧ Q≤B ∧ N<B ∧ J≤B:=by
    exact sum_bounds Bmin 1000 H Zc (Zc*Q) Q N J B hBn
  obtain ⟨hB,hHB,hBm,hZcB,hZQB,hQB,hNB,hJB⟩:=hparts
  have h5:5∣B:=dvd_trans (by decide:5∣20) h20
  have hq:∀ p∈I,p.Prime∧p≤B∧R p≤Nat.log p B:=by
    intro p hp
    have hpow:p^R p≤Zc:=Finset.single_le_sum (f:=fun p=>p^R p) (fun _ _=>Nat.zero_le _) hp
    have hpB:p≤B:=(hP p hp).2.trans hHB
    exact ⟨(hP p hp).1,hpB,Nat.le_log_of_pow_le (hP p hp).1.one_lt (hpow.trans hZcB)⟩
  obtain ⟨F⟩:=hFam B hBm h5
  let A:= (B+4)/5
  let O:=I.biUnion F.row
  let Z:=I.biUnion (fun p=>multiTopTrim A B p (R p))
  have hO:O.card≤K*Nat.log 2 B:=F.pool_card (fun p hp=>(hP p hp).1)
  have hZ:Z.card≤Zc:=trim_union_card A B I R (by dsimp [A];omega) (fun p hp=>⟨(hq p hp).1,(hq p hp).2.2⟩)
  have hQ:10000≤Q:=by dsimp [Q];omega
  have hOQ:O.card*Q≤B:=by
    have hb:2^(2*(K*Q)+4)≤B:=by rw [←Nat.mul_assoc];exact hJB
    obtain ⟨_,_⟩:=eventual_log_budget K Q
    have hj:2*K*Q+4≤Nat.log 2 B:=Nat.le_log_of_pow_le (by decide:1<2) (by simpa [Nat.mul_assoc] using hb)
    have hpow:2^(Nat.log 2 B)≤B:=Nat.pow_log_le_self _ (by omega)
    -- The explicit threshold in eventual_log_budget suffices; replay its elementary estimate.
    have hs:∀ e:ℕ,4≤e→e*e≤2^e:=by
      intro e he
      induction e with
      | zero=>omega
      | succ e ih=>
        by_cases h:4≤e
        · have hh:=ih h
          rw [pow_succ]
          nlinarith only [hh,show 4≤e from h,show 0≤(e-1)*(e-1) by omega]
        · have he:e=3:=by omega
          subst e;decide
    have hmul:K*Q≤Nat.log 2 B:=by rw [Nat.mul_assoc] at hj;omega
    calc
      O.card*Q≤K*Nat.log 2 B*Q:=Nat.mul_le_mul_right Q hO
      _=K*Q*Nat.log 2 B:=by ring
      _≤Nat.log 2 B*Nat.log 2 B:=Nat.mul_le_mul_right _ hmul
      _≤2^(Nat.log 2 B):=hs _ (by omega)
      _≤B:=hpow
  have hZQ:Z.card*Q≤B:=(Nat.mul_le_mul_right Q hZ).trans hZQB
  have hVQ:((O∪Z).card)*Q≤3*B:=by
    have hh:=Nat.mul_le_mul_right Q (Finset.card_union_le O Z)
    rw [Nat.add_mul] at hh
    omega
  have hZI:∀ d∈Z,A<d∧d<B:=by
    intro d hd
    obtain ⟨p,hp,hd⟩:=Finset.mem_biUnion.mp hd
    obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1
    refine ⟨lt_of_le_of_ne hl ?_,lt_of_le_of_ne hu ?_⟩
    · intro h
      apply (hend p hp).1
      change A∈multiTopTrim A B p (R p)
      exact h.symm ▸ hd
    · intro h
      apply (hend p hp).2
      exact (fun hd'=>hd') (show B∈multiTopTrim A B p (R p) from Eq.mp (congrArg (fun x=>x∈multiTopTrim A B p (R p)) h) hd)
  have hsepZ:∀ d∈Z,d+1∉Z:=by
    have hsub:Z⊆I.biUnion (fun p=>multiTopTrim 1 B p (R p)):=by
      intro d hd
      obtain ⟨p,hp,hd⟩:=Finset.mem_biUnion.mp hd
      obtain ⟨hI,hdiv⟩:=Finset.mem_filter.mp hd
      obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp hI
      exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [A] at hl;omega,hu⟩,hdiv⟩⟩
    intro d hd hn
    exact hsep d (hsub hd) (hsub hn)
  have hVF:O∪Z⊆Finset.Icc A B:=by
    intro d hd
    rcases Finset.mem_union.mp hd with hd|hd
    · obtain ⟨p,hp,hd⟩:=Finset.mem_biUnion.mp hd
      have hh:=F.row_geometry p hp d hd (fun q hq=>(hP q hq).1)
      exact Finset.mem_Icc.mpr ⟨hh.1.le,hh.2.1.le⟩
    · exact (Finset.mem_Icc.mpr ⟨(hZI d hd).1.le,(hZI d hd).2.le⟩)
  obtain ⟨hm,hf⟩:=final_target_margins B Q (O∪Z) z hz hB h20 hQ hVQ hVF
  obtain ⟨S,hS,hg,hmod,herr⟩:=F.joint_target z hB hq hZI hsepZ hm hf
  refine ⟨B,hNB,?_,S,hS,hg,hmod,herr.trans ?_⟩
  · have hu:B≤L*(n+1)+20:=by
      change B≤40*(∏ p∈I,p)*G^(m*G+I.sup R+3)*(n+1)*G^m+20 at hupper
      convert hupper using 1 <;> dsimp [L] <;> ring
    have he: n+1 ≤ (Bmin+1000+H+Zc+10000*Zc+10000+10)*(N+1)+J:=by
      dsimp [n,Q];nlinarith
    have hh:=Nat.mul_le_mul_left L he
    change B≤C*J+C*(N+1)
    have hL:L≤C:=by dsimp [C];have hh:=Nat.mul_le_mul_left L (show 1≤Bmin+1000+H+Zc+10000*Zc+10000+10 by omega);omega
    have h1:L*J≤C*J:=Nat.mul_le_mul_right _ hL
    let U:=Bmin+1000+H+Zc+10000*Zc+10000+10
    have h2:L*U+100=C:=rfl
    have h3:L*U*(N+1)+20≤C*(N+1):=by
      rw [←h2,Nat.add_mul]
      omega
    change L*(n+1)≤L*(U*(N+1)+J) at hh
    rw [Nat.mul_add L (U*(N+1)) J,←Nat.mul_assoc] at hh
    omega
  · have hh:=final_error_bound B N O.card 0 0 hB h20 hOQ (by simp) hQB
    simpa using hh
#print axioms all_prime_trim_target
end Erdos287.FreeLayerLift
