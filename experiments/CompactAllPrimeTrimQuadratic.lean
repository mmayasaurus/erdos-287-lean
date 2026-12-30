import CompactTrimFamilyBudget
import CompactFinalMassMargin
import CompactAdaptedBudget
open scoped BigOperators
namespace Erdos287.FreeLayerLift
open TrimFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem sum_bounds (a b c d e f g h B:ℕ) (hn:a+b+c+d+e+f+g+h<B):
    b≤B∧c≤B∧a≤B∧d≤B∧e≤B∧f≤B∧g<B∧h≤B := by omega

/-- Full finite prime-target approximation with endpoint selection
by separated multi-digit trims rather than simultaneous phase alignment. -/
theorem all_prime_trim_quadratic (I:Finset ℕ) (H:ℕ) (hH:3≤H)
    (hP:∀ p∈I,p.Prime∧p≤H):
    ∃ C:ℕ,∀ N:ℕ,∀ z:ℚ,49/50≤z∧z≤6/5→
      ∃ B>N, B≤C*(N+1)^2 ∧
      ∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
        (∀ p∈I,(p:ℤ)^Nat.log p B∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧
        |bandMass S-z|≤1/((N:ℚ)+1) := by
  obtain ⟨R,Bmin,hFam⟩:=trim_family_exists H I hH hP
  let K:=∑ p∈I,max 1 (deepBase p).card
  let Zc:=∑ p∈I,p^R p
  let m:=1+∑ t∈I.product I,2*(t.1^R t.1-1)*(t.2^R t.2-1)
  let G:=2*H
  let L:=40*(∏ p∈I,p)*G^(m*G+I.sup R+3)*G^m
  let U:=Bmin+1000+H+Zc+10000*Zc+10000+10
  let T:=(K*10000+4)^2
  let C:=L*(U+T)+100
  refine ⟨C,?_⟩
  intro N z hz
  let Q:=10000*(N+1)
  let J:=(K*Q+4)^2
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
    have hpow:2^(Nat.log 2 B)≤B:=Nat.pow_log_le_self _ (by omega)
    have hj:4≤Nat.log 2 B:=Nat.le_log_of_pow_le (by decide:1<2) (by omega)
    have hKQ:(K*Q)^2≤B:=by
      dsimp [J] at hJB
      nlinarith only [hJB,show 0≤K*Q by positivity]
    have hb:=AdaptedMenuFamily.dyadic_budget (Nat.log 2 B) B (K*Q) hj hpow hKQ
    calc
      O.card*Q≤K*Nat.log 2 B*Q:=Nat.mul_le_mul_right Q hO
      _=Nat.log 2 B*(K*Q):=by ring
      _≤B:=hb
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
    have he:n+1≤U*(N+1)+J:=by
      dsimp [n,Q,U];nlinarith
    have hJ:J≤T*(N+1)^2:=by
      have hh:K*Q+4≤(K*10000+4)*(N+1):=by
        dsimp [Q];nlinarith
      dsimp [J,T]
      calc
        (K*Q+4)^2≤((K*10000+4)*(N+1))^2:=Nat.pow_le_pow_left hh _
        _=(K*10000+4)^2*(N+1)^2:=by ring
    have hN:(N+1)≤(N+1)^2:=by nlinarith
    have hU:=Nat.mul_le_mul_left U hN
    have hn:n+1≤(U+T)*(N+1)^2:=by rw [Nat.add_mul];omega
    have hL:=Nat.mul_le_mul_left L hn
    change B≤C*(N+1)^2
    dsimp [C]
    rw [Nat.add_mul]
    have h100:20≤100*(N+1)^2:=by nlinarith
    rw [←Nat.mul_assoc] at hL
    omega
  · have hh:=final_error_bound B N O.card 0 0 hB h20 hOQ (by simp) hQB
    simpa using hh
#print axioms all_prime_trim_quadratic
end Erdos287.FreeLayerLift
