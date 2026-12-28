import CubicWeightCapacity
import SmallPairFraction
import SparseHighReserveExplicit
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1800000
/-- At sufficiently large scales a high-compatible mask has an
entire fixed-width mass interval with quadratic rather than
linear resolution. The common deletion mass of the fine pairs
is deducted before the coarse stage. -/
theorem eventual_sparse_high_cubic_interval (C F L:ℕ) (hC:0<C) (hF:16*(4000000000*C)≤F):
    ∃ D K:ℕ,D=4000000000*C∧0<D∧0<K∧∀ᶠ n:ℕ in atTop,∀ M B a:ℕ,
      0<M→0<a→a≤M→M≤C*(M-a)→M≤C*a→B≤M→M≤B*B→2^(n/2)≤B→n=Nat.log 2 M→M^11<B^20→
      (∃ A⊆Finset.Icc a M,compactGapSafe A a M∧
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d))→
      ∃ A⊆Finset.Icc a M,compactGapSafe A a M∧
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)∧
        L*(Finset.Icc a M\A).card≤M∧
        ∃ m:ℚ,(∑ d∈A,(1:ℚ)/d)-(3*(C:ℚ))/F≤m∧m≤∑ d∈A,(1:ℚ)/d∧
        ∀ z:ℚ,m-1/(8*D)≤z→z≤m→
          ∃ S⊆A,compactGapSafe S a M∧
            (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)∧
            0≤(∑ d∈S,(1:ℚ)/d)-z∧(∑ d∈S,(1:ℚ)/d)-z≤(K:ℚ)/(a:ℚ)^3 := by
  let D:=4000000000*C
  let r:=2*F*C
  let K:=16*(2*D)*r
  let H:=16*D
  let D2:=H*(16*D)
  let F3:=max F (8*D2)
  let R:=2*F3*C^4*K
  let J:=16*D2*R
  let K3:=2*H*J*C
  have hD:0<D:=by dsimp [D];positivity
  have hF0:0<F:=(show 0<16*D by positivity).trans_le hF
  have hr:0<r:=by dsimp [r];positivity
  have hK:0<K:=by dsimp [K];positivity
  have hH:0<H:=by dsimp [H];positivity
  have hD2:0<D2:=by dsimp [D2];positivity
  have hF3:0<F3:=hF0.trans_le (le_max_left _ _)
  have hR:0<R:=by dsimp [R];positivity
  have hJ:0<J:=by dsimp [J];positivity
  have hK3:0<K3:=by dsimp [K3];positivity
  refine ⟨D,K3,rfl,hD,hK3,?_⟩
  have hF0:0<F:=(show 0<16*D by positivity).trans_le hF
  filter_upwards [eventual_sparse_high_smooth_reserve_explicit C L hC,eventually_ge_atTop (max K (max J (max (32*D) (2*F3))))] with n hn hlarge
  intro M B a hM ha haM hwidth hratio hB hBsq hBlo hlog hsep hex
  obtain ⟨A,P,hA,hg,hpass,hP,hprops,hbudget,hholes⟩:=hn M B a hM ha haM hwidth hB hBsq hBlo hlog hsep hex
  let V:=safeEvenReserve P A a M
  have hcnt:=sparse_safe_reserve_count P A a M ha hP hA hg
  have hcQ:(P.card:ℚ)≤(V.card:ℚ)+3*((Finset.Icc a M\A).card:ℚ)+2:=by exact_mod_cast hcnt
  have hDQ:0<(D:ℚ):=by exact_mod_cast hD
  have hden:(M:ℚ)/(D:ℚ)≤V.card:=by
    have hDQ':(D:ℚ)=4000000000*(C:ℚ):=by dsimp [D];push_cast;rfl
    rw [←hDQ'] at hbudget
    rw [one_div_mul_eq_div] at hbudget
    linarith
  have hdense:D*V.card≥M:=by exact_mod_cast (show (M:ℚ)≤(D:ℚ)*V.card by have :=(div_le_iff₀ hDQ).mp hden;nlinarith)
  have hMlarge:K≤M:=by
    have hkn:K≤n:=(le_max_left _ _).trans hlarge
    exact hkn.trans (by rw [hlog];exact Nat.log_le_self _ _)
  have hbig: max K (max J (max (32*D) (2*F3)))≤M:=hlarge.trans (by rw [hlog];exact Nat.log_le_self _ _)
  have h32:32*D≤M:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hbig))
  have h2F3:2*F3≤M:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hbig))
  have h2F:2*F≤M:=(Nat.mul_le_mul_left 2 (le_max_left _ _)).trans h2F3
  have hJm:J≤M:=(le_max_left _ _).trans ((le_max_right _ _).trans hbig)
  obtain ⟨d,hd,hdH,G,hG,hneq,hGdis,hGc,hremain⟩:=small_second_order_fraction V M D 1 R F3 hD (by decide) hR
    (by dsimp [H] at hH; simpa [H] using (show 16*D≤M by omega))
    (by simpa [J,D2,H,mul_assoc] using hJm) (by simpa [F3,D2,H] using (le_max_right F (8*D2)))
    (by exact (show 8*D≤F by omega).trans (le_max_left _ _))
    (fun x hx=>(Finset.mem_Icc.mp (hP (Finset.mem_filter.mp hx).1)).2) hdense
  let V':=V\secondVertices G d
  obtain ⟨E,hE',hdis,hcard,hcoarse⟩:=sparse_reserve_small_pair_fraction V' M (2*D) F r (by positivity) (by change 8*(2*(4000000000*C))≤F; convert hF using 1 <;> ring) hr hMlarge
    (fun x hx=>(Finset.mem_Icc.mp (hP (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1)).2) hremain
  have hE:∀ w∈E,w.1∈V∧w.2∈V∧w.1+r≤w.2∧w.2-w.1<K:=by
    intro w hw
    obtain ⟨h1,h2,h3,h4⟩:=hE' w hw
    exact ⟨(Finset.mem_sdiff.mp h1).1,(Finset.mem_sdiff.mp h2).1,h3,h4⟩
  let C0:=V'\pairVertices E
  let m:ℚ:=(∑ x∈A,(1:ℚ)/x)-(∑ w∈E,(1:ℚ)/w.2)-secondBase d G
  have hsum:∑ w∈E,(1:ℚ)/w.2≤(C:ℚ)/F:=by
    have h1:∑ w∈E,(1:ℚ)/w.2≤∑ w∈E,1/(a:ℚ):=by
      apply Finset.sum_le_sum
      intro w hw
      exact one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast (Finset.mem_Icc.mp (hP (Finset.mem_filter.mp (hE w hw).2.1).1)).1)
    rw [Finset.sum_const,nsmul_eq_mul,hcard] at h1
    have hq:((M/F:ℕ):ℚ)*(F:ℚ)≤M:=by exact_mod_cast Nat.div_mul_le_self M F
    have hratioQ:(M:ℚ)≤(C:ℚ)*a:=by exact_mod_cast hratio
    refine h1.trans ?_
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by exact_mod_cast ha : (0:ℚ)<a) (by positivity)).2
    nlinarith
  have hC0:C0⊆V:=Finset.sdiff_subset.trans Finset.sdiff_subset
  have hCd:Disjoint C0 (pairVertices E):=Finset.disjoint_left.mpr (fun d hd hV=>(Finset.mem_sdiff.mp hd).2 hV)
  have hmass: (1:ℚ)/(8*D)≤∑ d∈C0,(1:ℚ)/d:=by
    have h1:∑ d∈C0,1/(M:ℚ)≤∑ d∈C0,(1:ℚ)/d:=by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp (hP (Finset.mem_filter.mp (hC0 hd)).1)
      exact one_div_le_one_div_of_le (by exact_mod_cast ha.trans_le hl) (by exact_mod_cast hu)
    rw [Finset.sum_const,nsmul_eq_mul] at h1
    have hfloor:M≤8*D*(M/(4*D)):=by
      have hn:=Nat.div_add_mod M (4*D)
      have hr:=Nat.mod_lt M (show 0<4*D by positivity)
      have hd:=Nat.div_mul_le_self M (4*D)
      have he:8*D*(M/(4*D))=2*((4*D)*(M/(4*D))):=by ring
      rw [he]
      omega
    have hcard':M≤8*D*C0.card:=hfloor.trans (Nat.mul_le_mul_left _ (show M/(4*D)≤C0.card by change M/(4*D)≤(V'\pairVertices E).card; convert hcoarse using 2 <;> ring))
    refine le_trans ?_ h1
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by exact_mod_cast hM : (0:ℚ)<M)).2
    exact_mod_cast (by simpa [mul_comm,mul_assoc,mul_left_comm] using hcard')
  have hcap:1/(a:ℚ)≤(E.card:ℚ)*r/(M:ℚ)^2:=by
    have hfloor:M≤2*F*(M/F):=by
      have hn:=Nat.div_add_mod M F
      have hr:=Nat.mod_lt M hF0
      have he:2*F*(M/F)=2*(F*(M/F)):=by ring
      rw [he]
      omega
    have hcard':M≤2*F*E.card:=by rw [hcard];exact hfloor
    have hcardQ:(M:ℚ)≤2*(F:ℚ)*E.card:=by exact_mod_cast hcard'
    have hratioQ:(M:ℚ)≤(C:ℚ)*a:=by exact_mod_cast hratio
    have hM0:0<(M:ℚ):=by exact_mod_cast hM
    have ha0:0<(a:ℚ):=by exact_mod_cast ha
    apply (div_le_div_iff₀ ha0 (by positivity)).2
    dsimp [r]
    push_cast
    have hh:=mul_le_mul hcardQ hratioQ hM0.le (show 0≤2*(F:ℚ)*E.card by positivity)
    nlinarith only [hh]
  have hGbase0:0≤secondBase d G:=by unfold secondBase;exact Finset.sum_nonneg (fun q hq=>by positivity)
  have hGbase:secondBase d G≤(2*(C:ℚ))/F:=by
    unfold secondBase
    have h1:∑ q∈G,((1:ℚ)/(q.1+d:ℕ)+1/q.2)≤∑ q∈G,2/(a:ℚ):=by
      apply Finset.sum_le_sum
      intro q hq
      obtain ⟨h1,h2,h3,h4,_,_⟩:=hG q hq
      have h2':a≤q.1+d:=(Finset.mem_Icc.mp (hP (Finset.mem_filter.mp h2).1)).1
      have h3':a≤q.2:=(Finset.mem_Icc.mp (hP (Finset.mem_filter.mp h3).1)).1
      have hL:=one_div_le_one_div_of_le (by exact_mod_cast ha : (0:ℚ)<a) (by exact_mod_cast h2' : (a:ℚ)≤(↑(q.1+d):ℚ))
      have hR:=one_div_le_one_div_of_le (by exact_mod_cast ha : (0:ℚ)<a) (by exact_mod_cast h3' : (a:ℚ)≤q.2)
      rw [show (2:ℚ)/a=1/a+1/a by ring]
      exact add_le_add hL hR
    rw [Finset.sum_const,nsmul_eq_mul,hGc] at h1
    have hq:((M/F3:ℕ):ℚ)*(F3:ℚ)≤M:=by exact_mod_cast Nat.div_mul_le_self M F3
    have hFle:(F:ℚ)≤F3:=by exact_mod_cast (le_max_left F (8*D2))
    have hratioQ:(M:ℚ)≤(C:ℚ)*a:=by exact_mod_cast hratio
    refine h1.trans ?_
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ (by exact_mod_cast ha : (0:ℚ)<a) (by positivity)).2
    nlinarith only [hq,hratioQ,mul_le_mul_of_nonneg_left hFle (show 0≤((M/F3:ℕ):ℚ) by positivity)]
  have hsep:Disjoint (C0∪pairVertices E) (secondVertices G d):=by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hx with hx|hx
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2 hy
    · obtain ⟨q,hq,hx⟩:=Finset.mem_biUnion.mp hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact (Finset.mem_sdiff.mp (hE' q hq).1).2 hy
      · exact (Finset.mem_sdiff.mp (hE' q hq).2.1).2 hy
  have hgw:∀ q∈G,a≤q.1∧q.1+R≤q.2∧q.2+d≤M∧q.2-q.1≤J:=by
    intro q hq
    obtain ⟨h1,h2,h3,h4,h5,h6⟩:=hG q hq
    exact ⟨(Finset.mem_Icc.mp (hP (Finset.mem_filter.mp h1).1)).1,h5,(Finset.mem_Icc.mp (hP (Finset.mem_filter.mp h4).1)).2,by exact (show q.2-q.1<J by simpa [J,D2,H,mul_assoc] using h6).le⟩
  obtain ⟨hw,hcap2⟩:=cubic_weight_capacity G a M C d R H J F3 K ha hM hC hd hR hratio hF3 h2F3 hGc (by dsimp [R];omega) (by simpa [H] using hdH.le) hgw
  refine ⟨A,hA,hg,hpass,hholes,m,by dsimp [m];rw [show (3:ℚ)*C/F=C/F+2*C/F by ring];linarith,by dsimp [m];have h:0≤∑ w∈E,(1:ℚ)/w.2:=Finset.sum_nonneg (fun w hw=>by positivity);linarith,?_⟩
  intro z hlo hhi
  have hb:m-z≤∑ x∈C0,(1:ℚ)/x:= (by linarith : m-z≤(1:ℚ)/(8*D)).trans hmass
  have hlow:0≤(∑ x∈A,(1:ℚ)/x)-(∑ w∈E,(1:ℚ)/w.2)-(z+secondBase d G):=by dsimp [m] at hhi;linarith
  have hhigh:(∑ x∈A,(1:ℚ)/x)-(∑ w∈E,(1:ℚ)/w.2)-(z+secondBase d G)≤∑ x∈C0,(1:ℚ)/x:=by dsimp [m] at hb;linarith
  have he:(K3:ℚ)/(a:ℚ)^3=(2*(H:ℚ)*J*C)/(a:ℚ)^3:=by dsimp [K3];push_cast;ring
  exact safe_three_stage_mass A P E G C0 M B a r K d z ((K3:ℚ)/(a:ℚ)^3) hB ha hM hr hA hg hP (fun x hx=>(hprops x hx).1) (fun x hx=>(hprops x hx).2) hpass hE hdis hC0 hCd (fun q hq=>⟨(hG q hq).1,(hG q hq).2.1,(hG q hq).2.2.1,(hG q hq).2.2.2.1⟩) hneq hGdis hsep hlow hhigh hcap (by positivity) (by rw [he];exact hw) hcap2
#print axioms eventual_sparse_high_cubic_interval
end Erdos287
