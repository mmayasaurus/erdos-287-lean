import SparseReserveFreeAndPair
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
theorem eventual_sparse_high_fine_interval_small (C F L:ℕ) (hC:0<C) (hF:8*(4000000000*C)≤F):
    ∃ D K:ℕ,D=4000000000*C∧0<D∧0<K∧∀ᶠ n:ℕ in atTop,∀ M B a:ℕ,
      0<M→0<a→a≤M→M≤C*(M-a)→M≤C*a→B≤M→M≤B*B→2^(n/2)≤B→n=Nat.log 2 M→M^11<B^20→
      (∃ A⊆Finset.Icc a M,compactGapSafe A a M∧
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d))→
      ∃ A⊆Finset.Icc a M,compactGapSafe A a M∧
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)∧
        L*(Finset.Icc a M\A).card≤M∧
        ∃ m:ℚ,(∑ d∈A,(1:ℚ)/d)-(C:ℚ)/F≤m∧m≤∑ d∈A,(1:ℚ)/d∧
        ∀ z:ℚ,m-1/(4*D)≤z→z≤m→
          ∃ S⊆A,compactGapSafe S a M∧
            (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)∧
            0≤(∑ d∈S,(1:ℚ)/d)-z∧(∑ d∈S,(1:ℚ)/d)-z≤(K:ℚ)/(a:ℚ)^2 := by
  let D:=4000000000*C
  let r:=2*F*C
  let K:=16*D*r
  have hD:0<D:=by dsimp [D];positivity
  have hF0:0<F:=(show 0<8*D by positivity).trans_le hF
  have hr:0<r:=by dsimp [r];positivity
  have hK:0<K:=by dsimp [K];positivity
  refine ⟨D,K,rfl,hD,hK,?_⟩
  have hF0:0<F:=(show 0<8*D by positivity).trans_le hF
  filter_upwards [eventual_sparse_high_smooth_reserve_explicit C L hC,eventually_ge_atTop (max K (max (16*D) (2*F)))] with n hn hlarge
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
  have h16:16*D≤M:=((le_max_left _ _).trans ((le_max_right _ _).trans hlarge)).trans (by rw [hlog];exact Nat.log_le_self _ _)
  have h2F:2*F≤M:=((le_max_right _ _).trans ((le_max_right _ _).trans hlarge)).trans (by rw [hlog];exact Nat.log_le_self _ _)
  obtain ⟨E,hE,hdis,hcard,hcoarse⟩:=sparse_reserve_small_pair_fraction V M D F r hD hF hr hMlarge (fun d hd=>(Finset.mem_Icc.mp (hP (Finset.mem_filter.mp hd).1)).2) hdense
  let C0:=V\pairVertices E
  let m:ℚ:=(∑ d∈A,(1:ℚ)/d)-(∑ w∈E,(1:ℚ)/w.2)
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
  have hC0:C0⊆V:=Finset.sdiff_subset
  have hCd:Disjoint C0 (pairVertices E):=Finset.disjoint_left.mpr (fun d hd hV=>(Finset.mem_sdiff.mp hd).2 hV)
  have hmass: (1:ℚ)/(4*D)≤∑ d∈C0,(1:ℚ)/d:=by
    have h1:∑ d∈C0,1/(M:ℚ)≤∑ d∈C0,(1:ℚ)/d:=by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp (hP (Finset.mem_filter.mp (hC0 hd)).1)
      exact one_div_le_one_div_of_le (by exact_mod_cast ha.trans_le hl) (by exact_mod_cast hu)
    rw [Finset.sum_const,nsmul_eq_mul] at h1
    have hfloor:M≤4*D*(M/(2*D)):=by
      have hn:=Nat.div_add_mod M (2*D)
      have hr:=Nat.mod_lt M (show 0<2*D by positivity)
      have hd:=Nat.div_mul_le_self M (2*D)
      have he:4*D*(M/(2*D))=2*((2*D)*(M/(2*D))):=by ring
      rw [he]
      omega
    have hcard':M≤4*D*C0.card:=hfloor.trans (Nat.mul_le_mul_left _ hcoarse)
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
  refine ⟨A,hA,hg,hpass,hholes,m,by dsimp [m];linarith,by dsimp [m];have h:0≤∑ w∈E,(1:ℚ)/w.2:=Finset.sum_nonneg (fun w hw=>by positivity);linarith,?_⟩
  intro z hlo hhi
  -- a quarter of the coarse reciprocal capacity is always available
  have hb:m-z≤∑ d∈C0,(1:ℚ)/d:=by
    exact (by linarith : m-z≤(1:ℚ)/(4*D)).trans hmass
  exact safe_two_stage_mass A P E C0 M B a r K z hB ha hM hr hA hg hP (fun d hd=>(hprops d hd).1) (fun d hd=>(hprops d hd).2) hpass hE hdis hC0 hCd (by dsimp [m] at hhi;linarith) hb hcap
#print axioms eventual_sparse_high_fine_interval_small
end Erdos287
