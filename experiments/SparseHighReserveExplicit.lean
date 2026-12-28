import SparseReserveMassControl
import HighMaskSparseLift
import ThirdPowerSmoothTransfer
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1500000
/-- A positive-density reserve of even inactive sites survives
the sparse high-mask lift at large scales, as long as the physical
interval has fixed positive relative width. The cube-root supply
fits below the square-root-separated high cutoff. -/
theorem eventual_sparse_high_smooth_reserve_explicit (C L:ℕ) (hC:0<C):
    ∀ᶠ n:ℕ in atTop,∀ M B a:ℕ,
      0<M→0<a→a≤M→M≤C*(M-a)→B≤M→M≤B*B→2^(n/2)≤B→n=Nat.log 2 M→M^11<B^20→
      (∃ A⊆Finset.Icc a M,compactGapSafe A a M∧
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d))→
      ∃ A P:Finset ℕ,A⊆Finset.Icc a M∧compactGapSafe A a M∧
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)∧
        P⊆Finset.Icc a M∧(∀ d∈P,d%2=0∧boundedPrimePowers d B)∧
        (1/(4000000000*(C:ℚ)))*(M:ℚ)≤(P.card:ℚ)-3*((Finset.Icc a M\A).card:ℚ)-2 ∧ L*(Finset.Icc a M\A).card≤M := by
  let R:=12000000000*C+L
  have hR:0<R:=by dsimp [R];positivity
  let ρ:ℚ:=1/(4000000000*(C:ℚ))
  have hρ:0<ρ:=by dsimp [ρ];positivity
  have hs:=eventual_third_power_buffer_supply C hC
  rw [eventually_atTop] at hs
  obtain ⟨N,hN⟩:=hs
  filter_upwards [eventual_sparse_high_mask_lift R hR,eventually_ge_atTop (max N (max 44 (8000000000*C)))] with n hn hlarge
  intro M B a hM ha haM hwidth hB hBsq hBlo hlog hsep hex
  have hNn:N≤n:=(le_max_left _ _).trans hlarge
  have hnM:n≤M:=by rw [hlog];exact Nat.log_le_self _ _
  have hMlarge:8000000000*C≤M:=((le_max_right _ _).trans (le_max_right _ _)).trans (hlarge.trans hnM)
  have hn44:44≤n:=((le_max_left _ _).trans (le_max_right _ _)).trans hlarge
  obtain ⟨Y,hY,hcount⟩:=hN M (hNn.trans hnM)
  have hMhi:M<2^(n+1):=by rw [hlog];exact Nat.lt_pow_succ_log_self (by decide) _
  have hfit:1073741824*M≤B^3:=by
    have h1:1073741824*M≤2^(30+(n+1)):=by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ hMhi.le
    have hn62:64≤n:=by
      -- 44 is not sufficient for the cube-root constant, use later bound
      have h:8000000000*C≤n:=(le_max_right _ _).trans ((le_max_right _ _).trans hlarge)
      have hc:1≤C:=by omega
      omega
    have h2:30+(n+1)≤(n/2)*3:=by omega
    have hh:2^((n/2)*3)≤B^3:=by rw [pow_mul];exact Nat.pow_le_pow_left hBlo _
    exact h1.trans ((Nat.pow_le_pow_right (by decide) h2).trans hh)
  have hYB:Y≤B:=(Nat.pow_le_pow_iff_left (by decide:3≠0)).mp (hY.trans hfit)
  classical
  let P:Finset ℕ:=(Finset.Icc a M).filter (fun d=>d%2=0∧boundedPrimePowers d B)
  have hPcount:((M-a:ℕ):ℚ)/1000000000≤P.card:=by
    have hc:=hcount a 0 3 ha haM hwidth (by decide) (by decide) (by decide)
    refine hc.trans ?_
    exact_mod_cast (show _≤P.card from Finset.card_le_card (by
      intro d hd
      obtain ⟨hI,hpow⟩:=(@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hd
      obtain ⟨hI',hpar,_,_⟩:=(@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hI
      exact Finset.mem_filter.mpr ⟨hI',hpar,fun p hp=>(hpow p hp).trans hYB⟩))
  obtain ⟨A,hA,hg,hpass,hholes⟩:=hn M B a hM ha hB hBsq hBlo hlog hsep hex
  refine ⟨A,P,hA,hg,hpass,Finset.filter_subset _ _,fun d hd=>(Finset.mem_filter.mp hd).2,?_,?_⟩
  have hwidthQ:(M:ℚ)≤(C:ℚ)*((M-a:ℕ):ℚ):=by exact_mod_cast hwidth
  have hholesQ:(R:ℚ)*((Finset.Icc a M\A).card:ℚ)≤M:=by exact_mod_cast hholes
  have hMQ:(8000000000:ℚ)*C≤M:=by exact_mod_cast hMlarge
  have hC0:0<(C:ℚ):=by exact_mod_cast hC
  have hRle:12000000000*C≤R:=by dsimp [R];omega
  have hholesQ':(12000000000:ℚ)*C*((Finset.Icc a M\A).card:ℚ)≤M:=by
    exact_mod_cast (show (12000000000*C)*(Finset.Icc a M\A).card≤M from (Nat.mul_le_mul_right _ hRle).trans hholes)
  rw [one_div_mul_eq_div]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [hwidthQ,mul_le_mul_of_nonneg_left hPcount (show 0≤(4000000000:ℚ)*C by positivity),hholesQ',hMQ]
  exact (Nat.mul_le_mul_right _ (show L≤R by dsimp [R];omega)).trans hholes
#print axioms eventual_sparse_high_smooth_reserve_explicit
end Erdos287
