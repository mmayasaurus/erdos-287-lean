import SparseHighReserveExplicit
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1500000
/-- Near the upper harmonic-mass boundary, high feasibility alone
now implies approximation to 1 from above, with error ≤1/a.
The full interval must exceed 1 by a fixed amount small enough
to fit the safe smooth reserve; no second feasible mask is assumed. -/
theorem eventual_sparse_high_target_one (C:ℕ) (hC:0<C):
    ∃ ε:ℚ,0<ε∧∀ δ:ℚ,0<δ→
    ∀ᶠ n:ℕ in atTop,∀ M B a:ℕ,
      0<M→0<a→a≤M→M≤C*(M-a)→M≤C*a→B≤M→M≤B*B→2^(n/2)≤B→n=Nat.log 2 M→M^11<B^20→
      1+δ≤∑ d∈Finset.Icc a M,(1:ℚ)/d→
      (∑ d∈Finset.Icc a M,(1:ℚ)/d)≤1+ε→
      (∃ A⊆Finset.Icc a M,compactGapSafe A a M∧
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d))→
      ∃ S⊆Finset.Icc a M,compactGapSafe S a M∧
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)∧
        1≤∑ d∈S,(1:ℚ)/d ∧ (∑ d∈S,(1:ℚ)/d)≤1+1/(a:ℚ) := by
  let ε:ℚ:=1/(4000000000*(C:ℚ))
  refine ⟨ε,by dsimp [ε];positivity,?_⟩
  intro δ hδ
  obtain ⟨L,hL⟩:=exists_nat_gt ((C:ℚ)/δ)
  have hreserve:=eventual_sparse_high_smooth_reserve_explicit C (L+1) hC
  filter_upwards [hreserve] with n hn
  intro M B a hM ha haM hwidth hratio hB hBsq hBlo hlog hsep hlo hhi hex
  obtain ⟨A,P,hA,hg,hpass,hP,hprops,hbudget,hholes⟩:=hn M B a hM ha haM hwidth hB hBsq hBlo hlog hsep hex
  have hmass:∑ d∈Finset.Icc a M\A,(1:ℚ)/d≤((Finset.Icc a M\A).card:ℚ)/a:=by
    have hh:∑ d∈Finset.Icc a M\A,(1:ℚ)/d≤∑ d∈Finset.Icc a M\A,1/(a:ℚ):=by
      apply Finset.sum_le_sum
      intro d hd
      exact one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1).1)
    simpa [div_eq_mul_inv] using hh
  have hL':(C:ℚ)≤δ*((L:ℚ)+1):=by
    have hh: (C:ℚ)<(L:ℚ)*δ:=(div_lt_iff₀ hδ).mp hL
    linarith
  have hholesQ:((L:ℚ)+1)*((Finset.Icc a M\A).card:ℚ)≤M:=by exact_mod_cast hholes
  have hratioQ:(M:ℚ)≤(C:ℚ)*a:=by exact_mod_cast hratio
  have hsmall:((Finset.Icc a M\A).card:ℚ)/a≤δ:=by
    apply (div_le_iff₀ (by exact_mod_cast ha)).2
    apply (mul_le_mul_iff_left₀ (show 0<(L:ℚ)+1 by positivity)).mp
    nlinarith only [hholesQ,hratioQ,mul_le_mul_of_nonneg_right hL' (show 0≤(a:ℚ) by positivity)]
  have hsplit:=Finset.sum_sdiff (f:=fun d:ℕ=>(1:ℚ)/d) hA
  have hAlo:1≤∑ d∈A,(1:ℚ)/d:=by linarith [hmass.trans hsmall]
  have hAhi:∑ d∈A,(1:ℚ)/d≤1+ε:=by
    exact (Finset.sum_le_sum_of_subset_of_nonneg hA (by intros; positivity)).trans hhi
  have hdel:=sparse_safe_reserve_mass_bracket P A M B a 1 hB ha hM hA hg hP (fun d hd=>(hprops d hd).1) (fun d hd=>(hprops d hd).2) hpass hAlo (by
    apply (le_div_iff₀ (by exact_mod_cast hM)).2
    exact (mul_le_mul_of_nonneg_right (show (∑ d∈A,(1:ℚ)/d)-1≤ε by linarith) (show 0≤(M:ℚ) by positivity)).trans hbudget)
  obtain ⟨S,hS,hg,hpass,hlo,hhi⟩:=hdel
  exact ⟨S,hS.trans hA,hg,hpass,by linarith,by linarith⟩
#print axioms eventual_sparse_high_target_one
end Erdos287
