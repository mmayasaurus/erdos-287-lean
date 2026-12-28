import SparseHighFineSmall
open Filter
open scoped Topology BigOperators
namespace Erdos287
/-- The quadratic-resolution interval can be centered so that
1 is inside it whenever the full mass has fixed positive excess
in a sufficiently narrow strip. The initial high test is assumed,
but all coarse and fine supply conditions are derived. -/
theorem eventual_sparse_high_quadratic_one (C:ℕ) (hC:0<C):
    ∃ ε:ℚ,0<ε∧∀ δ:ℚ,0<δ→∃ K:ℕ,0<K∧
    ∀ᶠ n:ℕ in atTop,∀ M B a:ℕ,
      0<M→0<a→a≤M→M≤C*(M-a)→M≤C*a→B≤M→M≤B*B→2^(n/2)≤B→n=Nat.log 2 M→M^11<B^20→
      1+δ≤∑ d∈Finset.Icc a M,(1:ℚ)/d→
      (∑ d∈Finset.Icc a M,(1:ℚ)/d)≤1+ε→
      (∃ A⊆Finset.Icc a M,compactGapSafe A a M∧
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d))→
      ∃ S⊆Finset.Icc a M,compactGapSafe S a M∧
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)∧
        1≤∑ d∈S,(1:ℚ)/d ∧ (∑ d∈S,(1:ℚ)/d)≤1+(K:ℚ)/(a:ℚ)^2 := by
  let ε:ℚ:=1/(16000000000*(C:ℚ))
  refine ⟨ε,by dsimp [ε];positivity,?_⟩
  intro δ hδ
  obtain ⟨N,hN⟩:=exists_nat_gt (2*(C:ℚ)/δ)
  let F:=max (8*(4000000000*C)) (N+1)
  let L:=N+1
  have hF:8*(4000000000*C)≤F:=le_max_left _ _
  have hF0:0<F:=by dsimp [F];omega
  have hL0:0<L:=by dsimp [L];omega
  have hN':2*(C:ℚ)≤δ*(N:ℚ):=by
    have hh:2*(C:ℚ)<(N:ℚ)*δ:=(div_lt_iff₀ hδ).mp hN
    linarith
  have hFQ:(N:ℚ)≤F:=by exact_mod_cast (show N≤F by dsimp [F];omega)
  have hLQ:(N:ℚ)≤L:=by exact_mod_cast (show N≤L by dsimp [L];omega)
  have hfsmall:(C:ℚ)/F≤δ/2:=by
    apply (div_le_iff₀ (by exact_mod_cast hF0 : (0:ℚ)<F)).2
    nlinarith only [hN',mul_le_mul_of_nonneg_left hFQ hδ.le]
  obtain ⟨D,K,hD,hD0,hK,h⟩:=eventual_sparse_high_fine_interval_small C F L hC hF
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with n hn
  intro M B a hM ha haM hwidth hratio hB hBsq hBlo hlog hsep hlo hhi hex
  obtain ⟨A,hA,hg,hpass,hholes,m,hmlo,hmhi,hfine⟩:=hn M B a hM ha haM hwidth hratio hB hBsq hBlo hlog hsep hex
  have hmass:∑ d∈Finset.Icc a M\A,(1:ℚ)/d≤((Finset.Icc a M\A).card:ℚ)/a:=by
    have hh:∑ d∈Finset.Icc a M\A,(1:ℚ)/d≤∑ d∈Finset.Icc a M\A,1/(a:ℚ):=by
      apply Finset.sum_le_sum
      intro d hd
      exact one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1).1)
    simpa [div_eq_mul_inv] using hh
  have hholesQ:(L:ℚ)*((Finset.Icc a M\A).card:ℚ)≤M:=by exact_mod_cast hholes
  have hratioQ:(M:ℚ)≤(C:ℚ)*a:=by exact_mod_cast hratio
  have hL':2*(C:ℚ)≤δ*(L:ℚ):=hN'.trans (mul_le_mul_of_nonneg_left hLQ hδ.le)
  have hsmall:((Finset.Icc a M\A).card:ℚ)/a≤δ/2:=by
    apply (div_le_iff₀ (by exact_mod_cast ha : (0:ℚ)<a)).2
    apply (mul_le_mul_iff_left₀ (show 0<(L:ℚ) by exact_mod_cast hL0)).mp
    nlinarith only [hholesQ,hratioQ,mul_le_mul_of_nonneg_right hL' (show 0≤(a:ℚ) by positivity)]
  have hsplit:=Finset.sum_sdiff (f:=fun d:ℕ=>(1:ℚ)/d) hA
  have hm1:1≤m:=by linarith [hmass.trans hsmall]
  have hm2:m≤1+ε:=hmhi.trans ((Finset.sum_le_sum_of_subset_of_nonneg hA (by intros; positivity)).trans hhi)
  have he:ε=1/(4*(D:ℚ)):=by dsimp [ε];rw [hD];push_cast;ring
  have hm3:m-1/(4*(D:ℚ))≤1:=by rw [←he];linarith
  obtain ⟨S,hS,hg',hp',hsl,hsh⟩:=hfine 1 hm3 hm1
  exact ⟨S,hS.trans hA,hg',hp',by linarith,by linarith⟩
#print axioms eventual_sparse_high_quadratic_one
end Erdos287
