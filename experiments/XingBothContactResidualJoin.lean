import XingBothContactExactGrid
open Filter
open scoped Topology BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Exact residual correction with every short ordinary-prime and
proper-power neighbor excluded. The high quotient, clear-site and
middle-mass conditions on the initial mask are still hypotheses. -/
theorem xing_both_contact_residual_join (k d:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ J:ℕ,0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→17*J+1<2^(3*h-1)→
      ∀ B A:Finset ℕ,∀ a M:ℕ,
      2^y≤M → B.card≤2^(5*h/2-1) →
      let Q:=xingOddLCM (2^y)
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\(B∪xingProperContactBad (2^(3*h)) J)
      (∀ n∈A,0<n∧n≤M) → gapSafe A a M → (∀ n∈S,ClearSite A a M n) →
      Nat.lcmUpto M/Q∣∑ n∈A,Nat.lcmUpto M/n →
      0<(∑ n∈A,(1:ℚ)/n)-1 →
      (∑ n∈S,(1:ℚ)/n)/4≤(∑ n∈A,(1:ℚ)/n)-1 →
      (∑ n∈A,(1:ℚ)/n)-1≤3*(∑ n∈S,(1:ℚ)/n)/4 →
      ∃ T⊆A, gapSafe (A\T) a M ∧ ∑ n∈A\T,(1:ℚ)/n=1 ∧
        ∀ n∈T,∀ q e j:ℕ,q.Prime→0<e→q^e≤2^(3*h)→0<j→j≤J→n-1≠j*q^e∧n+1≠j*q^e := by
  filter_upwards [xing_both_contact_middle_grid k d hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro J hJ hJb hJL B A a M hyM hB
  dsimp
  let Q:=xingOddLCM (2^y)
  let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\(B∪xingProperContactBad (2^(3*h)) J)
  intro hA hgap hclear hpass hpos hlo hhi
  obtain ⟨r,hr⟩:=(xing_residual_iff_quotient A (2^y) M hyM hA).2 hpass
  have hQ:(0:ℚ)<Q:=by exact_mod_cast xing_odd_lcm_pos (2^y)
  have hr':(∑ n∈A,(1:ℚ)/n)-1=(-r:ℤ)/ (Q:ℚ):=by
    change (1:ℚ)-∑ n∈A,(1:ℚ)/n=(r:ℚ)/(Q:ℚ) at hr
    push_cast
    rw [neg_div]
    linarith
  have hr0:0< -r:=by
    rw [hr'] at hpos
    have hh:0<((-r:ℤ):ℚ):=(div_pos_iff.mp hpos).resolve_right (fun h=>by linarith [h.2]) |>.1
    exact_mod_cast hh
  have hrnat:0<(-r).toNat:=by omega
  have he:(∑ n∈A,(1:ℚ)/n)-1=(((-r).toNat:ℕ):ℚ)/Q:=by
    rw [hr']
    exact congrArg (fun x:ℚ=>x/(Q:ℚ)) (by exact_mod_cast (Int.toNat_of_nonneg hr0.le).symm)
  obtain ⟨T,hT,ht,hcontact⟩:=hs J hJ hJb hJL B (-r).toNat hB hrnat (hlo.trans_eq he) (he.symm.trans_le hhi)
  have hgeo:∀ n∈T,ClearSite A a M n∧n%2=1:=by
    intro n hn
    have hd:n∣Q:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp (hT hn)).1).2.2.1
    obtain ⟨j,hj⟩:=Odd.of_dvd_nat (xing_odd_lcm_odd (2^y)) hd
    exact ⟨hclear n (hT hn),by omega⟩
  have hsafe:=clear_parity_delete_safe A T a M 1 hgap hgeo
  have hTA:T⊆A:=fun n hn=>(hgeo n hn).1.2.2.1
  have hsplit:=Finset.sum_sdiff (f:=fun n:ℕ=>(1:ℚ)/n) hTA
  exact ⟨T,hTA,hsafe,by linarith,hcontact⟩

#print axioms xing_both_contact_residual_join
end Erdos287
