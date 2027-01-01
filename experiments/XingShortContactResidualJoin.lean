import XingComplementFactor
import XingProtectedReserveCorrection
open Filter
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
set_option maxHeartbeats 500000

/-- Once an initial mask passes the exact high quotient and lies in
the reserve's middle mass window, the residual-grid assumption is
automatic. The high quotient pass remains unproved in general. -/
theorem xing_short_contact_residual_join (k d:ℕ) (hk:64≤k):
    ∀ᶠ h:ℕ in atTop,∃ y≤h/16,∀ J:ℕ,0<J→J≤2^(d*(Nat.log 2 (h-y)+1))→17*J+1<2^(3*h-1)→∀ B A:Finset ℕ,∀ a M:ℕ,
      2^y≤M → B.card≤2^(5*h/2) →
      let Q:=xingOddLCM (2^y)
      let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\B
      (∀ n∈A,0<n∧n≤M) →
      gapSafe A a M → (∀ n∈S,ClearSite A a M n) →
      Nat.lcmUpto M/Q∣∑ n∈A,Nat.lcmUpto M/n →
      0<(∑ n∈A,(1:ℚ)/n)-1 →
      (∑ n∈S,(1:ℚ)/n)/4≤(∑ n∈A,(1:ℚ)/n)-1 →
      (∑ n∈A,(1:ℚ)/n)-1≤3*(∑ n∈S,(1:ℚ)/n)/4 →
      ∃ V⊆A,gapSafe V a M∧∑ n∈V,(1:ℚ)/n=1 := by
  filter_upwards [xing_protected_reserve_correction k d hk] with h hh
  obtain ⟨y,hy,hs⟩:=hh
  refine ⟨y,hy,?_⟩
  intro J hJ hJb hJL B A a M hyM hB
  dsimp
  let Q:=xingOddLCM (2^y)
  let S:=((Finset.Icc (2^(3*h-1)) (2^(3*h))).filter fun n=>0<n∧n∣Q∧∀ q j:ℕ,q.Prime→0<j→j≤J→n-1≠j*q∧n+1≠j*q)\B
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
    have hh:0<((-r:ℤ):ℚ):= (div_pos_iff.mp hpos).resolve_right (fun h=>by linarith [h.2]) |>.1
    exact_mod_cast hh
  have hrnat:0<(-r).toNat:=by omega
  have he:(∑ n∈A,(1:ℚ)/n)-1=(((-r).toNat:ℕ):ℚ)/Q:=by
    rw [hr']
    exact congrArg (fun x:ℚ=>x/(Q:ℚ)) (by exact_mod_cast (Int.toNat_of_nonneg hr0.le).symm)
  apply hs J hJ hJb hJL B A a M (-r).toNat 1 hB hgap hclear hrnat
  · exact hlo.trans_eq he
  · exact he.symm.trans_le hhi
  · exact he

#print axioms xing_short_contact_residual_join
end Erdos287
