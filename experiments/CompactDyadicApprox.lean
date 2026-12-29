import Mathlib.Tactic
import Mathlib.Data.Nat.Log
namespace Erdos287.FreeLayerLift

theorem dyadic_smooth_approx (X:ℕ) (hX:7≤X):
    ∃ m a:ℕ, 7≤m ∧ m≤12 ∧ m*2^a≤X ∧ 6*X≤7*(m*2^a) := by
  let a:=Nat.log 2 (X/7)
  let t:=2^a
  have hx: X/7≠0:=by omega
  have ht:0<t:=by dsimp [t];positivity
  have hl:7*t≤X:=by
    have h:=Nat.pow_log_le_self 2 hx
    change t≤X/7 at h
    omega
  have hh:X<14*t:=by
    have h:=Nat.lt_pow_succ_log_self (by decide:1<2) (X/7)
    rw [pow_succ] at h
    change X/7<t*2 at h
    omega
  by_cases h:X≥12*t
  · exact ⟨12,a,by decide,by decide,h,by omega⟩
  let m:=X/t
  have hm:7≤m :=(Nat.le_div_iff_mul_le ht).2 hl
  have hm':m<12 :=(Nat.div_lt_iff_lt_mul ht).2 (by omega)
  have hlow:m*t≤X:=Nat.div_mul_le_self _ _
  have hhigh:X<(m+1)*t:=(Nat.div_lt_iff_lt_mul ht).1 (by omega)
  have hmineq:6*(m+1)≤7*m:=by omega
  have hprod:=Nat.mul_le_mul_right t hmineq
  exact ⟨m,a,hm,hm'.le,hlow,by change 6*X≤7*(m*t);nlinarith⟩

theorem smooth_multiplier (p r:ℕ) (hp:13≤p) (hr:0<r):
    ∃ t:ℕ,0<t ∧ t≤p^(r-1) ∧ 6*p^(r-1)≤7*t ∧
      (∀ q:ℕ,q.Prime→13≤q→¬q∣t) := by
  by_cases he:r=1
  · subst r
    exact ⟨1,by decide,by simp,by simp,fun q hq hq' h=>by have :=Nat.le_of_dvd (by decide:0<1) h;omega⟩
  have hpow:7≤p^(r-1):=by
    have h:=Nat.pow_le_pow_right (show 0<p by omega) (show 1≤r-1 by omega)
    simp at h
    omega
  obtain ⟨m,a,hm,hm',hl,hh⟩:=dyadic_smooth_approx _ hpow
  refine ⟨m*2^a,by positivity,hl,hh,?_⟩
  intro q hq hq' hd
  rcases hq.dvd_mul.mp hd with h|h
  · have :=Nat.le_of_dvd (show 0<m by omega) h
    omega
  · have :=Nat.le_of_dvd (by decide:0<2) (hq.dvd_of_dvd_pow h)
    omega

#print axioms smooth_multiplier
end Erdos287.FreeLayerLift
