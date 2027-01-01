import XingLCMTopShortRow
import XingTruncatedQuotient
open scoped BigOperators
namespace Erdos287

/-- A maximal denominator whose prime-power cofactor is too short
cannot occur in a grid-compatible gap-safe pattern at any scale.
This includes every exact prime power, and many composite endpoints. -/
theorem xing_endpoint_cofactor_barrier (A:Finset ℕ) (a Y p e j:ℕ)
    (hp:p.Prime) (he:0<e) (hj:0<j) (hjsmall:j*Nat.lcmUpto j<p)
    (hY0:0<Y) (hY:Y<p^e)
    (hA:∀ n∈A,0<n∧n≤p^e*j) (hg:gapSafe A a (p^e*j)):
    ¬Nat.lcmUpto (p^e*j)/xingOddLCM Y∣∑ n∈A,Nat.lcmUpto (p^e*j)/n := by
  intro hpass
  have hpow:0<p^e:=pow_pos hp.pos _
  have hM:p^e≤p^e*j:=Nat.le_mul_of_pos_right _ hj
  have hK:j<p:=by
    have hl:0<Nat.lcmUpto j:=Nat.lcmUpto_pos _
    have hh:j≤j*Nat.lcmUpto j:=Nat.le_mul_of_pos_right _ hl
    exact hh.trans_lt hjsmall
  have hjM:j≤p^e*j:=Nat.le_mul_of_pos_left _ hpow
  have hd:(p^e*j)/p^e=j:=by rw [Nat.mul_comm,Nat.mul_div_cancel _ hpow]
  have hnot:=xing_lcm_top_short_row A Y (p^e*j) p e j hY0 (hY.le.trans hM) hp he hY hM
    hd.le hK hjM hA hjsmall hpass
  exact hnot _ hg.2.1 (dvd_mul_right _ _)

#print axioms xing_endpoint_cofactor_barrier
end Erdos287
