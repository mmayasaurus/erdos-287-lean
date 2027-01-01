/- CORRECTION (2027-01-01): the rendered Peng PDF Lemma 4.1 uses b_s + 4δ², not b_s + 4δ. The calculations below involving the linear-cost expression are hypothetical and establish no discrepancy in the paper. See CompactPengCorrectedLevel.lean. -/
import CompactPengLevelAudit
namespace Erdos287.CompactPole

/-- A necessary lower bound on the idealized diagonal coefficient budget.
For fixed distribution cap B and group threshold 26/7, the
available gain from any b,d is bounded by this completed-square
inequality. This is independent of how the kernel is built. -/
theorem peng26_minimum_diagonal_scale (b d T C:ℝ)
    (hb:0<b) (hd:0<d) (hT:0<T) (hC:0<C)
    (hlevel:b+4*d≤27/50) (hTcap:T≤C*d)
    (hscore:26/T+2/b<26/7) :
    25000000<C := by
  by_contra! hc
  have h1:26/T<26/7-2/b:=by linarith
  have h2:26*b < (26/7*b-2)*T := by
    have h' := mul_lt_mul_of_pos_right h1 hb
    have he : (2/b)*b=2 := by field_simp
    rw [sub_mul,he] at h'
    have h'' := mul_lt_mul_of_pos_right h' hT
    have he' : 26/T*b*T=26*b := by field_simp
    rwa [he'] at h''
  have hpos:0<26/7*b-2:=by by_contra! hn';nlinarith [mul_nonpos_of_nonpos_of_nonneg hn' hT.le]
  have hcap:T≤6250000*(27/50-b):=by
    have h:=mul_le_mul_of_nonneg_right hc hd.le
    linarith
  have h3:=mul_le_mul_of_nonneg_left hcap hpos.le
  have h4:26*b<(26/7*b-2)*(6250000*(27/50-b)):=h2.trans_le h3
  have h5:0≤(b-(87624909/162500000:ℝ))^2:=sq_nonneg _
  have hpoly : (26/7*b-2)*(6250000*(27/50-b))-26*b =
      -(162500000/7:ℝ)*(b-87624909/162500000)^2 - (322741719/1137500000:ℝ) := by ring
  nlinarith

#print axioms peng26_minimum_diagonal_scale
end Erdos287.CompactPole
