/- CORRECTION (2027-01-01): the rendered Peng PDF Lemma 4.1 uses b_s + 4δ², not b_s + 4δ. The calculations below involving the linear-cost expression are hypothetical and establish no discrepancy in the paper. See CompactPengCorrectedLevel.lean. -/
import CompactPengJointBudget
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

noncomputable def pengDiagonal : ℝ := (26:ℝ)*(1+1/100000)/((1-1/100000)*(1-1/10000000))
noncomputable def pengR : ℝ := (1+1/100000)*(1+1/10000000)/((1-1/100000)^2*(1-1/10000000)^2)
noncomputable def pengSlack : ℝ := (3/10000+1/100000)*pengR

/-- Retaining all explicit error allowances of the displayed
26-group moment bound raises its necessary joint budget.
This theorem concerns the stated numerical inequality only. -/
theorem peng26_full_budget_barrier (b d T C:ℝ)
    (hb:0<b) (hd:0<d) (hT:0<T)
    (hlevel:b+4*d≤27/50) (hTcap:T≤C*d)
    (hscore:pengDiagonal/T+2*pengR/b+pengSlack<26/7) :
    27681165<C := by
  by_contra! hc
  have h1:pengDiagonal/T<26/7-pengSlack-2*pengR/b:=by linarith
  have h2:pengDiagonal*b < ((26/7-pengSlack)*b-2*pengR)*T := by
    have h' := mul_lt_mul_of_pos_right h1 hb
    have he : (2*pengR/b)*b=2*pengR := by field_simp
    rw [sub_mul,he] at h'
    have h'' := mul_lt_mul_of_pos_right h' hT
    have he' : pengDiagonal/T*b*T=pengDiagonal*b := by field_simp
    rwa [he'] at h''
  have hD:0<pengDiagonal:=by norm_num [pengDiagonal]
  have hpos:0<(26/7-pengSlack)*b-2*pengR:=by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn hT.le)) ((mul_pos hD hb).trans h2)
  have hcap:T≤(27681165/4:ℝ)*(27/50-b):=by
    have h:=mul_le_mul_of_nonneg_right hc hd.le
    linarith
  have h3:=mul_le_mul_of_nonneg_left hcap hpos.le
  have h4:pengDiagonal*b<((26/7-pengSlack)*b-2*pengR)*((27681165/4:ℝ)*(27/50-b)):=h2.trans_le h3
  have h5:0≤(b-(431190425022784608199927843513087/799595203546956554835138679678100:ℝ))^2:=sq_nonneg _
  have hpoly : ((26/7-pengSlack)*b-2*pengR)*((27681165/4:ℝ)*(27/50-b))-pengDiagonal*b =
      -(39979760177347827741756933983905/1555524133495126635244446:ℝ)*(b-431190425022784608199927843513087/799595203546956554835138679678100)^2 - (6699808506517432272918139115805435501196374059730431/24875792722884780048767971305079915156357816917721856652000:ℝ) := by
    unfold pengDiagonal pengSlack pengR
    ring
  nlinarith

#print axioms peng26_full_budget_barrier
end Erdos287.CompactPole
namespace Erdos287.CompactPole
/-- Explicit feasible arithmetic parameters with all displayed
moment allowances, leaving some slack in the level. This does
not assert the analytic distribution or kernel estimates. -/
theorem peng26_full_budget_candidate :
    let b:ℝ:=53927/100000
    let d:ℝ:=18249/100000000
    let T:ℝ:=5474
    b+4*d<27/50 ∧ T≤30000000*d ∧
      pengDiagonal/T+2*pengR/b+pengSlack<26/7 := by
  norm_num [pengDiagonal,pengR,pengSlack]
#print axioms peng26_full_budget_candidate
end Erdos287.CompactPole
