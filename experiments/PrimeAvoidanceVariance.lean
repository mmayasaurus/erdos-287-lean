import PrimeAvoidanceMoments
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
theorem natDiv_real_bounds (H q:ℕ) (hq:0<q):
    (H:ℝ)/q-1≤(H/q:ℕ) ∧ ((H/q:ℕ):ℝ)≤(H:ℝ)/q := by
  have hqr:0<(q:ℝ):=by exact_mod_cast hq
  have h:=Nat.div_add_mod H q
  have hm:=Nat.mod_lt H hq
  have he:(H:ℝ)=(q:ℝ)*(H/q:ℕ)+(H%q:ℕ):=by exact_mod_cast h.symm
  have hr:((H%q:ℕ):ℝ)<q:=by exact_mod_cast hm
  have h0:0≤((H%q:ℕ):ℝ):=by positivity
  constructor
  · rw [sub_le_iff_le_add]
    apply (div_le_iff₀ hqr).2
    nlinarith
  · apply (le_div_iff₀ hqr).2
    nlinarith

theorem primeHit_first_lower (H:ℕ) (P:Finset ℕ) (hp:∀ q∈P,q.Prime):
    (H:ℝ)*primeReciprocalMean P-P.card≤∑ d∈Finset.Icc 1 H,primeHitCount P d := by
  rw [hit_first_moment H P (fun q hq=>(hp q hq).pos)]
  unfold primeReciprocalMean
  rw [Finset.mul_sum]
  have he:(∑ q∈P,(H:ℝ)*((1:ℝ)/q))-(P.card:ℝ)=∑ q∈P,((H:ℝ)/q-1):=by
    rw [Finset.sum_sub_distrib]
    simp [div_eq_mul_inv]
  rw [he]
  exact Finset.sum_le_sum (fun q hq=>(natDiv_real_bounds H q (hp q hq).pos).1)

theorem primeHit_second_upper (H:ℕ) (P:Finset ℕ) (hp:∀ q∈P,q.Prime):
    ∑ d∈Finset.Icc 1 H,(primeHitCount P d)^2 ≤
      (H:ℝ)*(primeReciprocalMean P)^2+(H:ℝ)*primeReciprocalMean P := by
  have he:∀ d:ℕ,(primeHitCount P d)^2=∑ q∈P,∑ r∈P,((if q∣d then 1 else 0):ℝ)*(if r∣d then 1 else 0):=by
    intro d
    rw [pow_two,primeHitCount,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum]
  simp only [he]
  rw [Finset.sum_comm]
  have hswap:(∑ q∈P,∑ d∈Finset.Icc 1 H,∑ r∈P,((if q∣d then 1 else 0):ℝ)*(if r∣d then 1 else 0))=
    ∑ q∈P,∑ r∈P,∑ d∈Finset.Icc 1 H,((if q∣d then 1 else 0):ℝ)*(if r∣d then 1 else 0):=by
    apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.sum_comm]
  rw [hswap]
  have hb:∀ q∈P,∀ r∈P,(∑ d∈Finset.Icc 1 H,((if q∣d then 1 else 0):ℝ)*(if r∣d then 1 else 0))≤
      (H:ℝ)*((1:ℝ)/q)*((1:ℝ)/r)+(if q=r then (H:ℝ)/q else 0):=by
    intro q hq r hr
    rw [hit_pair_moment H P q r (hp q hq) (hp r hr)]
    by_cases h:q=r
    · rw [if_pos h,if_pos h]
      exact (natDiv_real_bounds H q (hp q hq).pos).2.trans (by nlinarith [show 0≤(H:ℝ)*((1:ℝ)/q)*((1:ℝ)/r) by positivity])
    · rw [if_neg h,if_neg h,add_zero]
      have hh: (H:ℝ)/(q*r:ℕ)=(H:ℝ)*((1:ℝ)/q)*((1:ℝ)/r):=by push_cast;ring
      exact (natDiv_real_bounds H (q*r) (Nat.mul_pos (hp q hq).pos (hp r hr).pos)).2.trans_eq hh
  refine (Finset.sum_le_sum (fun q hq=>Finset.sum_le_sum (hb q hq))).trans_eq ?_
  simp only [Finset.sum_add_distrib]
  have hdiag:(∑ q∈P,∑ r∈P,if q=r then (H:ℝ)/q else 0)=∑ q∈P,(H:ℝ)/q:=by
    apply Finset.sum_congr rfl
    intro q hq
    simp [hq]
  rw [hdiag]
  unfold primeReciprocalMean
  rw [pow_two,←mul_assoc,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro q hq
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r hr
    ring
  · rw [Finset.mul_sum];simp [div_eq_mul_inv]
/-- Turán-style variance bound with an explicit floor loss.
The diagonal contributes at most H μ, and the rounding loss
from the first moment contributes at most 2 μ |P|. -/
theorem primeHit_centered_variance (H:ℕ) (P:Finset ℕ) (hp:∀ q∈P,q.Prime):
    ∑ d∈Finset.Icc 1 H,(primeHitCount P d-primeReciprocalMean P)^2 ≤
      (primeReciprocalMean P)*(H+2*(P.card:ℝ)) := by
  let μ:=primeReciprocalMean P
  have hμ:0≤μ:=Finset.sum_nonneg (fun q hq=>by positivity)
  have hfirst:=primeHit_first_lower H P hp
  have hsecond:=primeHit_second_upper H P hp
  have he:(∑ d∈Finset.Icc 1 H,(primeHitCount P d-μ)^2) =
      (∑ d∈Finset.Icc 1 H,(primeHitCount P d)^2)-2*μ*(∑ d∈Finset.Icc 1 H,primeHitCount P d)+(H:ℝ)*μ^2:=by
    simp_rw [sub_sq]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
    have hh:(∑ d∈Finset.Icc 1 H,2*primeHitCount P d*μ)=(2*μ)*(∑ d∈Finset.Icc 1 H,primeHitCount P d):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    rw [hh,Finset.sum_const,Nat.card_Icc,nsmul_eq_mul]
    simp
  change _≤μ*(H+2*(P.card:ℝ))
  rw [he]
  change (H:ℝ)*μ-P.card≤_ at hfirst
  change _≤(H:ℝ)*μ^2+(H:ℝ)*μ at hsecond
  nlinarith only [hsecond,mul_le_mul_of_nonneg_left hfirst (show 0≤2*μ by positivity)]
/-- Quantitative upper bound for integers avoiding a prime set.
In particular if its reciprocal prime mass tends to infinity
and the finite prime count is tiny relative to H, the avoiding
fraction tends to zero. -/
theorem prime_avoidance_upper (H:ℕ) (P:Finset ℕ) (hp:∀ q∈P,q.Prime)
    (hμ:0<primeReciprocalMean P):
    (primeReciprocalMean P)*(((Finset.Icc 1 H).filter (fun d=>∀ q∈P,¬q∣d)).card:ℝ)≤(H:ℝ)+2*(P.card:ℝ) := by
  classical
  let μ:=primeReciprocalMean P
  let E:=(Finset.Icc 1 H).filter (fun d=>∀ q∈P,¬q∣d)
  have hzero:∀ d∈E,primeHitCount P d=0:=by
    intro d hd
    unfold primeHitCount
    apply Finset.sum_eq_zero
    intro q hq
    simp [(Finset.mem_filter.mp hd).2 q hq]
  have h := primeHit_centered_variance H P hp
  have hs:∑ d∈E,(primeHitCount P d-μ)^2≤∑ d∈Finset.Icc 1 H,(primeHitCount P d-μ)^2:=by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun d hd hne=>sq_nonneg _)
  have he:(∑ d∈E,(primeHitCount P d-μ)^2)=(E.card:ℝ)*μ^2:=by
    calc
      _=∑ d∈E,μ^2:=by apply Finset.sum_congr rfl;intro d hd;rw [hzero d hd];ring
      _=_:=by simp
  rw [he] at hs
  have hh:=hs.trans h
  change (E.card:ℝ)*μ^2≤μ*(H+2*(P.card:ℝ)) at hh
  apply (mul_le_mul_iff_right₀ hμ).mp
  change μ*(μ*(E.card:ℝ))≤μ*(H+2*(P.card:ℝ))
  nlinarith only [hh]
#print axioms primeHit_first_lower
#print axioms primeHit_second_upper
#print axioms primeHit_centered_variance
#print axioms prime_avoidance_upper
end Erdos287
