import CompactPengMarkedFinsupp
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set
set_option maxHeartbeats 1000000

/-- In the small-joint setting the actual coefficient mass pays the
two progression errors, at the reduced scale and without a mass assumption. -/
theorem compact_capped_prime_error_payment (n D:ℕ) (u:ℝ→ℝ) (a h δ N T₁ T₂ E:ℝ) (W y:ℕ)
    (hk:10^6≤n+2) (hD:0<D) (hDb:D≤2^((n+2)^10))
    (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (hN:1<N) (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(n+2:ℝ)*h≤1)
    (hu:Antitone u) (h0:∀ x,0≤u x) (h1:∀ x,u x≤1) (hs:∀ x≤0,u x=1) (he:∀ x≥1,u x=0) (hc:Continuous u)
    (hδ:δ+2*a≤1/1000)
    (hT₁:1≤T₁) (hTx₁:T₁≤N^(1001/1000:ℝ)) (hT₂:1≤T₂) (hTx₂:T₂≤N^(1001/1000:ℝ))
    (hE:E≤((10000000000000:ℝ)*T₁^(31/32:ℝ)*(1+Real.log T₁)^2+
          (10000000000000:ℝ)*T₂^(31/32:ℝ)*(1+Real.log T₂)^2)*
      (∑ d∈(compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he).support,
      |compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he d|)^2):
    E≤N^(976/1000:ℝ):=by
  let k:=n+2
  let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he
  let A:=∑ d∈lam.support,|lam d|
  have hA: A≤N^(1/1000:ℝ)*(1+Real.log N)^(k-1):=by
    unfold A lam
    simpa [k,show n+2-1=n+1 by omega] using compact_capped_finsupp_mass n u a h δ N W y ha ha' hh hcap hN hu h0 h1 hs he hc hδ
  have hA0:0≤A:=Finset.sum_nonneg (fun d _=>abs_nonneg _)
  have hA':A^2≤N^(3/1000:ℝ):=compact_peng_small_joint_coeff_mass k N A (by omega) hscale hA0 hA
  have hP₁:=compact_peng_prime_progression_payment k D N T₁ hk hD hDb hscale hT₁ hTx₁
  have hP₂:=compact_peng_prime_progression_payment k D N T₂ hk hD hDb hscale hT₂ hTx₂
  have htwo:(2:ℝ)≤N^(1/1000:ℝ):=
    (by norm_num:(2:ℝ)≤40000000000000).trans
      (compact_peng_actual_arithmetic_scales k D N hk hD hDb hscale).2.2
  have hsum:(10000000000000:ℝ)*T₁^(31/32:ℝ)*(1+Real.log T₁)^2+
       (10000000000000:ℝ)*T₂^(31/32:ℝ)*(1+Real.log T₂)^2≤N^(973/1000:ℝ):=by
    calc
      _≤2*N^(972/1000:ℝ):=by linarith only [hP₁,hP₂]
      _≤N^(1/1000:ℝ)*N^(972/1000:ℝ):=mul_le_mul_of_nonneg_right htwo (by positivity)
      _=_:=by rw [←Real.rpow_add (by linarith:0<N)];norm_num
  apply hE.trans
  change _*A^2≤_
  calc
    _≤N^(973/1000:ℝ)*N^(3/1000:ℝ):=mul_le_mul hsum hA' (sq_nonneg _) (by positivity)
    _=_:=by rw [←Real.rpow_add (by linarith:0<N)];norm_num
#print axioms compact_capped_prime_error_payment
end
end Erdos287.CompactPole
