import CarryFirstFractionalCut
import HarmonicMassBracket
open scoped BigOperators
namespace Erdos287

/-- Scaling a consecutive cofactor reserve by K divides its
reciprocal capacity by K. The endpoint correction is ≤ K/a in
unscaled cofactor units. -/
theorem multiple_reserve_capacity (a b K:ℕ) (ha:0<a) (hK:0<K)
    (hco:(a+K-1)/K≤b/K):
    let J:=Finset.Icc ((a+K-1)/K) (b/K)
    (K:ℝ)*(∑ j∈J,((K*j:ℕ):ℝ)⁻¹)≤
      Real.log (b:ℝ)-Real.log (a:ℝ)+(K:ℝ)/a:=by
  dsimp only
  let A:ℕ:=(a+K-1)/K
  let B:ℕ:=b/K
  have hA:0<A:=by
    dsimp [A]
    apply Nat.div_pos _ hK
    omega
  have hAB:A≤B:=hco
  have hB:0<B:=hA.trans_le hAB
  have h1:a≤K*A:=by
    have h:=Nat.mod_add_div (a+K-1) K
    have hr:=Nat.mod_lt (a+K-1) hK
    change a≤K*((a+K-1)/K)
    omega
  have h2:K*B≤b:=by dsimp [B];exact Nat.mul_div_le b K
  have hKR:(0:ℝ)<K:=by exact_mod_cast hK
  have hAR:(0:ℝ)<A:=by exact_mod_cast hA
  have hBR:(0:ℝ)<B:=by exact_mod_cast hB
  have haR:(0:ℝ)<a:=by exact_mod_cast ha
  have hbR:(0:ℝ)<b:=by exact_mod_cast (show 0<b by nlinarith)
  have hsum:(K:ℝ)*(∑ j∈Finset.Icc A B,((K*j:ℕ):ℝ)⁻¹)=∑ j∈Finset.Icc A B,(j:ℝ)⁻¹:=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjp:(0:ℝ)<j:=by exact_mod_cast hA.trans_le (Finset.mem_Icc.mp hj).1
    push_cast
    field_simp
  have hlog1:Real.log (a:ℝ)≤Real.log K+Real.log A:=by
    rw [←Real.log_mul hKR.ne' hAR.ne']
    exact (Real.log_le_log_iff haR (mul_pos hKR hAR)).mpr (by exact_mod_cast h1)
  have hlog2:Real.log K+Real.log B≤Real.log (b:ℝ):=by
    rw [←Real.log_mul hKR.ne' hBR.ne']
    exact (Real.log_le_log_iff (mul_pos hKR hBR) hbR).mpr (by exact_mod_cast h2)
  have hdiv:(A:ℝ)⁻¹≤(K:ℝ)/a:=by
    rw [←one_div]
    apply (div_le_div_iff₀ hAR haR).mpr
    simpa [mul_comm] using (show (a:ℝ)≤(K:ℝ)*(A:ℝ) by exact_mod_cast h1)
  change (K:ℝ)*(∑ j∈Finset.Icc A B,((K*j:ℕ):ℝ)⁻¹)≤_
  rw [hsum]
  have hbnd:=full_interval_log_upper A B hA hAB
  linarith

/-- A positive residual on the 1/K grid below 2/K necessarily
equals one grid unit, rather than an approximate unit. -/
theorem positive_one_grid_unit (T:ℚ) (K:ℕ) (hK:0<K)
    (hgrid:T.den∣K) (hpos:0<T) (hupper:T<2/K):T=1/K:=by
  obtain ⟨q,hq⟩:=hgrid
  have hKq:(K:ℚ)>0:=by exact_mod_cast hK
  have hq':0<q:=by
    by_contra! h
    have he:q=0:=by omega
    rw [he,mul_zero] at hq
    omega
  let z:ℤ:=T.num*q
  have hz:T=(z:ℚ)/K:=by
    calc
      T=(T.num:ℚ)/T.den:=(Rat.num_div_den T).symm
      _=(z:ℚ)/K:=by
        dsimp [z]
        rw [hq]
        push_cast
        have hden:(T.den:ℚ)≠0:=by exact_mod_cast T.den_ne_zero
        have hq0:(q:ℚ)≠0:=by exact_mod_cast hq'.ne'
        field_simp
  have hzp:(0:ℚ)<z:=by
    rw [hz] at hpos
    exact (lt_div_iff₀ hKq).mp (by simpa using hpos) |> fun h=>by simpa using h
  have hzu:(z:ℚ)<2:=by
    rw [hz] at hupper
    exact (div_lt_div_iff_of_pos_right hKq).mp hupper
  have hz1:z=1:=by
    have h1:(0:ℤ)<z:=by exact_mod_cast hzp
    have h2:z<2:=by exact_mod_cast hzu
    omega
  rw [hz,hz1]
  norm_num
#print axioms multiple_reserve_capacity
#print axioms positive_one_grid_unit
end Erdos287
