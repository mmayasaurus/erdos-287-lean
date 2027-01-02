import CompactPengActualJointReady
import CompactPengBadPrimeBudget
namespace Erdos287.CompactPole
noncomputable section
set_option maxHeartbeats 1500000
/-- At the reduced scale, the smallness conditions used in the actual joint
Euler estimates follow from the existing global budget, not separate hypotheses. -/
theorem compact_peng_joint_small_at_scale {k n D : ℕ} (hk:26≤k) (hnk:n≤k)
    (hD:0<D) (hDb:D≤2^(k^10)) {N:ℝ} (hv:4096≤Real.log N)
    (hscale:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤N) :
    100*(n:ℝ)*(Real.log N)^(-(2/3:ℝ))≤1 ∧
    16*(n:ℝ)*(2*Real.log (((2:ℕ)^(2*k^6):ℕ):ℝ)+Real.log D)*(Real.log N)^(-(2/3:ℝ))≤1 ∧
    10000*(k:ℝ)^2*((((2:ℕ)^(2*k^6):ℕ):ℝ)⁻¹+
      (1+Real.log (((2:ℕ)^(2*k^6):ℕ):ℝ)+Real.log D)*(Real.log N)^(-(2/3:ℝ))+
      (Real.log N)^(-(1/3:ℝ)))≤1/4 := by
  let U : ℝ := (2:ℝ)^(2*k^6)
  let v:=Real.log N
  let E : ℝ := U⁻¹+(1+Real.log U+Real.log D)*v^(-(2/3:ℝ))+v^(-(1/3:ℝ))
  have hU : 1≤U:=by unfold U; exact one_le_pow₀ (by norm_num)
  have hD1: (1:ℝ)≤D:=by exact_mod_cast (show 1≤D by omega)
  have hlU:=Real.log_nonneg hU
  have hlD:=Real.log_nonneg hD1
  have hv0:0<v:=by dsimp [v];linarith
  have hE:0≤E:=by unfold E; positivity
  have hB := compact_peng_euler_bad_prime_at_scale k N (D:ℝ) hk (by exact_mod_cast hD) (by exact_mod_cast hDb) hscale
  change (2:ℝ)^(k^6)*(E+v⁻¹)≤(1/10000000000:ℝ)/(k:ℝ)^(4*k) at hB
  have hk1:(1:ℝ)≤k:=by exact_mod_cast (show 1≤k by omega)
  have hnum: (1/10000000000:ℝ)/(k:ℝ)^(4*k)≤1/10000000000 := div_le_self (by norm_num) (one_le_pow₀ hk1)
  have hBE:(2:ℝ)^(k^6)*E≤1/10000000000:=by
    apply le_trans _ (hB.trans hnum)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hpN:10000*k^2≤2^(k^6):=by
    have hk3:10000≤k^3:=(by norm_num : 10000≤26^3).trans (Nat.pow_le_pow_left hk _)
    calc
      _≤k^3*k^2:=Nat.mul_le_mul_right _ hk3
      _=k^5:=by ring
      _≤k^6:=Nat.pow_le_pow_right (by omega) (by decide)
      _≤2^(k^6):=Nat.lt_two_pow_self.le
  have hp:(10000:ℝ)*(k:ℝ)^2≤(2:ℝ)^(k^6):=by exact_mod_cast hpN
  have hnR:(n:ℝ)≤k:=by exact_mod_cast hnk
  have hkR:(26:ℝ)≤k:=by exact_mod_cast hk
  have hpZ:100*(n:ℝ)≤(2:ℝ)^(k^6):=by
    apply le_trans _ hp
    nlinarith [mul_nonneg (show 0≤(k:ℝ)-1 by linarith) (show 0≤(k:ℝ) by positivity)]
  have hpP:32*(n:ℝ)≤(2:ℝ)^(k^6):=by linarith [hpZ]
  have hterm: v^(-(2/3:ℝ))≤E:=by
    unfold E
    have ht : v^(-(2/3:ℝ))≤(1+Real.log U+Real.log D)*v^(-(2/3:ℝ)):=by nlinarith [mul_nonneg (show 0≤Real.log U+Real.log D by linarith) (show 0≤v^(-(2/3:ℝ)) by positivity)]
    linarith [show 0≤U⁻¹ by positivity, show 0≤v^(-(1/3:ℝ)) by positivity]
  have htermP:(2*Real.log U+Real.log D)*v^(-(2/3:ℝ))≤2*E:=by
    unfold E
    have ht: (2*Real.log U+Real.log D)*v^(-(2/3:ℝ))≤2*((1+Real.log U+Real.log D)*v^(-(2/3:ℝ))):=by nlinarith [mul_nonneg (show 0≤2+Real.log D by linarith) (show 0≤v^(-(2/3:ℝ)) by positivity)]
    linarith [show 0≤U⁻¹ by positivity, show 0≤v^(-(1/3:ℝ)) by positivity]
  have h1:100*(n:ℝ)*v^(-(2/3:ℝ))≤1:=by
    apply le_trans (mul_le_mul hpZ hterm (by positivity) (by positivity))
    linarith [hBE]
  have h2:16*(n:ℝ)*(2*Real.log U+Real.log D)*v^(-(2/3:ℝ))≤1:=by
    calc
      _=16*(n:ℝ)*((2*Real.log U+Real.log D)*v^(-(2/3:ℝ))):=by ring
      _≤16*(n:ℝ)*(2*E):=mul_le_mul_of_nonneg_left htermP (by positivity)
      _=32*(n:ℝ)*E:=by ring
      _≤(2:ℝ)^(k^6)*E:=mul_le_mul_of_nonneg_right hpP hE
      _≤1:=by linarith [hBE]
  have h3:10000*(k:ℝ)^2*E≤1/4:=by
    have hh:= (mul_le_mul_of_nonneg_right hp hE).trans hBE
    linarith
  simpa [U,v,E,Nat.cast_pow,Nat.cast_ofNat] using And.intro h1 (And.intro h2 h3)
#print axioms compact_peng_joint_small_at_scale
end
end Erdos287.CompactPole
