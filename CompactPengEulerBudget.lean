import CompactPengScalePayments
import Mathlib.Tactic
namespace Erdos287.CompactPole

/-- The scalar error budget from Peng §4.3 at the improved
scale, with fixed logarithmic loss C. Adapted from the elementary
bounding strategy in EulerFactors/Threshold.lean. -/
theorem compact_peng_euler_scalar (k:ℕ) (v C:ℝ) (hk:26≤k)
    (hC:C≤(2:ℝ)^(k^6)) (hv:(2:ℝ)^(6*k^6)≤v) :
    (2:ℝ)^(k^6)*
      (((2:ℝ)^(2*k^6))⁻¹+
        (1+Real.log ((2:ℝ)^(2*k^6))+C)*v^(-(2/3:ℝ))+
        v^(-(1/3:ℝ))+v⁻¹)≤(1/10000000000:ℝ)/(k:ℝ)^(4*k) := by
  let D:ℝ:=(2:ℝ)^(k^6)
  have hv1:1≤v:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hv
  have hv0:0<v:=by linarith
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hD0:0<D:=by positivity
  have hD2:2≤D:=by
    have h:0<k^6:=by positivity
    exact (by norm_num:(2:ℝ)=2^1).le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hU:(2:ℝ)^(2*k^6)=D^2:=by dsimp [D];rw [←pow_mul];congr 1;omega
  have hlog2:Real.log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (by norm_num:0<(2:ℝ))]
  have linear (j:ℕ) (hj:3≤j):1+2*j≤2^j:=by
    induction j, hj using Nat.le_induction with
    | base=>norm_num
    | succ j hj ih=>rw [pow_succ];omega
  have hk6:3≤k^6:=by
    calc
      _≤2^6:=by norm_num
      _≤_:=Nat.pow_le_pow_left (by omega) _
  have hl:1+Real.log ((2:ℝ)^(2*k^6))≤D:=by
    rw [Real.log_pow]
    have h : (1:ℝ)+2*(k^6:ℕ)≤D:=by dsimp [D];exact_mod_cast linear (k^6) hk6
    push_cast at h
    push_cast
    nlinarith only [h,hlog2,mul_nonneg (show 0≤(k:ℝ)^6 by positivity) (show 0≤1-Real.log 2 by linarith)]
  have hroot:D^2≤v^(1/3:ℝ):=by
    calc
      _ = (2:ℝ)^(2*k^6):=hU.symm
      _ = (2:ℝ)^((2*k^6:ℕ):ℝ):=(Real.rpow_natCast _ _).symm
      _ = (2:ℝ)^((6*k^6:ℕ)*(1/3:ℝ)):=by congr 1;push_cast;ring
      _ = ((2:ℝ)^(6*k^6))^(1/3:ℝ):=Real.rpow_natCast_mul (by norm_num) _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hv (by norm_num)
  have hthird:v^(-(1/3:ℝ))≤(D^2)⁻¹:=by
    rw [Real.rpow_neg hv0.le]
    exact (inv_le_inv₀ (Real.rpow_pos_of_pos hv0 _) (pow_pos hD0 _)).2 hroot
  have htwo:v^(-(2/3:ℝ))=(v^(-(1/3:ℝ)))^2:=by
    rw [←Real.rpow_mul_natCast hv0.le]
    congr 1
    norm_num
  have hsecond:(1+Real.log ((2:ℝ)^(2*k^6))+C)*v^(-(2/3:ℝ))≤(D^2)⁻¹:=by
    rw [htwo]
    have hpow:=pow_le_pow_left₀ (Real.rpow_nonneg hv0.le _) hthird 2
    calc
      _ ≤ (2*D)*((D^2)⁻¹)^2:=mul_le_mul (by change C≤D at hC;linarith only [hl,hC]) hpow (by positivity) (by positivity)
      _ ≤ _ := by field_simp; nlinarith
  have hlast:v⁻¹≤(D^2)⁻¹:=by
    calc
      _ = v^(-(1:ℝ)):=(Real.rpow_neg_one v).symm
      _≤v^(-(1/3:ℝ)):=Real.rpow_le_rpow_of_exponent_le hv1 (by norm_num)
      _≤_:=hthird
  rw [hU] at hsecond
  have hsum:D*(((2:ℝ)^(2*k^6))⁻¹+(1+Real.log ((2:ℝ)^(2*k^6))+C)*v^(-(2/3:ℝ))+v^(-(1/3:ℝ))+v⁻¹)≤4/D:=by
    calc
      _≤D*(4*(D^2)⁻¹):=mul_le_mul_of_nonneg_left (by rw [hU];linarith only [hsecond,hthird,hlast]) hD0.le
      _ = _ := by field_simp
  apply hsum.trans
  have hN:40000000000*k^(4*k)≤2^(k^6):=by
    have hE:36+4*k*k≤k^6:=by
      have hK:k^2≤k^6:=Nat.pow_le_pow_right (by omega) (by omega)
      have hK':k^4≤k^6:=Nat.pow_le_pow_right (by omega) (by omega)
      have hk2 : 676≤k^2 := by nlinarith
      have hmul := Nat.mul_le_mul_right (k^2) hk2
      have hK4 : 676*k^2≤k^4:=by convert hmul using 1 <;> ring
      nlinarith [hK4, hK', hk2]
    calc
      _≤2^36*(2^k)^(4*k):=Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _=2^(36+4*k*k):=by rw [←pow_mul,←pow_add];congr 1;ring
      _≤_:=Nat.pow_le_pow_right (by norm_num) hE
  have hbudget:(40000000000:ℝ)*(k:ℝ)^(4*k)≤D:=by dsimp [D];exact_mod_cast hN
  apply (div_le_div_iff₀ hD0 (pow_pos hk0 _)).2
  nlinarith only [hbudget]

#print axioms compact_peng_euler_scalar
end Erdos287.CompactPole
