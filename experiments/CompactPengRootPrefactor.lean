import CompactPengRootDecay
namespace Erdos287.CompactPole
noncomputable def compactRootPrefactor (k:ℕ) (D W v:ℝ) : ℝ :=
  (400000000000:ℝ)*D*W*(k:ℝ)^(4*k)*v^(k+1)*(100*v)^(4*10^18:ℕ)

/-- Actual root prefactor, adapted from Peng's RootBudget.lean
with the template/pre-sieve parameters explicit. -/
theorem compact_peng_root_prefactor_log (k:ℕ) (D W x:ℝ)
    (hk:10^6≤k) (hD:1≤D) (hW:1≤W) (hDb:D≤(2:ℝ)^(k^10))
    (hWb:W≤D*(4:ℝ)^(2^(2*k^6):ℕ))
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x) :
    Real.log (compactRootPrefactor k D W (Real.log x))≤(Real.log x)^(1/1000:ℝ) := by
  let v:=Real.log x
  let C:=Real.log ((10:ℝ)^100*D*W*k)
  let L:=Real.log (2+v)
  have hvbig:=compact_peng_log_ge_thousand k x (by omega) hx
  have hv:1≤v:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hvbig
  have hv0:0<v:=by linarith only [hv]
  have hD0:0<D:=by linarith
  have hW0:0<W:=by linarith
  have hk0:0<(k:ℝ):=by exact_mod_cast (show 0<k by omega)
  have hk1:1≤(k:ℝ):=by exact_mod_cast (show 1≤k by omega)
  have hCeq:C=100*Real.log 10+Real.log D+Real.log W+Real.log k:=by
    dsimp [C]
    rw [Real.log_mul (by positivity) hk0.ne',Real.log_mul (by positivity) hW0.ne',Real.log_mul (by positivity) hD0.ne',Real.log_pow]
    norm_num
  have hDl:=Real.log_nonneg hD
  have hWl:=Real.log_nonneg hW
  have hkl:=Real.log_nonneg hk1
  have h10:=Real.log_nonneg (by norm_num:1≤(10:ℝ))
  have hC0:0≤C:=by rw [hCeq];positivity
  have hL0:0≤L:=Real.log_nonneg (by linarith only [hv])
  have hconst:Real.log (400000000000:ℝ)+Real.log D+Real.log W≤C:=by
    have h:=Real.log_le_log (by norm_num:0<(400000000000:ℝ)) (by norm_num:(400000000000:ℝ)≤10^100)
    rw [Real.log_pow] at h
    norm_num at h
    rw [hCeq]
    linarith
  have hkC:Real.log k≤C:=by rw [hCeq];linarith
  have h100C:Real.log (100:ℝ)≤C:=by
    rw [show (100:ℝ)=10^2 by norm_num,Real.log_pow,hCeq]
    norm_num
    linarith
  have hvL:Real.log v≤L:=Real.log_le_log hv0 (by linarith only [hv])
  have hprod:Real.log (100*v)≤C+L:=by
    rw [Real.log_mul (by norm_num:(100:ℝ)≠0) hv0.ne']
    exact add_le_add h100C hvL
  have hlogQ:Real.log (compactRootPrefactor k D W v)=
    Real.log (400000000000:ℝ)+Real.log D+Real.log W+
    (4*k:ℕ)*Real.log k+(k+1:ℕ)*Real.log v+(4*10^18:ℕ)*Real.log (100*v):=by
    unfold compactRootPrefactor
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow]
  have hK:k≤k^8:=by simpa using Nat.pow_le_pow_right (by omega:0<k) (by norm_num:1≤8)
  have hB:10^18≤k^8:=(by norm_num:10^18≤1000000^8).trans (Nat.pow_le_pow_left hk 8)
  have hp:1+4*k+4*10^18≤2^(k^8+4):=by
    calc
      _≤16*(k^8+1):=by omega
      _≤16*2^(k^8):=Nat.mul_le_mul_left _ (Nat.succ_le_of_lt Nat.lt_two_pow_self)
      _=_:=by rw [show 16=2^4 by norm_num,←pow_add];congr 1;omega
  have hp1:((1+4*k+4*10^18:ℕ):ℝ)≤(2:ℝ)^(k^8+4):=by exact_mod_cast hp
  have hp2:((k+1+4*10^18:ℕ):ℝ)≤(2:ℝ)^(k^8+4):=by
    apply le_trans _ hp1
    exact_mod_cast (by omega:k+1+4*10^18≤1+4*k+4*10^18)
  have hm1:=mul_le_mul_of_nonneg_left hkC (by positivity:0≤((4*k:ℕ):ℝ))
  have hm2:=mul_le_mul_of_nonneg_left hvL (by positivity:0≤((k+1:ℕ):ℝ))
  have hm3:=mul_le_mul_of_nonneg_left hprod (by positivity:0≤((4*10^18:ℕ):ℝ))
  have hmC:=mul_le_mul_of_nonneg_right hp1 hC0
  have hmL:=mul_le_mul_of_nonneg_right hp2 hL0
  have hbudget:Real.log (compactRootPrefactor k D W v)≤(2:ℝ)^(k^8+4)*(C+L):=by
    rw [hlogQ]
    push_cast at hm1 hm2 hm3 hmC hmL ⊢
    nlinarith only [hconst,hm1,hm2,hm3,hmC,hmL]
  have hC:=compact_peng_presieve_log k D W (by omega) hD0 hW0 hDb hWb
  have hscale:=compact_peng_scale_from_M k C 0 x (by omega) hC (by positivity) hx
  exact hbudget.trans (by simpa [L,v] using hscale)

#print axioms compact_peng_root_prefactor_log
end Erdos287.CompactPole
