import CompactPengSmallJointPayment
namespace Erdos287.CompactPole
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

/-- At reduced scale, the actual affine form has a much sharper
logarithm budget than the coarse x^1.001 endpoint used for progressions.
This reuses the common scale arithmetic rather than the old M0 bound. -/
theorem compact_peng_affine_log_sandwich (k D a R:ℕ) (x:ℝ)
    (hk:10^6≤k) (hD:0<D) (hDb:D≤2^(k^10))
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (ha:0<a) (haD:a≤D) (hxR:x≤R) (hR:(R:ℝ)≤40*x) :
    Real.log x≤Real.log (a*R+1:ℕ) ∧
      Real.log (a*R+1:ℕ)≤(1+1/100000000:ℝ)*Real.log x := by
  let W:ℝ:=compactPreSieveModulus (2^(2*k^6)) D
  let v:=Real.log x
  let C:=Real.log ((10:ℝ)^100*D*W*k)
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hx1:1≤x:=by linarith only [compact_peng_inner_ge k x (by omega) hx]
  have hD0:0<(D:ℝ):=by exact_mod_cast hD
  have hD1:1≤(D:ℝ):=by exact_mod_cast (show 1≤D by omega)
  have hW1:1≤W:=by dsimp [W];exact_mod_cast (show 1≤compactPreSieveModulus (2^(2*k^6)) D from compact_preSieve_pos _ _)
  have hW0:0<W:=by linarith only [hW1]
  have hDb' : (D:ℝ)≤(2:ℝ)^(k^10):=by exact_mod_cast hDb
  have hWb : W≤(D:ℝ)*(4:ℝ)^(2^(2*k^6):ℕ):=by dsimp [W];exact_mod_cast compact_preSieve_le (2^(2*k^6)) D hD
  have hk1:1≤(k:ℝ):=by exact_mod_cast (show 1≤k by omega)
  have hC:=compact_peng_presieve_log k (D:ℝ) W (by omega) hD0 hW0 hDb' hWb
  have hc0:0≤C:=Real.log_nonneg
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hD1) hW1) hk1)
  have hvbig:=compact_peng_log_ge_thousand k x (by omega) hx
  have hv:1≤v:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hvbig
  have hv0:0<v:=by linarith only [hv]
  have hs:=compact_peng_scale_from_M k C 0 x (by omega) hC (by positivity) hx
  have hlog:0≤Real.log (2+v):=Real.log_nonneg (by linarith only [hv])
  have hcoef:1≤(2:ℝ)^(k^8+4):=one_le_pow₀ (by norm_num)
  have hc:C≤v^(1/1000:ℝ):=by
    calc
      _≤C+0+Real.log (2+v):=by linarith only [hlog]
      _≤(2:ℝ)^(k^8+4)*(C+0+Real.log (2+v)):=
        le_mul_of_one_le_left (by linarith only [hc0,hlog]) hcoef
      _≤_:=hs
  have hroot:(10:ℝ)^8≤v^(999/1000:ℝ):=by
    have h:=Real.rpow_le_rpow (by positivity : 0≤(2:ℝ)^1000) hvbig (by norm_num:0≤(999/1000:ℝ))
    rw [←Real.rpow_natCast (2:ℝ) 1000,←Real.rpow_mul (by norm_num:0≤(2:ℝ))] at h
    norm_num only [Nat.cast_ofNat] at h
    have hbig:(2:ℝ)^999≤v^(999/1000:ℝ):=by norm_num at h ⊢;exact h
    exact (by norm_num:(10:ℝ)^8≤2^999).trans hbig
  have hm:=mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg hv0.le (1/1000:ℝ))
  rw [←Real.rpow_add hv0,show (999/1000:ℝ)+1/1000=1 by norm_num,Real.rpow_one] at hm
  have hlogC:Real.log (41*(D:ℝ))≤C:=by
    apply Real.log_le_log (by positivity)
    calc
      _≤(10:ℝ)^100*D:=mul_le_mul_of_nonneg_right (by norm_num) hD0.le
      _≤_:=((le_mul_of_one_le_right (by positivity) hW1).trans (le_mul_of_one_le_right (by positivity) hk1))
  have ha1:1≤(a:ℝ):=by exact_mod_cast (show 1≤a by omega)
  have haD':(a:ℝ)≤D:=by exact_mod_cast haD
  have hT:x≤(a*R+1:ℕ):=by
    push_cast
    nlinarith only [hxR,ha1,mul_nonneg (by linarith only [ha1]:0≤(a:ℝ)-1) (Nat.cast_nonneg R)]
  have hT':((a*R+1:ℕ):ℝ)≤41*D*x:=by
    push_cast
    nlinarith only [mul_le_mul haD' hR (Nat.cast_nonneg R) (by positivity:0≤(D:ℝ)),mul_le_mul hD1 hx1 (by norm_num) (by positivity:0≤(D:ℝ))]
  refine ⟨Real.log_le_log hx0 hT,?_⟩
  have ht:=Real.log_le_log (lt_of_lt_of_le hx0 hT) hT'
  rw [Real.log_mul (by positivity) hx0.ne'] at ht
  change _≤(1+1/100000000:ℝ)*v
  linarith only [ht,hlogC,hc,hm]

/-- Uniform conversion from the normalized logarithmic moment to the
unweighted moment, with Peng's published tolerances. -/
theorem compact_peng_moment_sandwich (a v X I H S:ℝ)
    (ha:0<a) (hv:0<v) (hX:0<X) (hI:0<I)
    (herr:|a*H-X*I|≤(2/1000000:ℝ)*X*I)
    (hlogs:v*S≤H ∧ H≤(1+1/100000000:ℝ)*v*S) :
    let Z:=X*I/(a*v)
    0<Z∧(1-1/100000:ℝ)*Z≤S∧S≤(1+1/100000:ℝ)*Z := by
  dsimp only
  let Z:=X*I/(a*v)
  have hb:0<a*v:=mul_pos ha hv
  have hZ:0<Z:=by dsimp [Z];positivity
  have heq:(a*v)*Z=X*I:=by dsimp [Z];field_simp [hb.ne']
  have he:=abs_le.mp herr
  have hl:=mul_le_mul_of_nonneg_left hlogs.1 ha.le
  have hu:=mul_le_mul_of_nonneg_left hlogs.2 ha.le
  have hxI:0<X*I:=mul_pos hX hI
  refine ⟨hZ,?_,?_⟩
  · change (1-1/100000:ℝ)*Z≤S
    apply (mul_le_mul_iff_right₀ hb).mp
    nlinarith only [he.1,heq,hu,hxI]
  · change S≤(1+1/100000:ℝ)*Z
    apply (mul_le_mul_iff_right₀ hb).mp
    nlinarith only [he.2,heq,hl,hxI]
#print axioms compact_peng_affine_log_sandwich
#print axioms compact_peng_moment_sandwich
end Erdos287.CompactPole
