import PrimeIntervalPool
open Filter
open scoped Topology
namespace Erdos287

/-- The generous fixed exponent 4t absorbs both factorial and
constant losses in the prime-subset pigeonhole count. -/
theorem eventually_prime_pool_collision_count (t:ℕ) (ht:0<t) :
    ∀ᶠ k:ℕ in atTop,∀ M B H:ℕ,M<2^(B+1)→B<t*(k+1)→2^k≤H→
      M<(halfPrimePool H).card.choose (4*t) := by
  let d:=4*t
  have hd:0<d:=by dsimp [d];positivity
  have hpow:Tendsto (fun k:ℕ=>(2:ℝ)^(k:ℕ)) atTop atTop:=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hhalf:=eventually_halfPrimePool_large
  obtain ⟨H0,hH0⟩:=eventually_atTop.mp hhalf
  have hscale:∀ᶠ k:ℕ in atTop,H0≤2^k:=by
    have h:=hpow.eventually_ge_atTop (H0:ℝ)
    filter_upwards [h] with k hk
    exact_mod_cast hk
  have hbig:=hpow.eventually_gt_atTop ((4:ℝ)^d * (d.factorial:ℝ) * 2^t + (2*d:ℝ)^2 + 1)
  filter_upwards [hscale,hbig,eventually_gt_atTop (2:ℕ)] with k hsk hbk hk0
  intro M B H hM hB hk
  let n:ℕ:=(halfPrimePool H).card
  have hn:(H:ℝ)^(1/2:ℝ)≤n:=hH0 H (hsk.trans hk)
  have hH:(2:ℝ)^k≤H:=by exact_mod_cast hk
  have hroot:0≤(H:ℝ)^(1/2:ℝ):=by positivity
  have hHpos:0<(H:ℝ):=lt_of_lt_of_le (by positivity : 0<(2:ℝ)^k) hH
  have hsq:(H:ℝ)^(1/2:ℝ)*(H:ℝ)^(1/2:ℝ)=H:=by rw [←Real.rpow_add hHpos];norm_num
  have hn0:(0:ℝ)≤n:=by positivity
  have hnd:2*d≤n:=by
    by_contra! hh
    have hnr:(n:ℝ)<2*d:=by exact_mod_cast hh
    have hs:((H:ℝ)^(1/2:ℝ))^2≤(n:ℝ)^2:=pow_le_pow_left₀ hroot hn 2
    have hsq':((H:ℝ)^(1/2:ℝ))^(2:ℕ)=H:=by rw [pow_two,hsq]
    rw [hsq'] at hs
    have hnd2:(n:ℝ)^2<(2*d:ℝ)^2:=pow_lt_pow_left₀ hnr hn0 (by decide)
    nlinarith [show 0≤(4:ℝ)^d*(d.factorial:ℝ)*2^t by positivity]
  have hchoose:((n+1-d:ℕ):ℝ)^d/(d.factorial:ℝ)≤n.choose d:=Nat.pow_le_choose d n
  have hhalfN:(n:ℝ)/2≤(n+1-d:ℕ):=by
    have hdn:d≤n+1:=by omega
    rw [Nat.cast_sub hdn]
    push_cast
    have hnd':(2:ℝ)*d≤n:=by exact_mod_cast hnd
    nlinarith [show 0≤(4:ℝ)^d*(d.factorial:ℝ)*2^t by positivity]
  have hlow:(n:ℝ)^d/2^d/(d.factorial:ℝ)≤n.choose d:=by
    have h:=pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)/2) hhalfN d
    rw [div_pow] at h
    exact (div_le_div_of_nonneg_right h (by positivity)).trans hchoose
  have hnn:((H:ℝ)^(1/2:ℝ))^d≤(n:ℝ)^d:=pow_le_pow_left₀ hroot hn _
  have hpower:((H:ℝ)^(1/2:ℝ))^d=(H:ℝ)^(2*t):=by
    rw [←Real.rpow_natCast,←Real.rpow_mul hHpos.le]
    rw [←Real.rpow_natCast]
    congr 1
    dsimp [d]
    push_cast
    ring
  rw [hpower] at hnn
  have hM':(M:ℝ)<(2:ℝ)^(t*(k+1):ℕ):=by
    exact_mod_cast hM.trans_le (Nat.pow_le_pow_right (by decide) (by omega : B+1≤t*(k+1)))
  have hHpow:((2:ℝ)^k)^(2*t)≤(H:ℝ)^(2*t):=pow_le_pow_left₀ (by positivity) hH _
  have hscale2: (2:ℝ)^(t*(k+1):ℕ)*((2:ℝ)^d*(d.factorial:ℝ)) < ((2:ℝ)^k)^(2*t):=by
    have hconst:(2:ℝ)^d*(d.factorial:ℝ)*2^t<(2:ℝ)^k:=by
      have h2:(2:ℝ)^d≤4^d:=pow_le_pow_left₀ (by norm_num) (by norm_num) _
      nlinarith [mul_le_mul_of_nonneg_right h2 (show 0≤(d.factorial:ℝ)*2^t by positivity)]
    have hkf: (2:ℝ)^k≤((2:ℝ)^k)^t:=by
      have h1:1≤(2:ℝ)^k:=one_le_pow₀ (by norm_num)
      simpa only [pow_one] using (pow_le_pow_right₀ h1 ht)
    have hh:=hconst.trans_le hkf
    rw [show t*(k+1)=k*t+t by ring,pow_add,pow_mul,show 2*t=t+t by ring,pow_add]
    nlinarith [mul_lt_mul_of_pos_left hh (show 0<((2:ℝ)^k)^t by positivity)]
  have hMsmall:(M:ℝ)<(n:ℝ)^d/2^d/(d.factorial:ℝ):=by
    apply (lt_div_iff₀ (by positivity)).mpr
    apply (lt_div_iff₀ (by positivity)).mpr
    have h:= (mul_lt_mul_of_pos_right hM' (show 0<(2:ℝ)^d*(d.factorial:ℝ) by positivity)).trans hscale2
    nlinarith [h.trans_le (hHpow.trans hnn)]
  exact_mod_cast (hMsmall.trans_le hlow)
#print axioms eventually_prime_pool_collision_count
end Erdos287
