import CompactPengCompletionIndex
namespace Erdos287.CompactPole
noncomputable def compactBlockFactor (x U V Q F Y S d:ℝ) (J:ℕ) : ℝ :=
  3*(320000*(1+Real.log (2*Q))^3*(1+Real.log (4*V))^3+
     4*((J+1:ℕ):ℝ)^2*S*F*(U*V)^(5*d)*(1+Real.log (2*Y))^2+x^(-180:ℝ))

/-- The actual three-term classical block factor fits the same
spectral envelope at the smaller quarter-scale. -/
theorem compact_peng_block_factor (k:ℕ) (x U V C D Q F Y S d e:ℝ)
    (hk:26≤k)
    (hx:((2:ℝ)^(2^(1024*k^8):ℕ))^(1/4:ℝ)≤x)
    (hU:1≤U) (hV:1≤V) (hC:1≤C) (hD:1≤D) (hQ:1≤Q)
    (hF:1≤F) (hY:1≤Y) (hS:1≤S) (hd:0≤d)
    (he0:0≤e) (he1:e≤1)
    (hUX:U≤x^3) (hVX:V≤x^3) (hCX:C≤x^3) (hQX:Q≤x^3) (hYX:Y≤x^3)
    (hFX:F≤x^(1/(10:ℝ)^18)) :
    compactBlockFactor x U V Q F Y S d (compactRoundIndex (compactCompletionHeight e x V C D)) ≤
      S*x^(30*d+10/(10:ℝ)^18) := by
  let J:=compactRoundIndex (compactCompletionHeight e x V C D)
  let w:ℝ:=1/(10:ℝ)^18
  let T:=100*Real.log x
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  have hx1:1≤x:=by linarith only [compact_peng_inner_ge k x hk hx]
  have hv:=compact_peng_log_ge_thousand k x (by omega) hx
  have hv1:1≤Real.log x:=(one_le_pow₀ (by norm_num:1≤(2:ℝ))).trans hv
  have hT:100≤T:=by dsimp [T];linarith only [hv1]
  have hQ0:0≤1+Real.log (2*Q):=by linarith [Real.log_nonneg (show 1≤2*Q by linarith only [hQ])]
  have hV0:0≤1+Real.log (4*V):=by linarith [Real.log_nonneg (show 1≤4*V by linarith only [hV])]
  have hY0:0≤1+Real.log (2*Y):=by linarith [Real.log_nonneg (show 1≤2*Y by linarith only [hY])]
  have hq:=compact_peng_scaled_log k x Q 2 hk hx hQ hQX (by norm_num) (by norm_num)
  have hv4:=compact_peng_scaled_log k x V 4 hk hx hV hVX (by norm_num) (by norm_num)
  have hy:=compact_peng_scaled_log k x Y 2 hk hx hY hYX (by norm_num) (by norm_num)
  have hpoly (j:ℕ) (hj:j≤10^20):T^j≤x^w:=compact_peng_regular_polylog k j x hk hj hx
  have hzero:3*(320000*(1+Real.log (2*Q))^3*(1+Real.log (4*V))^3)≤x^w:=by
    have hnum:(960000:ℝ)≤T^3:=(by norm_num:(960000:ℝ)≤100^3).trans (pow_le_pow_left₀ (by norm_num) hT 3)
    calc
      _=960000*((1+Real.log (2*Q))^3*(1+Real.log (4*V))^3):=by ring
      _≤T^3*(T^3*T^3):=mul_le_mul hnum
        (mul_le_mul (pow_le_pow_left₀ hQ0 hq 3) (pow_le_pow_left₀ hV0 hv4 3) (by positivity) (by positivity)) (by positivity) (by positivity)
      _=T^9:=by ring
      _≤_:=hpoly 9 (by norm_num)
  have hlog:12*(1+Real.log (2*Y))^2≤x^w:=by
    calc
      _≤T*T^2:=mul_le_mul (by linarith only [hT]) (pow_le_pow_left₀ hY0 hy 2) (by positivity) (by linarith only [hT])
      _=T^3:=by ring
      _≤_:=hpoly 3 (by norm_num)
  have hN:((J+1:ℕ):ℝ)≤x^w:=compact_peng_completion_index k x e V C D hk hx he0 he1 hV hC hD hVX hCX
  have hN2:((J+1:ℕ):ℝ)^2≤x^(2*w):=by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hN 2).trans_eq
    rw [←Real.rpow_mul_natCast hx0.le]
    congr 1
    ring
  have hUV:U*V≤x^6:=by
    convert mul_le_mul hUX hVX (by linarith only [hV]:0≤V) (pow_nonneg hx0.le 3) using 1 <;> ring
  have hL:(U*V)^(5*d)≤x^(30*d):=by
    have hUV0:0≤U*V:=by positivity
    apply (Real.rpow_le_rpow hUV0 hUV (by positivity)).trans_eq
    rw [←Real.rpow_natCast x 6,←Real.rpow_mul hx0.le]
    congr 1
    ring
  have hspec:12*((J+1:ℕ):ℝ)^2*F*(U*V)^(5*d)*(1+Real.log (2*Y))^2≤x^(30*d+4*w):=by
    calc
      _=((J+1:ℕ):ℝ)^2*F*(U*V)^(5*d)*(12*(1+Real.log (2*Y))^2):=by ring
      _≤x^(2*w)*x^w*x^(30*d)*x^w:=by gcongr
      _=_:=by rw [←Real.rpow_add hx0,←Real.rpow_add hx0,←Real.rpow_add hx0];congr 1;ring
  have h3:(3:ℝ)≤x^w:=(by linarith only [hT]:3≤T).trans (by simpa only [pow_one] using hpoly 1 (by norm_num))
  have htail:3*x^(-180:ℝ)≤x^w:=(mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)) (by norm_num:(0:ℝ)≤3)).trans (by simpa only [mul_one] using h3)
  have hw:0≤w:=by positivity
  have hscale:x^w≤x^(30*d+4*w):=Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hd,hw])
  have hscale':x^w≤S*x^(30*d+4*w):=hscale.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hS (Real.rpow_nonneg hx0.le (30*d+4*w)))
  have hsum:=add_le_add (add_le_add hzero (mul_le_mul_of_nonneg_left hspec (by linarith only [hS]))) htail
  change compactBlockFactor x U V Q F Y S d J≤_
  calc
    _≤x^w+S*x^(30*d+4*w)+x^w:=by unfold compactBlockFactor;convert hsum using 1 <;> ring
    _≤3*S*x^(30*d+4*w):=by linarith only [hscale']
    _≤S*x^(30*d+5*w):=by
      have h:=mul_le_mul_of_nonneg_right h3 (mul_nonneg (by linarith only [hS]) (Real.rpow_nonneg hx0.le (30*d+4*w)))
      have he:x^(30*d+5*w)=x^w*x^(30*d+4*w):=by rw [←Real.rpow_add hx0];congr 1;ring
      rw [he]
      convert h using 1 <;> ring
    _≤_:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by dsimp [w];norm_num)) (by linarith only [hS])
#print axioms compact_peng_block_factor
end Erdos287.CompactPole
