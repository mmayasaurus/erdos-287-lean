import PrimeHoleUniformDensity
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000
/-- Uniform omission bound for a variable column band W between
n^5 and any prescribed polynomial in n. The extra log condition
can be discharged uniformly on every fixed polynomial range. -/
theorem eventual_variable_prime_hole_density (D:ℕ) (hD:0<D):
    ∀ᶠ n:ℕ in atTop,∀ W Q:ℕ,n^5≤W→2*W≤Q→
      Real.log (2*(Q:ℝ))≤n→ Real.log (2*(W:ℝ))^3≤n→
      ∀ J:Finset ℕ,(∀ q∈J,q.Prime∧W<q∧q≤2*W∧q.Coprime Q)→
      (∀ X⊆J,X.Nonempty→(∑ q∈X,(q:ZMod Q)⁻¹)≠0)→
      (J.card:ℝ)≤(W:ℝ)/(D*Real.log (2*(W:ℝ))) := by
  filter_upwards [eventually_ge_atTop (10000000*(D+1)^3:ℕ)] with n hn
  intro W Q hW hQ hlog hlogcube J hJ hzero
  have hnR:(10000000:ℝ)*(D+1)^3≤n:=by exact_mod_cast hn
  have hD0:0<(D:ℝ):=by exact_mod_cast hD
  have hn0:0<(n:ℝ):=lt_of_lt_of_le (by positivity) hnR
  have hn2:2≤n:=by
    have hD1:1≤D+1:=by omega
    have hpow:1≤(D+1)^3:=one_le_pow₀ hD1
    omega
  have hW2:1<W:=(show 1<2^5 by decide).trans_le ((Nat.pow_le_pow_left hn2 _).trans hW)
  have hW0:0<(W:ℝ):=by exact_mod_cast (show 0<W by omega)
  have hWR:(n:ℝ)^5≤W:=by exact_mod_cast hW
  have hQ0:0<Q:=by omega
  let :NeZero Q:=⟨hQ0.ne'⟩
  have hln:0<Real.log (2*(W:ℝ)):=Real.log_pos (by exact_mod_cast (show 1<2*W by omega))
  have hlnW:1<Real.log (W:ℝ):=by
    have hh: (32:ℝ)≤W:=by exact_mod_cast ((Nat.pow_le_pow_left hn2 5).trans hW)
    have h2:(1/2:ℝ)≤Real.log 2:=by
      have h:=Real.log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
      rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
      linarith
    have hl:=Real.log_le_log (by norm_num:0<(32:ℝ)) hh
    rw [show (32:ℝ)=2^5 by norm_num,Real.log_pow] at hl
    norm_num at hl
    linarith
  have hR:Real.log ((2*W+2)*Q:ℕ)<(((2*n:ℕ):ℝ)+1)*Real.log W:=by
    push_cast
    rw [Real.log_mul (by positivity) (by exact_mod_cast hQ0.ne')]
    have h1:Real.log (2*(W:ℝ)+2)≤Real.log (4*(W:ℝ)):=by
      apply Real.log_le_log (by positivity)
      have hw:1≤(W:ℝ):=by exact_mod_cast hW2.le
      linarith
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    have h4:Real.log 4≤2:=by
      have hh:=Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
      norm_num
      linarith
    have hQlog:Real.log (Q:ℝ)≤n:=by
      rw [Real.log_mul (by norm_num) (by exact_mod_cast hQ0.ne')] at hlog
      linarith [Real.log_pos (by norm_num:1<(2:ℝ))]
    have hnR2:(2:ℝ)≤n:=by exact_mod_cast hn2
    nlinarith only [h1,h4,hQlog,mul_lt_mul_of_pos_left hlnW (show (0:ℝ)<2*n by positivity),hnR2]
  have hbig:(1000000:ℝ)*D^3<n:=by
    have h1:(D:ℝ)^3≤((D:ℝ)+1)^3:=pow_le_pow_left₀ hD0.le (by linarith) 3
    nlinarith
  have hlogn:Real.log (2*(W:ℝ))≤n:=by
    by_contra! h
    have hn1:(1:ℝ)≤n:=by exact_mod_cast (show 1≤n by omega)
    have hpow:=pow_lt_pow_left₀ h (show (0:ℝ)≤n by positivity) (show 3≠0 by decide)
    nlinarith [mul_nonneg (show (0:ℝ)≤n by positivity) (show (0:ℝ)≤(n:ℝ)^2-1 by nlinarith)]
  have hdle:(D:ℝ)≤n:=by
    have hD1:1≤(D:ℝ):=by exact_mod_cast hD
    have hh:(D:ℝ)≤(D:ℝ)^3:=by simpa using pow_le_pow_right₀ hD1 (show 1≤3 by decide)
    nlinarith
  have hden:0<(D:ℝ)*Real.log (2*(W:ℝ)):=mul_pos hD0 hln
  have hsmall:(57:ℝ)*n<(W:ℝ)/((D:ℝ)*Real.log (2*(W:ℝ))):=by
    apply (lt_div_iff₀ hden).2
    have h1:=mul_le_mul hdle hlogn hln.le hn0.le
    have hn16:(16:ℝ)≤n:=by nlinarith [show (1:ℝ)≤((D:ℝ)+1)^3 from one_le_pow₀ (by linarith)]
    have hh:57*(n:ℝ)^3<(n:ℝ)^5:=by
      calc
        _<(n:ℝ)^2*(n:ℝ)^3:=mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
        _=_:=by ring
    nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0≤57*(n:ℝ) by positivity),hh,hWR]
  by_cases hne:J.Nonempty
  · obtain ⟨d,hd⟩:=hne
    have hne : J.Nonempty := ⟨d,hd⟩
    have hc:=Finset.card_pos.mpr hne
    have h:=actual_prime_hole_density_bound Q W (2*n) J hW2 hQ hJ (by exact_mod_cast hR) hzero d hd
    rw [Finset.card_erase_of_mem hd,Nat.cast_sub hc,Nat.cast_one] at h
    push_cast at h
    rcases h with h|h|h
    · exact (show (J.card:ℝ)≤57*n by linarith [show (1:ℝ)≤n by exact_mod_cast (show 1≤n by omega)]).trans hsmall.le
    · exact (show (J.card:ℝ)≤57*n by linarith [show (1:ℝ)≤n by exact_mod_cast (show 1≤n by omega)]).trans hsmall.le
    · by_contra! hb
      have hC:2≤(J.card:ℝ):=by linarith [hsmall.trans hb,show (1:ℝ)≤n by exact_mod_cast (show 1≤n by omega)]
      have hh:=pow_le_pow_left₀ (show 0≤(J.card:ℝ)/2 by positivity) (show (J.card:ℝ)/2≤J.card-1 by linarith) 3
      have hcub:(J.card:ℝ)^3≤16384*(n:ℝ)^3*(W:ℝ)^2:=by
        have ht:=mul_le_mul_of_nonneg_left hlog (show 0≤128*(2*(n:ℝ))^2*(2*(W:ℝ))^2 by positivity)
        nlinarith only [hh,h,ht]
      have hb':(W:ℝ)<(J.card:ℝ)*((D:ℝ)*Real.log (2*(W:ℝ))):=(div_lt_iff₀ hden).mp hb
      have hp:=pow_lt_pow_left₀ hb' hW0.le (show 3≠0 by decide)
      rw [mul_pow,mul_pow] at hp
      have hmul:=mul_le_mul hcub (mul_le_mul_of_nonneg_left hlogcube (show 0≤(D:ℝ)^3 by positivity)) (by positivity) (by positivity)
      have hfinal:16384*(n:ℝ)^3*(W:ℝ)^2*((D:ℝ)^3*n)<(W:ℝ)^3:=by
        have hsmall':16384*(D:ℝ)^3<n:=by nlinarith
        have ht:=mul_lt_mul_of_pos_right hsmall' (show 0<(n:ℝ)^4*(W:ℝ)^2 by positivity)
        have hu:=mul_le_mul_of_nonneg_right hWR (show 0≤(W:ℝ)^2 by positivity)
        nlinarith only [ht,hu]
      exact (not_lt_of_ge (hmul.trans hfinal.le)) hp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty,Nat.cast_zero]
    positivity
#print axioms eventual_variable_prime_hole_density
end Erdos287
