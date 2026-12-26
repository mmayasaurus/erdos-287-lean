import ModerateTargetHeight
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- Explicit dyadic threshold instantiates the divisor and energy
budgets in the complete modular target coverage criterion. -/
theorem dyadic_moderate_target_coverage (t k M B:ℕ) (ht:0<t)
    (hM:M<2^(B+1)) (hB:B<t*(k+1))
    (hconst:3*(48*t+1)^(48*t*2^(48*t))*2^(2*t)≤2^(2*t*k))
    (hE:((t*(k+1)+2:ℕ):ℝ)^12≤(2:ℝ)^k)
    (h0:(65536:ℝ)^4<(2:ℝ)^k)
    (p:ℕ) [NeZero p] (J:Finset ℕ)
    (hpM:p≤M) (hph:M<p*p) (hheight:2^k≤M/p)
    (hJ:∀ j∈J,0<j ∧ j≤M/p ∧ j.Coprime p)
    (hN:M/p≤8*J.card) :
    ∀ r:ZMod p,∃ S⊆J,(∑ j∈S,(j:ZMod p)⁻¹)=r := by
  obtain ⟨R,hR,hdiv⟩:=dyadic_common_divisor_budget M B k t ht hM hB hconst
  let H:=M/p
  let E:ℝ:=((t*(k+1)+2:ℕ):ℝ)
  let X:ℝ:=(2:ℝ)^k
  have hR':(R:ℝ)^12≤X:=by dsimp [X];exact_mod_cast hR
  have hH':X≤(H:ℝ):=by dsimp [X,H];exact_mod_cast hheight
  have hE':E^12≤X:=hE
  have hX1:1≤X:=by dsimp [X];exact one_le_pow₀ (by norm_num)
  have hp:0<p:=Nat.pos_of_ne_zero (NeZero.ne p)
  have hHH:H≤p:=(Nat.div_le_iff_le_mul hp).2 (by omega)
  have hpM':1≤M:=hp.trans_le hpM
  have hL:(M/p+2)*p≤3*M^2:=by
    have hh:=Nat.div_mul_le_self M p
    nlinarith
  have hlog:Real.log (2*(p:ℝ))≤E:=log_energy_le_dyadic p M B t k hp hpM hM hB
  have h16:16*E≤H:=by
    by_contra! h
    have h1:0≤E:=by dsimp [E];positivity
    have h2:E≤1 ∨ 1≤E:=le_total E 1
    rcases h2 with h2|h2
    · have hbig:(65536:ℝ)^4<X:=h0
      linarith
    · have he3:E^3≤E^12:=pow_le_pow_right₀ h2 (by decide)
      have he':16*E≤X:=by
        by_cases he:E≤16
        · have hbig:(65536:ℝ)^4<X:=h0;linarith
        · have hsq:E^2≥16:=by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right hsq h1,he3,hE']
      linarith
  have h224:224*(R:ℝ)<H:=by
    by_cases hr:(R:ℝ)≤224
    · have hbig:(65536:ℝ)^4<X:=h0; linarith
    · have hR1:1≤(R:ℝ):=by linarith
      have hh:(R:ℝ)^2≤(R:ℝ)^12:=pow_le_pow_right₀ hR1 (by decide)
      have hm:=mul_lt_mul_of_pos_right (lt_of_not_ge hr) (show 0<(R:ℝ) by linarith)
      nlinarith
  have h655:65536*(R:ℝ)^2*E<H:=by
    have hu:((R:ℝ)^2*E)^4≤X:=by
      have hR8:(R:ℝ)^8≤(R:ℝ)^12 ∨ (R:ℝ)≤1:=by
        rcases le_total (R:ℝ) 1 with hh|hh
        · exact Or.inr hh
        · exact Or.inl (pow_le_pow_right₀ hh (by decide))
      have hu':((R:ℝ)^2*E)^12≤X^3:=by
        rw [mul_pow,←pow_mul]
        have hh:(R:ℝ)^24≤X^2:=by rw [show 24=12*2 by decide,pow_mul];exact pow_le_pow_left₀ (by positivity) hR' _
        rw [pow_succ X 2]
        exact mul_le_mul hh hE' (by positivity) (by positivity)
      by_contra! hh
      have hh3:=pow_lt_pow_left₀ hh (by positivity : (0:ℝ)≤X) (by decide : (3:ℕ)≠0)
      have hh3':X^3<((R:ℝ)^2*E)^12:=by simpa only [←pow_mul,show 4*3=12 by decide] using (show X^3<(((R:ℝ)^2*E)^4)^3 from hh3)
      exact (not_lt_of_ge hu') hh3'
    by_contra! hh
    have hh4:=pow_le_pow_left₀ (by positivity : (0:ℝ)≤(H:ℝ)) hh 4
    have hX4:X^4≤(H:ℝ)^4:=pow_le_pow_left₀ (by positivity) hH' 4
    have hX3:(0:ℝ)<X^3:=by positivity
    have hbig:=mul_lt_mul_of_pos_right (show (65536:ℝ)^4<X from h0) hX3
    -- More directly, 65536^4 < X and the fourth power of the product ≤ X.
    have hsmall:(65536:ℝ)^4*((R:ℝ)^2*E)^4<X^2:=
      (mul_le_mul_of_nonneg_left hu (by positivity)).trans_lt (by simpa [pow_two] using mul_lt_mul_of_pos_right (show (65536:ℝ)^4<X from h0) (show 0<X by positivity))
    have hx24:X^2≤X^4:=pow_le_pow_right₀ hX1 (by decide)
    have hrew:(65536*(R:ℝ)^2*E)^4=(65536:ℝ)^4*((R:ℝ)^2*E)^4:=by ring
    rw [hrew] at hh4
    exact (not_lt_of_ge (hX4.trans hh4)) (hsmall.trans_le hx24)
  exact moderate_height_full_coverage p J H R E hHH hJ (fun n hn hnl=>hdiv n hn (hnl.trans hL))
    hN hlog (by dsimp [E];positivity) h16 h224 h655

#print axioms dyadic_moderate_target_coverage
end Erdos287
