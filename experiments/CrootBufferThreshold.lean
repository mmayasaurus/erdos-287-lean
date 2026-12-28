import ThirdPowerSmoothTransfer
import ProtectedMultiplierPower
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 1000000
/-- A powersmooth multiplier can be used below the current layer q
when its power bound and the allowed extra factor fit beneath q.
This isolates the precise scale inequality in Croot's Corollary. -/
theorem buffer_threshold_of_power_budget (Y V M q L K D:ℕ)
    (hD:0<D) (hq:0<q)
    (hY:Y^D≤K*V) (hV:V*q≤M)
    (hgap:K*M*L^D<q^(D+1)) : Y*L<q := by
  by_contra! h
  have hp:q^D≤(Y*L)^D:=Nat.pow_le_pow_left h _
  have hmul:q^(D+1)≤(Y*L)^D*q:=by
    rw [pow_succ]
    exact Nat.mul_le_mul_right q hp
  rw [mul_pow] at hmul
  have hh:(Y^D*L^D)*q≤K*M*L^D:=by
    calc
      _≤(K*V*L^D)*q:=Nat.mul_le_mul_right q (Nat.mul_le_mul_right _ hY)
      _=K*(V*q)*L^D:=by ring
      _≤_:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K hV)
  exact (not_le_of_gt hgap) (hmul.trans hh)

/-- If the dyadic cube-root power bound is too coarse, the exact
sufficient condition is q^4 > 2^30 M L^3. Once this holds, every
eligible multiplier in the supply can safely be combined with
any p-free small factor at most L. -/
theorem cube_buffer_protects_layer (s l Y V M q L:ℕ)
    (hs:0<s) (hl:0<l) (hq:0<q)
    (hsm:boundedPrimePowers s Y) (hlL:l≤L)
    (hY:Y^3≤1073741824*V) (hV:V*q≤M)
    (hgap:1073741824*M*L^3<q^4) :
    ∀ r:ℕ,r.Prime→ r^((s*l).factorization r)<q := by
  have h:=buffer_threshold_of_power_budget Y V M q L 1073741824 3 (by decide) hq hY hV hgap
  exact protected_multiplier_below_layer s l Y L q hs hl hsm hlL h

/-- Croot's cofactors share the multiplier; a p-free factor retains
coprimality, and an odd small factor preserves the required parity. -/
theorem protected_multiplier_arithmetic (s l p ε:ℕ)
    (hsp:s.Coprime p) (hlp:l.Coprime p) (hodd:Odd l)
    (hpar:s%2=ε) (hε:ε<2) :
    (s*l).Coprime p ∧ (s*l)%2=ε := by
  constructor
  · exact hsp.mul_left hlp
  · rw [Nat.mul_mod,hpar,Nat.odd_iff.mp hodd]
    omega

#print axioms buffer_threshold_of_power_budget
#print axioms cube_buffer_protects_layer
#print axioms protected_multiplier_arithmetic
end Erdos287

namespace Erdos287
set_option maxHeartbeats 1000000
/-- If the current prime power is strictly above the quarter-power
scale by a fixed polynomial margin, any polylogarithmic small-factor
bound fits within the cube-root buffer. No prime-distribution claim. -/
theorem eventual_cube_buffer_margin (d e:ℕ) (hd:0<d) (hde:d<4*e) :
    ∀ᶠ n:ℕ in atTop, ∀ M q L:ℕ,
    M≤2^(d*n)→2^(e*n)≤q→L≤n^3→
    1073741824*M*L^3<q^4 := by
  have hgt:0<4*e-d:=by omega
  -- exponential beats polynomial using the standard real asymptotic
  have hlim:Tendsto (fun n:ℕ=>(n:ℝ)^9/(2:ℝ)^n) atTop (𝓝 0):=
    tendsto_pow_const_div_const_pow_of_one_lt 9 (by norm_num)
  have hw:=hlim.eventually (gt_mem_nhds (show (0:ℝ)<1/1073741824 by norm_num))
  filter_upwards [hw] with n hn
  intro M q L hM hq hL
  have hnR:1073741824*(n:ℝ)^9<(2:ℝ)^n:=by
    have hh: (n:ℝ)^9<(1/1073741824:ℝ)*2^n:=(div_lt_iff₀ (by positivity)).mp hn
    linarith
  have hnN:1073741824*n^9<2^n:=by exact_mod_cast hnR
  have heq:2^(d*n)*2^n≤2^(4*e*n):=by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hq4:2^(4*e*n)≤q^4:=by
    rw [show 4*e*n=(e*n)*4 by ring,pow_mul]
    exact Nat.pow_le_pow_left hq _
  calc
    _≤1073741824*2^(d*n)*(n^3)^3:=Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) (Nat.pow_le_pow_left hL _)
    _=2^(d*n)*(1073741824*n^9):=by rw [←pow_mul];ring
    _<2^(d*n)*2^n:=Nat.mul_lt_mul_of_pos_left hnN (by positivity)
    _≤_:=heq.trans hq4

#print axioms eventual_cube_buffer_margin
end Erdos287
