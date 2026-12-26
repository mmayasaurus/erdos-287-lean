import TargetCoverageBudget
import ActualDyadicFourierBudget
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- If a positive fraction (one eighth) of a row remains free,
an explicit height budget makes all target residues attainable. -/
theorem moderate_height_full_coverage (p:ℕ) [NeZero p]
    (J:Finset ℕ) (H R:ℕ) (E:ℝ) (hH:H≤p)
    (hJ:∀ j∈J,0<j ∧ j≤H ∧ j.Coprime p)
    (hdiv:∀ n:ℕ,0<n→n≤(H+2)*p→n.divisors.card≤R)
    (hN:H≤8*J.card) (hE:Real.log (2*(p:ℝ))≤E) (hE0:0≤E)
    (h0:16*E≤H) (h1:224*(R:ℝ)<H)
    (h2:65536*(R:ℝ)^2*E<H) :
    ∀ r:ZMod p,∃ S⊆J,(∑ j∈S,(j:ZMod p)⁻¹)=r := by
  have hN':(H:ℝ)≤8*(J.card:ℝ):=by exact_mod_cast hN
  have hH0:(0:ℝ)<H:=by nlinarith
  have hN0:(0:ℝ)<J.card:=by linarith
  apply inverse_row_full_target_coverage p J H R hH hJ hdiv
  · linarith
  · linarith
  · have hm:65536*(R:ℝ)^2*Real.log (2*(p:ℝ))<H:=
      (mul_le_mul_of_nonneg_left hE (by positivity)).trans_lt h2
    have hc:(H:ℝ)^3≤(8*(J.card:ℝ))^3:=pow_le_pow_left₀ (by positivity) hN' 3
    have hh:=mul_lt_mul_of_pos_right hm (show 0<(H:ℝ)^2 by positivity)
    nlinarith [hc,hh]

/-- Integer-only sufficient threshold, making the constants easy
to apply to an explicit divisor count estimate. -/
theorem moderate_integer_height (p:ℕ) [NeZero p]
    (J:Finset ℕ) (H R T:ℕ) (hH:H≤p)
    (hJ:∀ j∈J,0<j ∧ j≤H ∧ j.Coprime p)
    (hdiv:∀ n:ℕ,0<n→n≤(H+2)*p→n.divisors.card≤R)
    (hN:H≤8*J.card) (hE:Real.log (2*(p:ℝ))≤T)
    (hT:65536<T) (hR:R≤T) (hT4:T^4≤H) :
    ∀ r:ZMod p,∃ S⊆J,(∑ j∈S,(j:ZMod p)⁻¹)=r := by
  have ht:(65536:ℝ)<T:=by exact_mod_cast hT
  have hr:(R:ℝ)≤T:=by exact_mod_cast hR
  have hh:(T:ℝ)^4≤H:=by exact_mod_cast hT4
  apply moderate_height_full_coverage p J H R T hH hJ hdiv hN hE (by positivity)
  · have h3:(16:ℝ)≤(T:ℝ)^3:=by nlinarith [sq_nonneg ((T:ℝ)-1)]
    nlinarith [mul_le_mul_of_nonneg_right h3 (show (0:ℝ)≤T by positivity)]
  · have h3:(224:ℝ)<(T:ℝ)^3:=by nlinarith [sq_nonneg ((T:ℝ)-1)]
    have hmul:=mul_lt_mul_of_pos_right h3 (show (0:ℝ)<T by linarith)
    linarith
  · have hsq:(R:ℝ)^2≤(T:ℝ)^2:=pow_le_pow_left₀ (by positivity) hr 2
    have hm:=mul_le_mul_of_nonneg_right hsq (show (0:ℝ)≤65536*T by positivity)
    have ht3:=mul_lt_mul_of_pos_right ht (show 0<(T:ℝ)^3 by positivity)
    nlinarith
#print axioms moderate_height_full_coverage
#print axioms moderate_integer_height
end Erdos287
