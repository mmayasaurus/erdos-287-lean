import PolylogSeparationBudget
open Filter Real
open scoped Topology
namespace Erdos287

/-- A four-base rational logarithmic-form bound at a fixed scale,
written in a convenient form for adjacent high carriers. -/
def topPowerLogBound (B E:ℝ) : Prop :=
  ∀ u v p q i j:ℕ,0<u→0<v→0<p→0<q→
    (u:ℝ)≤B→(v:ℝ)≤B→(p:ℝ)≤B→(q:ℝ)≤B→(i:ℝ)≤E→(j:ℝ)≤E→
    (u:ℝ)*(p:ℝ)^i≠(v:ℝ)*(q:ℝ)^j→
    Real.exp (-(10^14*(1+Real.log B)^4+1)*(1+Real.log E))
      ≤ |((u:ℝ)*(p:ℝ)^i)/((v:ℝ)*(q:ℝ)^j)-1|

/-- Exact adjacency is impossible once the logarithmic lower bound
is greater than B/M. -/
theorem adjacent_top_power_log_criterion (M B E u v p q i j:ℕ)
    (hM:0<M) (hB:1≤B) (hE:1≤E) (hu:0<u) (hv:0<v) (hp:0<p) (hq:0<q)
    (huB:u≤B) (hvB:v≤B) (hpB:p≤B) (hqB:q≤B) (hi:i≤E) (hj:j≤E)
    (hscale:M≤B*q^j)
    (hlog:(10^14*(1+Real.log (B:ℝ))^4+1)*(1+Real.log (E:ℝ))+Real.log (B:ℝ)<Real.log (M:ℝ))
    (hbound:topPowerLogBound B E) :
    u*p^i+1≠v*q^j := by
  intro he
  have heR:(u:ℝ)*(p:ℝ)^i+1=(v:ℝ)*(q:ℝ)^j:=by exact_mod_cast he
  have hne:(u:ℝ)*(p:ℝ)^i≠(v:ℝ)*(q:ℝ)^j:=by linarith
  have hqpos:0<(v:ℝ)*(q:ℝ)^j:=by positivity
  have hratio:((u:ℝ)*(p:ℝ)^i)/((v:ℝ)*(q:ℝ)^j)-1= -1/((v:ℝ)*(q:ℝ)^j):=by
    field_simp
    linarith
  have hlow:=hbound u v p q i j hu hv hp hq (by exact_mod_cast huB) (by exact_mod_cast hvB)
    (by exact_mod_cast hpB) (by exact_mod_cast hqB) (by exact_mod_cast hi) (by exact_mod_cast hj) hne
  rw [hratio,abs_div,abs_neg,abs_one,abs_of_pos hqpos] at hlow
  have hscaleR:(M:ℝ)≤(B:ℝ)*(q:ℝ)^j:=by exact_mod_cast hscale
  have hqR:0<(q:ℝ)^j:=by positivity
  have hvR:1≤(v:ℝ):=by exact_mod_cast hv
  have hB0:0<(B:ℝ):=by exact_mod_cast hB
  have hM0:0<(M:ℝ):=by exact_mod_cast hM
  have hupper:1/((v:ℝ)*(q:ℝ)^j)≤(B:ℝ)/M:=by
    apply (div_le_div_iff₀ hqpos hM0).2
    nlinarith [mul_le_mul_of_nonneg_left hvR (show 0≤(B:ℝ)*(q:ℝ)^j by positivity)]
  have hstrict:(B:ℝ)/M<Real.exp (-(10^14*(1+Real.log (B:ℝ))^4+1)*(1+Real.log (E:ℝ))):=by
    rw [←Real.exp_log (div_pos hB0 hM0),Real.exp_lt_exp,Real.log_div hB0.ne' hM0.ne']
    linarith
  exact (not_lt_of_ge (hlow.trans hupper)) hstrict
#print axioms adjacent_top_power_log_criterion
end Erdos287
