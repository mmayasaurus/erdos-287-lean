import FrequencyWitnessPruning
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open scoped BigOperators
namespace Erdos287
/-- Power-scale witness lower bounds survive a smaller deletion
count. The proof isolates the numerical exponents in Croot's
minor-arc argument, without asserting the analytic witness supply. -/
theorem minor_arc_surviving_budget {ι:Type*} [DecidableEq ι]
    (W R:Finset ι) (X A B:ℝ) (hX:1≤X) (hA:0≤A) (hB:0≤B)
    (hw:A*X^(3/4:ℝ)≤(W.card:ℝ))
    (hr:((W∩R).card:ℝ)≤A/2*X^(3/4:ℝ))
    :
    (A*B/2)*X^(1/4:ℝ)≤((W\R).card:ℝ)*(B/X^(1/2:ℝ)) := by
  have hpart:W.card=(W\R).card+(W∩R).card:=by
    have hh:=Finset.card_sdiff_of_subset (Finset.inter_subset_left:W∩R⊆W)
    have heq:W\(W∩R)=W\R:=by ext j;simp
    rw [heq] at hh
    have hle:=Finset.card_le_card (Finset.inter_subset_left:W∩R⊆W)
    omega
  have hp:(W.card:ℝ)=((W\R).card:ℝ)+((W∩R).card:ℝ):=by exact_mod_cast hpart
  have hh:A/2*X^(3/4:ℝ)≤((W\R).card:ℝ):=by linarith
  have he':0≤B/X^(1/2:ℝ):=by positivity
  have hm:=mul_le_mul_of_nonneg_right hh he'
  have hx:0<X:=by linarith
  have hpow:X^(1/4:ℝ)*X^(1/2:ℝ)=X^(3/4:ℝ):=by
    rw [←Real.rpow_add hx]
    norm_num
  calc
    _=(A/2*X^(3/4:ℝ))*(B/X^(1/2:ℝ)):=by
      rw [←hpow]
      field_simp
    _≤_:=hm
#print axioms minor_arc_surviving_budget
end Erdos287

