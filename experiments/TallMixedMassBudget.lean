import ActualTallFourierFamilies
import MixedSCCMassStep
open scoped BigOperators
namespace Erdos287
/-- Convert the two tall-row aggregate budgets into an upper bound
    on the mass displacement of a component supported by those rows. -/
theorem tall_mixed_mass_budget {I:Type*} [DecidableEq I]
    (rows:Finset I) (P N:I→Finset ℕ) (A B F:Finset ℕ) (a:ℕ)
    (Q W:ℝ) (hQ:0<Q) (ha:0<a)
    (hA:∀ n∈A,a≤n) (hB:∀ n∈B,a≤n)
    (hP:Q*(∑ i∈rows,((P i).card:ℝ))≤W)
    (hN:Q*(∑ i∈rows,((N i).card:ℝ))≤W)
    (hF:F⊆rows.biUnion (fun i=>P i∪N i)) :
    Q*(a:ℝ)*|(∑ n∈mixedMask A B F,(1:ℝ)/n)-(∑ n∈A,(1:ℝ)/n)|≤2*W := by
  classical
  have hc : F.card≤∑ i∈rows,((P i).card+(N i).card) := calc
    _≤(rows.biUnion (fun i=>P i∪N i)).card := Finset.card_le_card hF
    _≤∑ i∈rows,(P i∪N i).card := Finset.card_biUnion_le
    _≤_ := Finset.sum_le_sum (fun i hi=>Finset.card_union_le _ _)
  rw [Finset.sum_add_distrib] at hc
  have hcr : (F.card:ℝ)≤(∑ i∈rows,((P i).card:ℝ))+(∑ i∈rows,((N i).card:ℝ)) := by exact_mod_cast hc
  have hq := mul_le_mul_of_nonneg_left hcr hQ.le
  have hb : Q*(F.card:ℝ)≤2*W := by linarith
  have hm := mixed_mass_step_bound A B F a ha hA hB
  have hm' : |(∑ n∈mixedMask A B F,(1:ℝ)/n)-(∑ n∈A,(1:ℝ)/n)|≤(F.card:ℝ)/a := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr hm
    push_cast at hh
    exact hh
  have ha' : (0:ℝ)<a := by exact_mod_cast ha
  have hd := (le_div_iff₀ ha').mp hm'
  have hh := mul_le_mul_of_nonneg_left hd hQ.le
  nlinarith
#print axioms tall_mixed_mass_budget
end Erdos287
