import ScaledIntervalDensity
open scoped BigOperators
namespace Erdos287

/-- Final conditional finite reduction with actual interior
cofactor interval, effective pruning budget, and an external
robust exact unit-sum hypothesis. -/
theorem interior_robust_absorption (a M K:ℕ) (F:Finset ℕ) (c ε:ℝ)
    (ha:a≤M) (hK:0<K) (hKe:K%2=0)
    (hF:F⊆Finset.Icc a M) (hend:a∉F∧M∉F) (hsep:separatedHoles F)
    (hmargin:((a/K:ℕ):ℝ)+1≤(1-c-2*ε)*((M/K:ℕ):ℝ))
    (hloss:((blockedMultipleHits (interiorCofactors a M K) F K).card:ℝ)≤ε*((M/K:ℕ):ℝ))
    (hrobust:∀ A⊆Finset.Icc 1 (M/K),(c+ε)*((M/K:ℕ):ℝ)≤(A.card:ℝ)→∃ B⊆A,gridMass B=1)
    (hgrid:(gridMass (Finset.Icc a M\F)-1).den∣K)
    (hpos:0<gridMass (Finset.Icc a M\F)-1)
    (hupper:gridMass (Finset.Icc a M\F)-1<2/K):
    ∃ S⊆Finset.Icc a M,gapSafe S a M∧gridMass S=1:=by
  exact effective_pruned_gap_sum_one a M K (M/K) (interiorCofactors a M K) F c ε
    ha hK hKe hF hend hsep (Finset.filter_subset _ _)
    (fun j hj=>(Finset.mem_filter.mp hj).2)
    (interior_reserve_density a M K c ε hK hmargin) hloss hrobust hgrid hpos hupper

#print axioms interior_robust_absorption
end Erdos287
