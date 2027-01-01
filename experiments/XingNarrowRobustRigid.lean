import XingNarrowRobustMoment
namespace Erdos287
open scoped BigOperators
/-- A finite precision threshold suffices to distinguish every
bounded-cardinality narrow set. Unlike the exact reconstruction,
we recover through degree R, because the reciprocal mass itself
is only approximately known. -/
theorem xing_narrow_robust_rigid (S T:Finset ℤ) (L W R:ℕ) (ε:ℚ)
    (hL:0<L) (hε:0≤ε)
    (hS:∀ x∈S,0≤x∧x≤(W:ℤ)) (hT:∀ x∈T,0≤x∧x≤(W:ℤ))
    (hSc:S.card≤R) (hTc:T.card≤R)
    (he:|(∑ x∈S,(1:ℚ)/(L+x))-(∑ x∈T,(1:ℚ)/(L+x))|≤ε)
    (hsize:∀ j≤R,(L:ℚ)^(j+1)*ε+(R:ℚ)*W^(j+1)/L<1):S=T := by
  have hm:=xing_narrow_robust_moments S T L W R R ε hL hε hS hT hSc hTc he hsize
  have hcard:S.card=T.card:=by simpa using hm 0 (by omega)
  exact MomentNewtonReconstruction.moment_finset_eq hcard (fun j hj=>hm j (hj.trans hSc))
#print axioms xing_narrow_robust_rigid
end Erdos287
