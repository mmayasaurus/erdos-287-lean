import ModerateDyadicCoverage
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- At every sufficiently large dyadic scale, tall enough ordinary
rows with at least one eighth of their cofactors free can absorb
ANY preassigned residue. The common divisor estimate is chosen
internally, not assumed as an external hypothesis. -/
theorem eventually_dyadic_full_target (t:ℕ) (ht:0<t) :
    ∀ᶠ k:ℕ in atTop,∀ M B:ℕ,M<2^(B+1)→B<t*(k+1)→
      ∀ p:ℕ, 0<p→p≤M→M<p*p→2^k≤M/p→
      ∀ J:Finset ℕ,(∀ j∈J,0<j ∧ j≤M/p ∧ j.Coprime p)→
        M/p≤8*J.card →
        ∀ r:ZMod p,∃ S⊆J,(∑ j∈S,(j:ZMod p)⁻¹)=r := by
  have hpow:Tendsto (fun k:ℕ=>(2:ℝ)^k) atTop atTop:=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have he:=hpow.eventually_gt_atTop ((65536:ℝ)^4)
  filter_upwards [eventually_scale_constants t 1 ht,he] with k hk hbig
  intro M B hM hB p hp hpM hph hh J hJ hN
  letI:NeZero p:=⟨hp.ne'⟩
  obtain ⟨hconst,henergy,_,_,_⟩:=hk
  exact dyadic_moderate_target_coverage t k M B ht hM hB hconst henergy hbig
    p J hpM hph hh hJ hN
#print axioms eventually_dyadic_full_target
end Erdos287
