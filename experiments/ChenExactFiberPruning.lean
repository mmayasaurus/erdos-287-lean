import ChenGlobalLogFiberStrip
import XingUniformGrowingBandConditions
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- At large endpoints the exact rational fiber can be searched
in a strictly smaller physical interval set. The deletion count
grows at a log-log rate without assuming any unknown prime theorem. -/
theorem xing_exact_fiber_pruning :
    ∃ B:ℕ,∀ M≥B,∀ N a:ℕ,
      0<a→2*a≤M→(128:ℝ)*2^N≤Real.log (M:ℝ)→
      ∃ U⊆Finset.Icc a M,
        (U.card:ℝ)*Real.log M+(N:ℝ)*(M:ℝ)/64≤((M-a+1:ℕ):ℝ)*Real.log M∧
        reciprocalMassFiber (Finset.Icc a M) (fun n=>(1:ℚ)/n) 1=
          reciprocalMassFiber U (fun n=>(1:ℚ)/n) 1 := by
  obtain ⟨B,hB⟩:=xing_uniform_growing_band_conditions
  refine ⟨max B 2,?_⟩
  intro M hM N a ha haM hN
  obtain ⟨F,hF,hc,hFactor⟩:=hB M ((le_max_left _ _).trans hM) N 1 0 a ha haM hN
    (by push_cast;positivity) (fun p hp _ hd=>hp.ne_one (Nat.dvd_one.mp hd))
  let U:=Finset.Icc a M\F
  have hcard:U.card+F.card=M-a+1:=by
    dsimp [U];rw [Finset.card_sdiff_of_subset hF,Nat.card_Icc]
    have hh:=Finset.card_le_card hF
    rw [Nat.card_Icc] at hh
    omega
  have hcr:(U.card:ℝ)+F.card=((M-a+1:ℕ):ℝ):=by exact_mod_cast hcard
  refine ⟨U,Finset.sdiff_subset,?_,?_⟩
  · have he:=congrArg (fun x:ℝ=>x*Real.log M) hcr
    linarith
  · exact xing_global_log_fiber_strip (Finset.Icc a M) F M 1 (8*2^N) 1
      (fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp hn).1,(Finset.mem_Icc.mp hn).2⟩) hF hFactor (by decide)
#print axioms xing_exact_fiber_pruning
end
end Erdos287
