import ChenGapFiberUpper
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- Strip an arbitrary union of short prime-power rows at once.
The rows may overlap: their contributions remain excluded.
Consequently the integral-mass fiber is literally unchanged
after deleting all the frozen denominators. -/
theorem xing_global_log_fiber_strip (U F:Finset ℕ) (M K H:ℕ) (z:ℚ)
    (hU:∀ n∈U,0<n∧n≤M)
    (hF:F⊆U)
    (hFactor:∀ n∈F,∃ p e:ℕ,p.Prime∧0<e∧M/p^e≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ)∧¬p^e∣K∧p^e∣n)
    (hz:z.den∣K):
    reciprocalMassFiber U (fun n=>(1:ℚ)/n) z=
      reciprocalMassFiber (U\F) (fun n=>(1:ℚ)/n) z := by
  ext S
  constructor
  · intro hS
    obtain ⟨hm,hsum⟩:=Finset.mem_filter.mp hS
    have hs:S⊆U:=Finset.mem_powerset.mp hm
    have hg:(-(∑ n∈S,(1:ℚ)/n)).den∣K:=by rw [hsum,Rat.neg_den];exact hz
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,hsum⟩
    intro n hn
    refine Finset.mem_sdiff.mpr ⟨hs hn,?_⟩
    intro hf
    obtain ⟨p,e,hp,he,hM,hH,hl,hK,hdiv⟩:=hFactor n hf
    exact xing_monotone_reserve_support ∅ S U ({p}:Finset ℕ) M K id (fun _=>e) (fun _=>H)
      (Finset.empty_subset _) hs (by simp) hU
      (fun q hq=>by
        have h:q=p:=by simpa using hq
        subst q
        exact ⟨hp,he,hK,hM,hH,hl⟩) hg n hn p (by simp) hdiv
  · intro hS
    obtain ⟨hm,hsum⟩:=Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hm).trans Finset.sdiff_subset),hsum⟩

/-- Gap filtering commutes with this exact fiber deletion. -/
theorem xing_gap_log_fiber_strip (U F:Finset ℕ) (a M K H:ℕ) (z:ℚ)
    (hU:∀ n∈U,0<n∧n≤M)
    (hF:F⊆U)
    (hFactor:∀ n∈F,∃ p e:ℕ,p.Prime∧0<e∧M/p^e≤H∧0<H∧7*(H:ℝ)<Real.log (p:ℝ)∧¬p^e∣K∧p^e∣n)
    (hz:z.den∣K):
    (reciprocalMassFiber U (fun n=>(1:ℚ)/n) z).filter (fun S=>gapSafe S a M)=
      (reciprocalMassFiber (U\F) (fun n=>(1:ℚ)/n) z).filter (fun S=>gapSafe S a M) := by
  rw [xing_global_log_fiber_strip U F M K H z hU hF hFactor hz]
#print axioms xing_global_log_fiber_strip
#print axioms xing_gap_log_fiber_strip
end
end Erdos287
