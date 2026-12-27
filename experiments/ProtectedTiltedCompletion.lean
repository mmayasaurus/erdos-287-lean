import TiltedExactMassBridge
open scoped BigOperators
namespace Erdos287
/-- Given a fixed high-row correction A, the tilted Fourier test
on an independent even smooth reserve J is sufficient for an
actual gap-safe sum-one representation. The major-arc inequality
and the analytic supply of minor-arc carriers remain hypotheses. -/
theorem protected_tilted_completion (Q:ℕ) [NeZero Q] (a M:ℕ)
    (H A J B:Finset ℕ) (k:ℕ) (u:ℕ→ℝ)
    (C:ZMod Q→ℕ→Finset ℕ) (l r:ZMod Q→ℕ) (K:ℕ)
    (Major:Finset (ZMod Q)) (c δ E:ℝ)
    (ha:a≤M) (hH:H⊆Finset.Icc a M) (hend:a∉H∧M∉H)
    (hsep:separatedHoles H)
    (hA:A⊆safeEvenBaseline (Finset.Icc a M) H ∅ a M)
    (hJ:J⊆safeEvenBaseline (Finset.Icc a M) H ∅ a M)
    (hd:Disjoint A J)
    (hdiv:∀ j∈J,0<j∧j∣Q)
    (hperiod:∑ j∈J,Q/j<Q) (hk:k<Q)
    (hm:gridMass A+(k:ℚ)/Q=gridMass (Finset.Icc a M\H)-1)
    (hK:0<K) (hc:0≤c) (hδ:0≤δ)
    (hu:∀ j∈J,0≤u j∧u j≤1∧δ≤u j*(1-u j))
    (hC:∀ t∉Major,∀ n∈B,(C t n).Nonempty)
    (hsub:∀ t∉Major,∀ n∈B,C t n⊆J)
    (hb:∀ t∉Major,∀ n∈B,∀ d∈C t n,n∣d)
    (hw:∀ t∉Major,∀ n∈B,r t-l t<n)
    (hQ:∀ t∉Major,∀ n∈B,Q∣(C t n).lcm id)
    (hno:∀ t∉Major,∀ v,l t≤v→v≤r t→¬Q∣v)
    (hmul:∀ t∉Major,∀ d∈J,(B.filter (fun n=>d∈C t n)).card≤K)
    (henergy:∀ t∉Major,∀ d∈J,(∀ v∈Finset.Icc (l t) (r t),¬d∣v)→
        c≤(((t*(↑(Q/d:ℕ):ZMod Q)).valMinAbs:ℝ)/Q)^2)
    (hE:E≤δ*((B.card:ℝ)*c/K))
    (hmajor:((Finset.univ\Major).card:ℝ)*Real.exp (-4*E) <
      (∑ t∈Major,tiltedFrequency Q J (fun d=>(↑(Q/d:ℕ):ZMod Q)) u (k:ZMod Q) t).re):
    ∃ S⊆J,gapSafe (Finset.Icc a M\(H∪A∪S)) a M ∧
      gridMass (Finset.Icc a M\(H∪A∪S))=1 := by
  obtain ⟨S,hS,hs⟩:=tilted_lcm_minor_target Q J B C l r K
    (fun d=>(↑(Q/d:ℕ):ZMod Q)) u (k:ZMod Q) Major c δ E hK hc hδ hu
    hC hsub hb hw hQ hno hmul henergy hE hmajor
  have hmr:=reserve_residue_exact_mass Q J S k hS hperiod hk hdiv hs
  refine ⟨S,hS,protected_two_reserve_exact a M H A S ha hH hend hsep hA
    (hS.trans hJ) (hd.mono_right hS) ?_⟩
  rw [hmr]
  exact hm
#print axioms protected_tilted_completion
end Erdos287
