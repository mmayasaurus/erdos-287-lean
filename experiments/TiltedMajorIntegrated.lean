import TiltedShellBudget
import ProtectedTiltedCompletion
open scoped BigOperators
namespace Erdos287
/-- The exact-completion criterion with the major-arc hypothesis
replaced by explicit centered core and transition-band energies.
No assertion is made that the required arithmetic pools exist. -/
theorem protected_centered_completion (Q:ℕ) [NeZero Q] (a M:ℕ)
    (H A J B:Finset ℕ) (k:ℕ) (u:ℕ→ℝ)
    (C:ZMod Q→ℕ→Finset ℕ) (l r:ZMod Q→ℕ) (K:ℕ)
    (Core Major:Finset (ZMod Q)) (c δ E L:ℝ)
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
    (hmean:∑ j∈J,u j*((Q/j:ℕ):ℝ)=k)
    (h0:0∈Core) (hcore:Core⊆Major)
    (hsmall:∀ t∈Core,∃ h:ℤ,(h:ZMod Q)=t ∧
       (∀ j∈J,|2*Real.pi*(h:ℝ)*((Q/j:ℕ):ℝ)/Q|≤1) ∧
       (∑ j∈J,|2*Real.pi*(h:ℝ)*((Q/j:ℕ):ℝ)/Q|^3/3<Real.log 2))
    (hshell:∀ t∈Major\Core,L≤∑ j∈J,u j*(1-u j)*
       (((t*(↑(Q/j:ℕ):ZMod Q)).valMinAbs:ℝ)/Q)^2)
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
    (hgap:((Finset.univ\Major).card:ℝ)*Real.exp (-4*E) +
      ((Major\Core).card:ℝ)*Real.exp (-4*L)<1):
    ∃ S⊆J,gapSafe (Finset.Icc a M\(H∪A∪S)) a M ∧
      gridMass (Finset.Icc a M\(H∪A∪S))=1 := by
  apply protected_tilted_completion Q a M H A J B k u C l r K Major c δ E ha hH hend hsep hA hJ hd
    hdiv hperiod hk hm hK hc hδ hu hC hsub hb hw hQ hno hmul henergy hE
  have hh:=tilted_centered_major_budget Q J (fun j=>Q/j) u k Core Major L h0 hcore hmean
    (fun j hj=>⟨(hu j hj).1,(hu j hj).2.1⟩) hsmall hshell
  linarith
#print axioms protected_centered_completion
end Erdos287
