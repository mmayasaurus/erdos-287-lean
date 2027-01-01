import CompactParityEventuallyEdge
open Filter
open scoped Topology BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- A single almost-all supply condition on the whole initial
range gives both exception sets needed in the trimmed band.
Its dyadic extension can be obtained from a classical short
interval theorem; the analytic premise is not proved here. -/
theorem eventually_single_supply_edge (theta:ℝ) (htheta:theta<1)
    (supply:∀ᶠ m:ℝ in atTop,∀ M:ℕ,(M:ℝ)=m→
      ∃ h:ℕ,0<h∧(h:ℝ)≤m^theta∧60*h≤M∧
        ∃ E:Finset ℕ,75*E.card≤M∧
          ∀ n∈Finset.Icc (M/3) M,n∉E→
            ∃ p:ℕ,p.Prime∧n<p∧p≤n+h) :
    ∀ᶠ m:ℝ in atTop,∀ M a:ℕ,(M:ℝ)=m→0<a→2*a≤M→
      ∀ S:Finset ℕ,(∀ d∈S,0<d∧d≤M)→compactGapSafe S a M→gridMass S=1→
        ((M+1:ℕ):ℝ)/((a+1:ℕ):ℝ)≤Real.exp (2-1/(100*m^theta)) := by
  filter_upwards [supply,eventually_trimmed_prime_edge theta htheta,eventually_ge_atTop (1000:ℝ)] with m hs he hm
  intro M a hme ha haM S hS hg hsum
  have hM:1000≤M:=by rw [←hme] at hm; exact_mod_cast hm
  obtain ⟨h,hh,hmh,hsmall,E,hE,hp⟩:=hs M hme
  have hbudget:25*(E.card+2*E.card)≤M:=by omega
  apply he M a h hme hh ha haM hmh S E E hbudget _ _ hS hg hsum
  · intro n hn hno
    have h:=Finset.mem_Ico.mp hn
    exact hp n (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) hno
  · intro n hn hno
    have h':=Finset.mem_Ico.mp hn
    exact hp ((n+h)/2) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩) hno

#print axioms eventually_single_supply_edge
end Erdos287.CompactPole
