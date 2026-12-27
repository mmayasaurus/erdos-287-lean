import ProtectedNestedDigitRepair
open scoped BigOperators
namespace Erdos287
/-- The whole sweep has controlled real mass cost. No assumption
that all toggled sites began selected. -/
theorem toggle_mass_budget (T A:Finset ℕ) (a K:ℕ) (ha:0<a)
    (hT:∀ d∈T,a≤d) (hc:T.card≤K):
    |gridMass (toggleSites A T)-gridMass A|≤(K:ℚ)/a := by
  have he:gridMass (toggleSites A T)-gridMass A=
      gridMass (T\A)-gridMass (T∩A):=by
    unfold gridMass
    rw [toggle_sum_delta A T (fun d=>(1:ℚ)/d)]
    ring
  rw [he]
  apply bounded_toggle_mass (T\A) (T∩A) a K ha
  · exact fun d hd=>hT d (Finset.mem_sdiff.mp hd).1
  · exact fun d hd=>hT d (Finset.mem_inter.mp hd).1
  rw [Finset.card_sdiff_add_card_inter]
  exact hc

/-- A reserve margin larger than the sweep mass budget preserves
its interior target even after every high layer has been repaired. -/
theorem toggle_residual_interior (A T R:Finset ℕ) (a K:ℕ) (δ:ℚ)
    (ha:0<a) (hT:∀ d∈T,a≤d) (hc:T.card≤K)
    (hl:δ*gridMass R+(K:ℚ)/a≤1-gridMass A)
    (hu:1-gridMass A≤(1-δ)*gridMass R-(K:ℚ)/a):
    δ*gridMass R≤1-gridMass (toggleSites A T) ∧
      1-gridMass (toggleSites A T)≤(1-δ)*gridMass R := by
  have hb:=abs_le.mp (toggle_mass_budget T A a K ha hT hc)
  constructor <;> linarith

/-- Provided the reserve is disjoint from all repairs, its odd
neighbors are unaffected. This is the exact gap compatibility
condition used in the constructive two-stage approach. -/
theorem reserve_neighbors_survive (A T R:Finset ℕ)
    (hd:Disjoint T R) (ht:∀ d∈T,d%2=0)
    (hr:∀ d∈R,0<d∧d%2=0∧d-1∈A∧d+1∈A):
    ∀ d∈R,d-1∈toggleSites A T∧d+1∈toggleSites A T ∧
      (d∈toggleSites A T↔d∈A) := by
  intro d hd'
  obtain ⟨h0,hpar,hl,hu⟩:=hr d hd'
  have hguard:∀ x:ℕ,x%2=1→x∉T:=by
    intro x h hx;have :=ht x hx;omega
  have hkeep:∀ x∈A,x∉T→x∈toggleSites A T:=by
    intro x hx hn
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hn⟩)
  have hno:d∉T:=fun h=>Finset.disjoint_left.mp hd h hd'
  refine ⟨hkeep _ hl (hguard _ (by omega)),hkeep _ hu (hguard _ (by omega)),?_⟩
  simp [toggleSites,hno]
#print axioms toggle_mass_budget
#print axioms toggle_residual_interior
#print axioms reserve_neighbors_survive
end Erdos287
