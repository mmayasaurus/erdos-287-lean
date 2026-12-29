import ProtectedCompleteGrid
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos287

def gridExampleA : Finset ℕ := Finset.Icc 100 730 \ {601,607,613,617,619,625,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,729}
def gridExampleE1 : Finset (ℕ×ℕ) := {(112,210),(120,240),(140,336),(144,360),(150,400),(160,480),(168,560)}
def gridExampleE2 : Finset (ℕ×ℕ) := {(198,440),(200,450),(216,540)}
def gridExampleP : Finset ℕ := {112,210,120,240,140,336,144,360,150,400,160,480,168,560,198,440,200,450,216,540}
def gridExampleBase : ℚ := (∑ d∈gridExampleA,(1:ℚ)/d)-(∑ z∈gridExampleE1∪gridExampleE2,(1:ℚ)/z.2)

theorem grid_example_geometry : compactGapSafe gridExampleA 100 730 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro d hd hM
  have h : ∀ i : Fin 631, i.val+100 ∈ gridExampleA ∨ i.val+101 ∈ gridExampleA := by decide +kernel
  have hval := h ⟨d-100,by omega⟩
  have he : d-100+100=d := by omega
  have he' : d-100+101=d+1 := by omega
  simpa [he,he'] using hval

theorem grid_example_high : Nat.lcmUpto 730/Nat.lcmUpto 600 ∣ ∑ d∈gridExampleA,Nat.lcmUpto 730/d := by decide +kernel

theorem grid_example_power : ∀ d∈gridExampleP,boundedPrimePowers d 600 := by
  intro d hd
  have h : d ≤ 560 := by
    have h' : ∀ n∈gridExampleP,n ≤ 560 := by decide +kernel
    exact h' d hd
  have h0 : ∀ n∈gridExampleP,0 < n := by decide +kernel
  exact small_factor_power_bound d 600 (h0 d hd) (by omega)

theorem grid_example_disjoint : (↑(gridExampleE1∪gridExampleE2):Set (ℕ×ℕ)).PairwiseDisjoint
    (fun z=>({z.1,z.2}:Finset ℕ)) := by
  intro x hx y hy hne
  have h : ∀ x∈gridExampleE1∪gridExampleE2,∀ y∈gridExampleE1∪gridExampleE2,
      x≠y → Disjoint ({x.1,x.2}:Finset ℕ) {y.1,y.2} := by decide +kernel
  exact h x hx y hy hne

/-- Twenty-four consecutive exact corrections in genuine denominator
geometry, preserving all prime-power constraints above 600. -/
theorem grid_example_complete (t:ℤ) (ht:2 ≤ t) (ht':t ≤ 25) :
    ∃ S⊆gridExampleA,compactGapSafe S 100 730∧
      (Nat.lcmUpto 730/Nat.lcmUpto 600∣∑ d∈S,Nat.lcmUpto 730/d)∧
      (∑ d∈S,(1:ℚ)/d)=gridExampleBase-t/720 := by
  have htop : t  ≤  3*gridExampleE1.card+2*gridExampleE2.card-(3-1)*(2-1) := by
    have h1 : gridExampleE1.card=7 := by decide +kernel
    have h2 : gridExampleE2.card=3 := by decide +kernel
    simp [h1,h2]; omega
  simpa [gridExampleBase,div_eq_mul_inv] using
    protected_pair_two_grid gridExampleA gridExampleP gridExampleE1 gridExampleE2
      730 600 100 (by decide) (by decide) (by decide +kernel) grid_example_geometry
      (by decide +kernel) (by decide +kernel) grid_example_power grid_example_high
      (by decide +kernel) grid_example_disjoint (by decide +kernel)
      3 2 1 (-1) t (by decide) (by decide) (by decide) (by decide +kernel)
      (by decide +kernel) (by omega) htop ((1:ℚ)/720)
      (by decide +kernel) (by decide +kernel)

#print axioms grid_example_complete
end Erdos287
