import MixedRadixProtectedPairs
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def mrA : Finset ℕ := Finset.Icc 100 730 \ {653,659,661,673,677,683,691,701,709,719,727,729}
def mrP : Finset ℕ := {104,110,112,120,126,140,144,154,156,168,176,182,198,208,210,220,234,240,252,260,264,280,286,308,312,330,336,352,364,390,396,416,420,440,462,468,504,520,528,546,560,572,616,624}
def mrPairs : List (ℕ×ℕ) := [(110,560),(144,468),(120,220),(126,234),(140,240),(168,208),(198,252),(210,260),(104,112),(396,504),(280,330),(420,520),(352,416),(462,572),(390,440),(264,286),(336,364),(176,182),(154,156),(528,546),(308,312),(616,624)]
def mrWeight (z:ℕ×ℕ) : ℕ := ((1441440/z.1)-(1441440/z.2))/30

theorem mr_geometry : compactGapSafe mrA 100 730 := by
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  intro d hd hM
  have h : ∀ i : Fin 631, i.val+100 ∈ mrA ∨ i.val+101 ∈ mrA := by decide +kernel
  have hval := h ⟨d-100,by omega⟩
  have he : d-100+100=d := by omega
  have he' : d-100+101=d+1 := by omega
  simpa [he,he'] using hval

theorem mr_high : Nat.lcmUpto 730/Nat.lcmUpto 650 ∣ ∑ d∈mrA,Nat.lcmUpto 730/d := by decide +kernel

theorem mr_power : ∀ d∈mrP,boundedPrimePowers d 650 := by
  intro d hd
  have h : d ≤ 624 := by
    have h' : ∀ n∈mrP,n ≤ 624 := by decide +kernel
    exact h' d hd
  have h0 : ∀ n∈mrP,0 < n := by decide +kernel
  exact small_factor_power_bound d 650 (h0 d hd) (by omega)

theorem mr_disjoint : (↑mrPairs.toFinset:Set (ℕ×ℕ)).PairwiseDisjoint
    (fun z=>({z.1,z.2}:Finset ℕ)) := by
  intro x hx y hy hne
  have h : ∀ x∈mrPairs.toFinset,∀ y∈mrPairs.toFinset,
      x≠y → Disjoint ({x.1,x.2}:Finset ℕ) {y.1,y.2} := by decide +kernel
  exact h x hx y hy hne

theorem mr_complete : digitComplete (mrPairs.map fun z=>(mrWeight z,1)) := by
  simp [mrPairs, mrWeight, digitComplete, digitSpan]

theorem mr_span : digitSpan (mrPairs.map fun z=>(mrWeight z,1))=1440 := by decide +kernel

theorem mr_weights : ∀ z∈mrPairs.toFinset,(1:ℚ)/z.1-1/z.2=mrWeight z*(1/48048:ℚ) := by decide +kernel

theorem mr_exact (t:ℕ) (ht:t ≤ 1440) :
    ∃ S⊆mrA,compactGapSafe S 100 730∧
      (Nat.lcmUpto 730/Nat.lcmUpto 650∣∑ d∈S,Nat.lcmUpto 730/d)∧
      (∑ d∈S,(1:ℚ)/d)=(∑ d∈mrA,(1:ℚ)/d)-(∑ z∈mrPairs.toFinset,(1:ℚ)/z.2)-t*(1/48048:ℚ) := by
  apply protected_mixed_radix mrA mrP mrPairs mrWeight (1/48048) 730 650 100
    (by decide) (by decide) (by decide +kernel) mr_geometry (by decide +kernel)
    (by decide +kernel) mr_power mr_high (by decide +kernel) mr_disjoint
    (by decide +kernel) mr_complete mr_weights t
  rw [mr_span]
  exact ht

#print axioms mr_exact
end Erdos287
