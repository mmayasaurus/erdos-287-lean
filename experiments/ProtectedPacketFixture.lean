import ProtectedPacketRadix
import MixedRadixProtectedFixture
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def ppPairs : List (ℕ×ℕ) := [(10,0),(9,0),(8,0),(7,0),(6,0),(5,0),(4,0),(3,0),(2,0),(1,0),(0,0)]
def ppU (z:ℕ×ℕ) : Finset ℕ := match z.1 with
  | 0 => {350,448}
  | 1 => {224,300}
  | 2 => {200,546}
  | 3 => {252,400}
  | 4 => {260,280}
  | 5 => {160,462}
  | 6 => {416,420}
  | 7 => {126,286}
  | 8 => {336,468}
  | 9 => {320,600}
  | 10 => {112,624}
  | _ => ∅
def ppV (z:ℕ×ℕ) : Finset ℕ := match z.1 with
  | 0 => {390,396}
  | 1 => {198,364}
  | 2 => {192,616}
  | 3 => {220,520}
  | 4 => {176,576}
  | 5 => {150,572}
  | 6 => {308,650}
  | 7 => {104,550}
  | 8 => {330,480}
  | 9 => {312,630}
  | 10 => {130,352}
  | _ => ∅
def ppWeight (z:ℕ×ℕ) : ℕ := match z.1 with
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 6
  | 7 => 8
  | 8 => 10
  | 9 => 11
  | 10 => 30
  | _ => 0
def ppP : Finset ℕ := {104,112,126,130,150,160,176,192,198,200,220,224,252,260,280,286,300,308,312,320,330,336,350,352,364,390,396,400,416,420,448,462,468,480,520,546,550,572,576,600,616,624,630,650}

theorem pp_complete : digitComplete (ppPairs.map fun z=>(ppWeight z,1)) := by
  simp [ppPairs,ppWeight,digitComplete,digitSpan]
theorem pp_span : digitSpan (ppPairs.map fun z=>(ppWeight z,1))=86 := by decide +kernel
theorem pp_weights : ∀ z∈ppPairs.toFinset,
    (∑ d∈ppV z,(1:ℚ)/d)-(∑ d∈ppU z,(1:ℚ)/d)=ppWeight z*(1/14414400:ℚ) := by decide +kernel
theorem pp_power : ∀ d∈ppP,boundedPrimePowers d 650 := by
  intro d hd
  have h : ∀ n∈ppP,0 < n∧n ≤ 650 := by decide +kernel
  exact small_factor_power_bound d 650 (h d hd).1 (h d hd).2
theorem pp_disjoint : (↑ppPairs.toFinset:Set (ℕ×ℕ)).PairwiseDisjoint
    (fun z=>ppU z∪ppV z) := by
  intro x hx y hy hne
  have h : ∀ x∈ppPairs.toFinset,∀ y∈ppPairs.toFinset,
      x≠y → Disjoint (ppU x∪ppV x) (ppU y∪ppV y) := by decide +kernel
  exact h x hx y hy hne
theorem pp_exact (t:ℕ) (ht:t ≤ 86) :
    ∃ S⊆mrA,compactGapSafe S 100 730∧
      (Nat.lcmUpto 730/Nat.lcmUpto 650∣∑ d∈S,Nat.lcmUpto 730/d)∧
      (∑ d∈S,(1:ℚ)/d)=(∑ d∈mrA,(1:ℚ)/d)-(∑ z∈ppPairs.toFinset,∑ d∈ppU z,(1:ℚ)/d)-t*(1/14414400:ℚ) := by
  apply protected_packet_radix mrA ppP ppPairs ppWeight ppU ppV (1/14414400) 730 650 100
    (by decide) (by decide) (by decide +kernel) mr_geometry (by decide +kernel)
    (by decide +kernel) pp_power mr_high (by decide +kernel) pp_disjoint
    (by decide +kernel) pp_complete pp_weights t
  rw [pp_span]
  exact ht

#print axioms pp_exact
end Erdos287
