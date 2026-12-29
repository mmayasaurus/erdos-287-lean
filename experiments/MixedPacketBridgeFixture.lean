import ProtectedPacketRadix
import MixedRadixProtectedFixture
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def mbPairs : List (ℕ×ℕ) := [(18,0),(17,0),(16,0),(15,0),(14,0),(13,0),(12,0),(11,0),(10,0),(9,0),(8,0),(7,0),(6,0),(5,0),(4,0),(3,0),(2,0),(1,0),(0,0)]
def mbU (z:ℕ×ℕ) : Finset ℕ := match z.1 with
  | 0 => {260,540}
  | 1 => {400,630}
  | 2 => {224,300}
  | 3 => {462,480}
  | 4 => {308,440}
  | 5 => {280,550}
  | 6 => {264,600}
  | 7 => {210,616}
  | 8 => {180,330}
  | 9 => {156,270}
  | 10 => {220,560}
  | 11 => {126,390}
  | 12 => {108,360}
  | 13 => {176,200}
  | 14 => {132,572}
  | 15 => {468}
  | 16 => {168}
  | 17 => {140}
  | 18 => {120}
  | _ => ∅
def mbV (z:ℕ×ℕ) : Finset ℕ := match z.1 with
  | 0 => {350,352}
  | 1 => {416,594}
  | 2 => {198,364}
  | 3 => {378,624}
  | 4 => {312,432}
  | 5 => {286,528}
  | 6 => {288,504}
  | 7 => {240,450}
  | 8 => {150,520}
  | 9 => {182,216}
  | 10 => {208,650}
  | 11 => {160,234}
  | 12 => {110,336}
  | 13 => {112,546}
  | 14 => {144,396}
  | 15 => {420}
  | 16 => {154}
  | 17 => {130}
  | 18 => {104}
  | _ => ∅
def mbWeight (z:ℕ×ℕ) : ℕ := match z.1 with
  | 0 => 1
  | 1 => 1
  | 2 => 3
  | 3 => 5
  | 4 => 10
  | 5 => 18
  | 6 => 39
  | 7 => 78
  | 8 => 84
  | 9 => 220
  | 10 => 324
  | 11 => 495
  | 12 => 650
  | 13 => 1692
  | 14 => 3150
  | 15 => 5280
  | 16 => 11700
  | 17 => 11880
  | 18 => 27720
  | _ => 0
def mbP : Finset ℕ := {104,108,110,112,120,126,130,132,140,144,150,154,156,160,168,176,180,182,198,200,208,210,216,220,224,234,240,260,264,270,280,286,288,300,308,312,330,336,350,352,360,364,378,390,396,400,416,420,432,440,450,462,468,480,504,520,528,540,546,550,560,572,594,600,616,624,630,650}

theorem mb_complete : digitComplete (mbPairs.map fun z=>(mbWeight z,1)) := by
  simp [mbPairs,mbWeight,digitComplete,digitSpan]
theorem mb_span : digitSpan (mbPairs.map fun z=>(mbWeight z,1))=63350 := by decide +kernel
theorem mb_weights : ∀ z∈mbPairs.toFinset,
    (∑ d∈mbV z,(1:ℚ)/d)-(∑ d∈mbU z,(1:ℚ)/d)=mbWeight z*(1/21621600:ℚ) := by decide +kernel
theorem mb_power : ∀ d∈mbP,boundedPrimePowers d 650 := by
  intro d hd
  have h : ∀ n∈mbP,0 < n∧n ≤ 650 := by decide +kernel
  exact small_factor_power_bound d 650 (h d hd).1 (h d hd).2
theorem mb_disjoint : (↑mbPairs.toFinset:Set (ℕ×ℕ)).PairwiseDisjoint
    (fun z=>mbU z∪mbV z) := by
  intro x hx y hy hne
  have h : ∀ x∈mbPairs.toFinset,∀ y∈mbPairs.toFinset,
      x≠y → Disjoint (mbU x∪mbV x) (mbU y∪mbV y) := by decide +kernel
  exact h x hx y hy hne
theorem mb_exact (t:ℕ) (ht:t ≤ 63350) :
    ∃ S⊆mrA,compactGapSafe S 100 730∧
      (Nat.lcmUpto 730/Nat.lcmUpto 650∣∑ d∈S,Nat.lcmUpto 730/d)∧
      (∑ d∈S,(1:ℚ)/d)=(∑ d∈mrA,(1:ℚ)/d)-(∑ z∈mbPairs.toFinset,∑ d∈mbU z,(1:ℚ)/d)-t*(1/21621600:ℚ) := by
  apply protected_packet_radix mrA mbP mbPairs mbWeight mbU mbV (1/21621600) 730 650 100
    (by decide) (by decide) (by decide +kernel) mr_geometry (by decide +kernel)
    (by decide +kernel) mb_power mr_high (by decide +kernel) mb_disjoint
    (by decide +kernel) mb_complete mb_weights t
  rw [mb_span]
  exact ht
theorem mb_same_count : ∀ z∈mbPairs.toFinset,(mbU z).card=(mbV z).card := by decide +kernel
#print axioms mb_exact
#print axioms mb_same_count
end Erdos287
