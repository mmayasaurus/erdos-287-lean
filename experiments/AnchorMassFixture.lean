module
public import AnchorMassMinimum
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

/-- Synthetic omitted sites 5,8 force anchors 4,6,7,9,18.
For these fixed anchors the minimal mass is already greater than one.
This is a regression fixture, not a claim of arithmetic absence of 5 or 8. -/
theorem anchor_fixture_mass : anchorMinMass 4 6 + anchorMinMass 6 7 +
    anchorMinMass 7 9 + anchorMinMass 9 18 - (1:ℚ)/6 - 1/7 - 1/9 =
    (346981:ℚ)/340340 := by decide +kernel

theorem anchor_fixture_exclusion
    (A B C : List Nat)
    (hA : smallGaps (4::(A++[6]))) (hB : smallGaps (6::(B++[7])))
    (hC : smallGaps (7::(C++[9])))
    (D : List Nat) (hD : smallGaps (9::(D++[18])))
    (hpA : ∀ d∈4::(A++[6]),0<d)
    (hpB : ∀ d∈6::(B++[7]),0<d)
    (hpC : ∀ d∈7::(C++[9]),0<d)
    (hpD : ∀ d∈9::(D++[18]),0<d) :
    1<unitSum (4::A++6::B++7::C++9::(D++[18])) := by
  have h1 := anchor_min_mass_lower 4 6 (A++[6]) (by decide) hpA hA (by simp)
  have h2 := anchor_min_mass_lower 6 7 (B++[7]) (by decide) hpB hB (by simp)
  have h3 := anchor_min_mass_lower 7 9 (C++[9]) (by decide) hpC hC (by simp)
  have h4 := anchor_min_mass_lower 9 18 (D++[18]) (by decide) hpD hD (by simp)
  have hf := anchor_fixture_mass
  have hf' : (1:ℚ)<346981/340340 := by norm_num
  simp only [unitSum,List.map_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_append,List.sum_nil] at *
  linarith

#print axioms anchor_fixture_mass
#print axioms anchor_fixture_exclusion
end Erdos287
