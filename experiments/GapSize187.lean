module
public import GapSizeResidue
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def d187 : Nat := 233398525209048950364126761403658816544333459669051688264166752003070906265328000
def w187 (d : Nat) : Nat :=
  let r := (d187/d)%37
  r + 37*((164+163-r)*141%163)
theorem w187_valid : ∀ d∈List.range' 27 161, w187 d%37=(d187/d)%37 ∧ w187 d%163=1%163 := by decide +kernel
theorem d187_valid : ∀ d∈List.range' 27 161,d∣d187 := by decide +kernel

theorem band187Check :
    ∀ n : Fin 162, sizeMinMass 27 187 n.val≤1 → 1≤sizeMaxMass 27 187 n.val →
        n.val=82 ∨ n.val=83 := by
  intro n
  fin_cases n <;> decide +kernel

theorem gap_size_27_187 (ys : List Nat) (h : Counterexample (27::ys))
    (hl : (27::ys).getLast (by simp)=187) : False := by
  apply gap_size_residue_exclusion 27 187 37 163 d187 w187 ys (by decide) (by decide) (by decide)
    (by decide) (by decide) h hl (by decide +kernel) d187_valid w187_valid
  intro n hlo hhi t ht hs
  rcases band187Check n hlo hhi with hn|hn
  · have hv : t.val=5624 := by
      have hlt := t.isLt
      rw [hn] at hs
      omega
    rw [hv]
    decide +kernel
  · have hv : t.val=4810 := by
      have hlt := t.isLt
      rw [hn] at hs
      omega
    rw [hv]
    decide +kernel
#print axioms gap_size_27_187
end Erdos287
