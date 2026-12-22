module
public import SubsetComplement
@[expose] public section
namespace Erdos287
/-- The total selected weight lies within the sum of positive/negative
parts of signed representatives. This can prove modular non-saturation
when the containing interval is shorter than the modulus. -/
def absSpan (ws : List Int) : Nat := (ws.map Int.natAbs).sum
theorem subset_signed_bounds (ws vs : List Int) (h : vs.Sublist ws) :
    -((absSpan ws : Nat) : Int) ≤ vs.sum ∧ vs.sum ≤ (absSpan ws : Int) := by
  induction h with
  | slnil => simp [absSpan]
  | cons w h ih =>
    simp only [absSpan,List.map_cons,List.sum_cons] at *
    exact ⟨by omega,by omega⟩
  | cons_cons w h ih =>
    simp only [absSpan,List.map_cons,List.sum_cons] at *
    have hw : -((w.natAbs : Nat) : Int) ≤ w ∧ w ≤ (w.natAbs : Int) := by omega
    exact ⟨by omega,by omega⟩
def signedLower (ws : List Int) : Int := (ws.map (fun v => min 0 v)).sum
def signedUpper (ws : List Int) : Int := (ws.map (fun v => max 0 v)).sum

theorem subset_signed_interval (ws vs : List Int) (h : vs.Sublist ws) :
    signedLower ws ≤ vs.sum ∧ vs.sum ≤ signedUpper ws := by
  induction h with
  | slnil => simp [signedLower,signedUpper]
  | cons w h ih =>
    simp only [signedLower,signedUpper,List.map_cons,List.sum_cons] at *
    have hl : min 0 w ≤ 0 := Int.min_le_left _ _
    have hu : 0 ≤ max 0 w := Int.le_max_left _ _
    exact ⟨by omega,by omega⟩
  | cons_cons w h ih =>
    simp only [signedLower,signedUpper,List.map_cons,List.sum_cons] at *
    have hl : min 0 w ≤ w := Int.min_le_right _ _
    have hu : w ≤ max 0 w := Int.le_max_right _ _
    exact ⟨by omega,by omega⟩

/-- If the entire signed range is narrower than p-1, the next residue
after the upper endpoint cannot be attained. -/
theorem short_signed_span_missing (p : Int) (hp : 0 < p) (ws vs : List Int)
    (hs : vs.Sublist ws) (hwidth : signedUpper ws-signedLower ws+1 < p) :
    vs.sum % p ≠ (signedUpper ws+1)%p := by
  intro he
  obtain ⟨hl,hu⟩ := subset_signed_interval ws vs hs
  have hd : (signedUpper ws+1-vs.sum)%p = 0 := by
    rw [Int.sub_emod,he]
    simp
  have hpos : 0 < signedUpper ws+1-vs.sum := by omega
  have hlt : signedUpper ws+1-vs.sum < p := by omega
  have hn : 0 ≤ signedUpper ws+1-vs.sum := by omega
  rw [Int.emod_eq_of_lt hn hlt] at hd
  omega
#print axioms short_signed_span_missing
#print axioms subset_signed_bounds
end Erdos287
