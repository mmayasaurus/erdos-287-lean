import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- At least two unit steps remove the parity restriction on the start
of an adjacent swap. Every interior adjacent pair is reachable. -/
theorem surplus_switch_starts (U H d : ℕ)
    (hU : 2 ≤ U) (hH : 1 ≤ H) (hd : d ≤ U+2*H-3) :
    ∃ h < H, ∃ t < U, d = 2*h+t := by
  let h := min (d/2) (H-1)
  have hh : h < H := by dsimp [h]; omega
  have hl : 2*h ≤ d := by dsimp [h]; omega
  have ht : d-2*h < U := by
    dsimp [h]
    omega
  exact ⟨h,hh,d-2*h,ht,by omega⟩

theorem switch_start_bounds (U H h t : ℕ) (hh : h<H) (ht : t<U) :
    2*h+t ≤ U+2*H-3 := by omega

/-- Exact generator set for a segment with a nonminimal surplus count. -/
theorem surplus_switch_set (U H : ℕ) (hU : 2 ≤ U) (hH : 1 ≤ H) (d : ℕ) :
    (∃ h < H, ∃ t < U, d=2*h+t) ↔ d ≤ U+2*H-3 := by
  constructor
  · rintro ⟨h,hh,t,ht,rfl⟩
    exact switch_start_bounds U H h t hh ht
  · exact surplus_switch_starts U H d hU hH

/-- The sole unit gap gives only the alternating adjacent starts. -/
theorem min_odd_switch_set (H d : ℕ) :
    (∃ h < H, ∃ t < 1, d=2*h+t) ↔ ∃ h < H, d=2*h := by
  constructor
  · rintro ⟨h,hh,t,ht,hd⟩
    exact ⟨h,hh,by omega⟩
  · rintro ⟨h,hh,rfl⟩
    exact ⟨h,hh,0,by omega,by omega⟩

#print axioms surplus_switch_set
#print axioms min_odd_switch_set
end Erdos287
