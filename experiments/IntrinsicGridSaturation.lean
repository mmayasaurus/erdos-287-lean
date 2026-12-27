import IntrinsicMassGrid
open scoped BigOperators
namespace Erdos287

/-- A witnessed difference carrying a full prime-power layer forces that
layer into every intrinsic mass grid, independent of its reference. -/
theorem mass_grid_contains_difference (m:Finset ℚ) (r x y:ℚ) (hx:x∈m) (hy:y∈m) :
    (x-y).den∣massDifferenceGrid m r := by
  have hx':(x-r).den∣massDifferenceGrid m r:=Finset.dvd_lcm hx
  have hy':(y-r).den∣massDifferenceGrid m r:=Finset.dvd_lcm hy
  have he:x-y=(x-r)-(y-r):=by ring
  rw [he]
  exact (Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd hx' hy')

theorem mass_grid_saturates (m:Finset ℚ) (r:ℚ) (C:ℕ)
    (hupper:∀ x∈m,(x-r).den∣C)
    (hlower:∀ q:ℕ,q.Prime→∀ e:ℕ,q^e∣C→
      ∃ x∈m,∃ y∈m,q^e∣(x-y).den) :
    massDifferenceGrid m r=C := by
  have hu:massDifferenceGrid m r∣C:=Finset.lcm_dvd hupper
  apply Nat.dvd_antisymm hu
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
  intro q e hq he
  obtain ⟨x,hx,y,hy,h⟩:=hlower q hq e he
  exact h.trans (mass_grid_contains_difference m r x y hx hy)

#print axioms mass_grid_contains_difference
#print axioms mass_grid_saturates
end Erdos287
