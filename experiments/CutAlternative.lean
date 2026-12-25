module
public import CutSupportBarrier
public import Mathlib.Tactic
@[expose] public section
namespace Erdos287

/-- Two alternative middle sums completing one must differ on the
LCM grid of the left and right bounds, even if their incoming
numerators differ. -/
theorem alternative_mass_grid (A B : ℕ) (u v l₁ l₂ r₁ r₂ : Rat)
    (hl₁ : l₁.den∣A) (hl₂ : l₂.den∣A)
    (hr₁ : r₁.den∣B) (hr₂ : r₂.den∣B)
    (h₁ : l₁+u+r₁=1) (h₂ : l₂+v+r₂=1) :
    (u-v).den∣A.lcm B := by
  have hleft : (l₂-l₁).den∣A := dvd_trans (Rat.sub_den_dvd_lcm _ _) (Nat.lcm_dvd hl₂ hl₁)
  have hright : (r₂-r₁).den∣B := dvd_trans (Rat.sub_den_dvd_lcm _ _) (Nat.lcm_dvd hr₂ hr₁)
  have hsum : u-v=(l₂-l₁)+(r₂-r₁) := by linarith
  rw [hsum]
  exact dvd_trans (Rat.add_den_dvd_lcm _ _) (Nat.lcm_dvd
    (dvd_trans hleft (Nat.dvd_lcm_left _ _)) (dvd_trans hright (Nat.dvd_lcm_right _ _)))

/-- Two short alternative branches are incompatible whenever their
exact rational difference does not fit the common boundary grid. -/
theorem alternative_mass_exclusive (A B : ℕ) (u v l₁ l₂ r₁ r₂ : Rat)
    (hl₁ : l₁.den∣A) (hl₂ : l₂.den∣A)
    (hr₁ : r₁.den∣B) (hr₂ : r₂.den∣B)
    (hbad : ¬(u-v).den∣A.lcm B)
    (h₁ : l₁+u+r₁=1) :
    l₂+v+r₂≠1 := by
  intro h₂
  exact hbad (alternative_mass_grid A B u v l₁ l₂ r₁ r₂ hl₁ hl₂ hr₁ hr₂ h₁ h₂)

/-- Adjacent denominator grids can pass even when a two-step
increment cannot land on the joint endpoint grid. -/
theorem adjacent_grid_not_sufficient :
    10∣(2:ℕ).lcm 10 ∧ 11∣(10:ℕ).lcm 22 ∧
    ¬ ((1:Rat)/10+1/11).den∣(2:ℕ).lcm 22 := by decide +kernel

#print axioms alternative_mass_grid
#print axioms alternative_mass_exclusive
#print axioms adjacent_grid_not_sufficient
end Erdos287

namespace Erdos287
theorem adjacent_reciprocal_diff_den (d : ℕ) (hd : 0<d) :
    ((1:Rat)/(d:Rat)-1/(d+1:ℕ)).den=d*(d+1) := by
  have hdq : (d:Rat)≠0 := by exact_mod_cast hd.ne'
  have hdq' : ((d+1:ℕ):Rat)≠0 := by positivity
  have h : (1:Rat)/(d:Rat)-1/(d+1:ℕ)=1/((d*(d+1):ℕ):Rat) := by
    push_cast
    field_simp [hdq]
    ring
  rw [h,one_div,Rat.inv_natCast_den_of_pos (by positivity)]
#print axioms adjacent_reciprocal_diff_den
end Erdos287

namespace Erdos287
theorem adjacent_swap_exclusive (A B d : ℕ) (hd : 0<d)
    (l₁ l₂ r₁ r₂ C : Rat)
    (hl₁ : l₁.den∣A) (hl₂ : l₂.den∣A)
    (hr₁ : r₁.den∣B) (hr₂ : r₂.den∣B)
    (hbad : ¬d*(d+1)∣A.lcm B)
    (h₁ : l₁+(C+1/(d:Rat))+r₁=1) :
    l₂+(C+1/(d+1:ℕ))+r₂≠1 := by
  apply alternative_mass_exclusive A B _ _ l₁ l₂ r₁ r₂ hl₁ hl₂ hr₁ hr₂ _ h₁
  have h : (C+1/(d:Rat))-(C+1/(d+1:ℕ))=1/(d:Rat)-1/(d+1:ℕ) := by ring
  rwa [h,adjacent_reciprocal_diff_den d hd]
#print axioms adjacent_swap_exclusive
end Erdos287
