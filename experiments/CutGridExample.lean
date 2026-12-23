module
public import CutGridCoset
@[expose] public section
namespace Erdos287

/-- An abstract two-cut example: each individual lattice intersects its
    real interval, but no compatible point satisfies both. -/
theorem toy_grid_separate_possible :
    ∃ u v : Rat, (6/25:Rat)≤u ∧ u≤17/50 ∧ u.den ∣ 3 ∧
      (6/25:Rat)+7/12≤v ∧ v≤(17/50:Rat)+7/12 ∧ v.den ∣ 8 := by
  exact ⟨1/3,7/8,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem toy_grid_joint_impossible :
    ¬ ∃ u : Rat, (6/25:Rat)≤u ∧ u≤17/50 ∧ u.den ∣ 3 ∧
      (u+7/12).den ∣ 8 := by
  rintro ⟨u,hlo,hhi,h3,h8⟩
  have hu : u=1/3 := by
    have hd : (u-(1/3:Rat)).den ∣ 3 := Nat.dvd_trans
      (Rat.sub_den_dvd_lcm u (1/3:Rat))
      (Nat.lcm_dvd h3 (by decide +kernel))
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hd' : ((1/3:Rat)-u).den ∣ 3 := Nat.dvd_trans
        (Rat.sub_den_dvd_lcm (1/3:Rat) u)
        (Nat.lcm_dvd (by decide +kernel) h3)
      have hg := positive_rational_grid_mass _ 3 (sub_pos.mpr h) hd' (by decide +kernel)
      norm_num at hg hlo
      linarith
    · have hg := positive_rational_grid_mass _ 3 (sub_pos.mpr h) hd (by decide +kernel)
      norm_num at hg hhi
      linarith
  rw [hu] at h8
  exact (by decide +kernel : ¬ ((1/3:Rat)+7/12).den ∣ 8) h8

#print axioms toy_grid_separate_possible
#print axioms toy_grid_joint_impossible
end Erdos287
