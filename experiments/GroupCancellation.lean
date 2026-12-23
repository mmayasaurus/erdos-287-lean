module
public import TripleCancellation
@[expose] public section
namespace Erdos287

theorem listLCM_dvd_of_cover (xs : List Nat) (N : Nat)
    (h : ∀ d ∈ xs, d ∣ N) : listLCM xs ∣ N := by
  induction xs with
  | nil => simp [listLCM]
  | cons a tail ih =>
    change a.lcm (listLCM tail) ∣ N
    exact Nat.lcm_dvd (h a (by simp)) (ih (fun d hd => h d (by simp [hd])))

/-- Uniform cancellation budgets do not compound across a grouping:
    the total LCM of the original denominators divides the common
    budget times the LCM of the grouped reduced denominators. -/
theorem group_loss_uniform (blocks : List (List Nat)) (C : Nat)
    (hp : ∀ b ∈ blocks, ∀ d ∈ b, 0 < d)
    (hbudget : ∀ b ∈ blocks, listLCM b / (unitSum b).den ∣ C) :
    listLCM blocks.flatten ∣ C * listLCM (blocks.map (fun b => (unitSum b).den)) := by
  let R := listLCM (blocks.map (fun b => (unitSum b).den))
  apply listLCM_dvd_of_cover
  intro d hd
  obtain ⟨b,hb,hd⟩ := List.mem_flatten.mp hd
  have hL := listLCM_pos b (hp b hb)
  have hdiv := reduced_den_divides_common_multiple b _ hL (hp b hb)
    (fun x hx => dvd_listLCM b x hx)
  have hr : (unitSum b).den ∣ R := dvd_listLCM _ _ (List.mem_map.mpr ⟨b,hb,rfl⟩)
  have hh := Nat.mul_dvd_mul (hbudget b hb) hr
  rw [Nat.div_mul_cancel hdiv] at hh
  exact Nat.dvd_trans (dvd_listLCM b d hd) hh

/-- Triple compression incurs at most a single global factor of three. -/
theorem triple_group_loss (blocks : List (List Nat))
    (h : ∀ b ∈ blocks, ∃ a g k : Nat, 0 < a ∧
        (0 < g ∧ g ≤ 2) ∧ (0 < k ∧ k ≤ 2) ∧ b = [a,a+g,a+g+k]) :
    listLCM blocks.flatten ∣ 3 * listLCM (blocks.map (fun b => (unitSum b).den)) := by
  apply group_loss_uniform
  · intro b hb d hd
    obtain ⟨a,g,k,ha,hg,hk,rfl⟩ := h b hb
    simp at hd
    rcases hd with rfl | rfl | rfl <;> omega
  · intro b hb
    obtain ⟨a,g,k,ha,hg,hk,rfl⟩ := h b hb
    exact triple_loss_div_three a g k ha hg hk

#print axioms triple_group_loss
#print axioms group_loss_uniform
end Erdos287
