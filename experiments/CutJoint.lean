module
public import CutCapacity
public import BlockCancellation
public import Mathlib.Tactic.Ring
@[expose] public section
namespace Erdos287

/-- Any middle block of an exact unit sum has reduced denominator dividing
    the LCM of its two cut capacities. -/
theorem middle_block_cut_budget (pre mid suf : List Nat)
    (hp : ∀ d ∈ pre, 0 < d) (hm : ∀ d ∈ mid, 0 < d)
    (hs : ∀ d ∈ suf, 0 < d) (he : unitSum (pre++mid++suf)=1) :
    (unitSum mid).den ∣ (cutLCM pre (mid++suf)).lcm (cutLCM (pre++mid) suf) := by
  have hL : (unitSum pre).den ∣ cutLCM pre (mid++suf) := by
    unfold cutLCM
    apply cut_den_divides_gcd pre (mid++suf)
    · exact listLCM_pos pre hp
    · exact listLCM_pos _ (by intro d hd; rcases List.mem_append.mp hd with h | h; exact hm d h; exact hs d h)
    · intro d hd; exact ⟨hp d hd,dvd_listLCM _ _ hd⟩
    · intro d hd
      refine ⟨?_,dvd_listLCM _ _ hd⟩
      rcases List.mem_append.mp hd with h | h
      · exact hm d h
      · exact hs d h
    · simpa [List.append_assoc] using he
  have hR : (unitSum (pre++mid)).den ∣ cutLCM (pre++mid) suf := by
    unfold cutLCM
    apply cut_den_divides_gcd (pre++mid) suf
    · exact listLCM_pos _ (by intro d hd; rcases List.mem_append.mp hd with h | h; exact hp d h; exact hm d h)
    · exact listLCM_pos _ hs
    · intro d hd
      refine ⟨?_,dvd_listLCM _ _ hd⟩
      rcases List.mem_append.mp hd with h | h
      · exact hp d h
      · exact hm d h
    · intro d hd; exact ⟨hs d hd,dvd_listLCM _ _ hd⟩
    · exact he
  have hs' : unitSum mid = unitSum (pre++mid)-unitSum pre := by
    rw [unitSum_append]
    ring
  rw [hs']
  exact Nat.dvd_trans (Rat.sub_den_dvd_lcm _ _) (by
    rw [Nat.lcm_comm]
    exact Nat.lcm_dvd (Nat.dvd_trans hL (Nat.dvd_lcm_left _ _)) (Nat.dvd_trans hR (Nat.dvd_lcm_right _ _)))

theorem middle_block_lcm_budget (pre mid suf : List Nat) (a D : Nat)
    (hp : ∀ d ∈ pre, 0 < d) (hm : ∀ d ∈ mid, 0 < d)
    (hs : ∀ d ∈ suf, 0 < d) (hn : mid.Nodup)
    (hspan : ∀ d ∈ mid, a≤d ∧ d≤a+D)
    (he : unitSum (pre++mid++suf)=1) :
    listLCM mid ∣ ((cutLCM pre (mid++suf)).lcm (cutLCM (pre++mid) suf)) *
      listLCM (List.range' 1 D) := by
  let L := listLCM mid
  let R := (unitSum mid).den
  have hdiv := reduced_den_divides_common_multiple mid L (listLCM_pos mid hm) hm
    (fun d hd => dvd_listLCM _ _ hd)
  have hR := middle_block_cut_budget pre mid suf hp hm hs he
  have hLoss := block_cancellation_loss mid a D hm hn hspan
  have hprod := Nat.mul_dvd_mul hR hLoss
  change R*(L/R) ∣ _ at hprod
  rw [Nat.mul_comm R (L/R), Nat.div_mul_cancel hdiv] at hprod
  exact hprod

#print axioms middle_block_cut_budget
#print axioms middle_block_lcm_budget
end Erdos287
