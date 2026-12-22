module

public import PrimePair

@[expose] public section

namespace Erdos287

def listLCM (xs : List Nat) := xs.foldr Nat.lcm 1

theorem dvd_listLCM (xs : List Nat) (d : Nat) (h : d ∈ xs) : d ∣ listLCM xs := by
  induction xs with
  | nil => simp at h
  | cons a ys ih =>
    change d ∣ a.lcm (listLCM ys)
    rcases List.mem_cons.mp h with rfl | hh
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (ih hh) (Nat.dvd_lcm_right _ _)

theorem listLCM_pos (xs : List Nat) (h : ∀ d ∈ xs, 0 < d) : 0 < listLCM xs := by
  induction xs with
  | nil => decide
  | cons a ys ih =>
    exact Nat.lcm_pos (h a (by simp)) (ih (fun d hd => h d (List.mem_cons_of_mem _ hd)))

theorem lcm_cofactors (k : Nat) (c : Nat) (hc : c ∈ List.range' 1 k) :
    c ∣ listLCM (List.range' 1 k) ∧ 0 < listLCM (List.range' 1 k)/c := by
  have hdiv := dvd_listLCM _ _ hc
  have hs : ∀ d ∈ List.range' 1 k, 0 < d := by
    intro d hd
    obtain ⟨_, _, e⟩ := List.mem_range'.mp hd
    omega
  exact ⟨hdiv, Nat.div_pos (Nat.le_of_dvd (listLCM_pos _ hs) hdiv) (hs c hc)⟩
end Erdos287
