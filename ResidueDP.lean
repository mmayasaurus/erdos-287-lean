module

public import CofactorResidue

@[expose] public section


namespace Erdos287

def unionNat (xs ys : List Nat) : List Nat :=
  ys.foldl (fun acc n => if n ∈ acc then acc else n::acc) xs

theorem mem_unionNat {a : Nat} {xs ys : List Nat} :
    a ∈ unionNat xs ys ↔ a ∈ xs ∨ a ∈ ys := by
  induction ys generalizing xs with
  | nil => simp [unionNat]
  | cons b bs ih =>
    change a ∈ unionNat (if b ∈ xs then xs else b::xs) bs ↔ _
    rw [ih]
    by_cases hb : b ∈ xs
    · simp only [if_pos hb, List.mem_cons]
      constructor
      · intro h
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · intro h
        rcases h with h | h | h
        · exact Or.inl h
        · exact Or.inl (h.symm ▸ hb)
        · exact Or.inr h
    · simp only [if_neg hb, List.mem_cons]
      simp only [or_assoc, or_left_comm]

/-- Keep only the distinct residues attainable by a subset, instead
of storing the subsets themselves. -/
def reachableResidues (p : Nat) : List Nat → List Nat
  | [] => [0]
  | w::ws =>
      let rs := reachableResidues p ws
      unionNat rs (rs.map (fun u => (w+u)%p))

theorem reachable_of_sublist (p : Nat) {ws vs : List Nat} (h : vs.Sublist ws) :
    vs.sum % p ∈ reachableResidues p ws := by
  induction h with
  | slnil => simp [reachableResidues]
  | cons w h ih =>
    rw [reachableResidues, mem_unionNat]
    exact Or.inl ih
  | cons_cons w h ih =>
    rw [reachableResidues, mem_unionNat]
    refine Or.inr (List.mem_map.mpr ⟨_, ih, ?_⟩)
    simp only [List.sum_cons, Nat.add_mod_mod]

/-- The residue sets are exact: each stored residue has a realizing subset. -/
theorem sublist_of_reachable (p : Nat) {ws : List Nat} {r : Nat}
    (h : r ∈ reachableResidues p ws) : ∃ vs : List Nat, vs.Sublist ws ∧ vs.sum % p = r := by
  induction ws generalizing r with
  | nil =>
    have h0 : r = 0 := by simpa [reachableResidues] using h
    exact ⟨[], List.Sublist.slnil, by simp [h0]⟩
  | cons w ws ih =>
    rw [reachableResidues, mem_unionNat] at h
    rcases h with h | h
    · obtain ⟨v, hv, he⟩ := ih h
      exact ⟨v, List.Sublist.cons _ hv, he⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      obtain ⟨v,hv,he⟩ := ih hu
      exact ⟨w::v, List.Sublist.cons_cons _ hv, by simp only [List.sum_cons, ← he, Nat.add_mod_mod]⟩

theorem choices_sublist {xs ys : List Nat} (h : ys ∈ choices xs) :
    ys.Sublist xs := by
  induction xs generalizing ys with
  | nil => simpa [choices] using h
  | cons a xs ih =>
    simp only [choices, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨zs, hz, rfl⟩
    · exact List.Sublist.cons _ (ih h)
    · exact List.Sublist.cons_cons _ (ih hz)

private theorem sum_with_erase (f : Nat → Nat) (c : Nat) {xs : List Nat}
    (h : c ∈ xs) : (xs.map f).sum = f c + ((xs.erase c).map f).sum := by
  induction xs with
  | nil => simp at h
  | cons d ds ih =>
    by_cases e : d=c
    · simp [e]
    · have h' : c ∈ ds := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      have he : ¬(d == c) := by simpa using e
      rw [List.erase_cons_tail he, List.map_cons, List.sum_cons, ih h']
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Test one label by computing residues without it. -/
theorem omit_cofactor_via_dp (p A c : Nat) (cs : List Nat)
    (hcheck : ∀ u ∈ reachableResidues p ((cs.erase c).map (fun d => A/d)),
      (A/c+u)%p ≠ 0) :
    ∀ ks ∈ choices cs, p ∣ (ks.map (fun d => A/d)).sum → c ∉ ks := by
  intro ks hk hdiv hmem
  have hs := choices_sublist hk
  have hr := reachable_of_sublist p ((hs.erase c).map (fun d => A/d))
  have hz := Nat.mod_eq_zero_of_dvd hdiv
  rw [sum_with_erase (fun d => A/d) c hmem, ← Nat.add_mod_mod] at hz
  exact hcheck _ hr hz

theorem cofactor_residue_dp_example :
    ∀ ks ∈ choices (List.range' 1 6),
      31 ∣ (ks.map (fun d => 60/d)).sum → 6 ∉ ks :=
  omit_cofactor_via_dp 31 60 6 _ (by decide +kernel)

#print axioms reachable_of_sublist
#print axioms sublist_of_reachable
#print axioms omit_cofactor_via_dp
end Erdos287
