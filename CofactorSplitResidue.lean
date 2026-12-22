module

public import CofactorCoverage
public import ResidueDP

@[expose] public section


namespace Erdos287

/-- Record whether a subset is nonempty, and its residue. Distinguishes
an actual obstruction at residue zero from the always-present empty choice. -/
def markedResidues (p : Nat) : List Nat → List (Bool × Nat)
  | [] => [(false,0)]
  | w::ws =>
      let rs := markedResidues p ws
      rs ++ rs.map (fun u => (true,(w+u.2)%p))

theorem marked_of_sublist (p : Nat) {ws vs : List Nat} (h : vs.Sublist ws) :
    (!vs.isEmpty, vs.sum % p) ∈ markedResidues p ws := by
  induction h with
  | slnil => simp [markedResidues]
  | cons w h ih =>
    rw [markedResidues, List.mem_append]
    exact Or.inl ih
  | cons_cons w h ih =>
    rw [markedResidues, List.mem_append]
    refine Or.inr (List.mem_map.mpr ⟨_, ih, ?_⟩)
    simp only [List.isEmpty_cons,Bool.not_false,List.sum_cons,Nat.add_mod_mod]

/-- To exclude every nonempty modular choice, it suffices to compare the
marked residues of the two halves. The arithmetic checker is independent
of the interval size. -/
theorem split_residue_excludes (p A c : Nat) (left right : List Nat)
    (hcheck : ∀ u ∈ markedResidues p (left.map (fun k => A/k)),
      ∀ v ∈ markedResidues p (right.map (fun k => A/k)),
      u.1 || v.1 → (u.2+v.2)%p ≠ 0) :
    ∀ ks ∈ choices (left++right), p ∣ (ks.map (fun k => A/k)).sum → c ∉ ks := by
  intro ks hks hd hm
  obtain ⟨l,r,rfl,hl,hr⟩ := List.sublist_append_iff.mp (choices_sublist hks)
  have hu := marked_of_sublist p (hl.map (fun k => A/k))
  have hv := marked_of_sublist p (hr.map (fun k => A/k))
  have hn : (! (l.map (fun k => A/k)).isEmpty || ! (r.map (fun k => A/k)).isEmpty) = true := by
    rcases l with _ | ⟨a,l⟩
    · rcases r with _ | ⟨b,r⟩
      · simp at hm
      · rfl
    · rfl
  apply hcheck _ hu _ hv hn
  have hz := Nat.mod_eq_zero_of_dvd hd
  rw [List.map_append,nat_sum_append,Nat.add_mod] at hz
  exact hz

#print axioms split_residue_excludes
theorem marked_residue_lt (p : Nat) (hp : 0 < p) (ws : List Nat)
    (u : Bool × Nat) (hu : u ∈ markedResidues p ws) : u.2 < p := by
  induction ws with
  | nil =>
    simp only [markedResidues,List.mem_singleton] at hu
    simpa [hu] using hp
  | cons w ws ih =>
    simp only [markedResidues,List.mem_append,List.mem_map] at hu
    rcases hu with hu | ⟨v,hv,rfl⟩
    · exact ih hu
    · exact Nat.mod_lt _ hp

/-- Compare a residue with its complement rather than recomputing a sum
for every pair. Empty selections on both sides are handled separately. -/
theorem split_residue_excludes_complement (p A c : Nat) (left right : List Nat)
    (hp : 0 < p)
    (hcheck : ∀ u ∈ markedResidues p (left.map (fun k => A/k)),
      (true,(p-u.2)%p) ∉ markedResidues p (right.map (fun k => A/k)) ∧
      (u.1 → (false,(p-u.2)%p) ∉ markedResidues p (right.map (fun k => A/k)))) :
    ∀ ks ∈ choices (left++right), p ∣ (ks.map (fun k => A/k)).sum → c ∉ ks := by
  apply split_residue_excludes
  intro u hu v hv hn hz
  have hlt := marked_residue_lt p hp _ u hu
  have hrt := marked_residue_lt p hp _ v hv
  have hcomp : v.2 = (p-u.2)%p := by
    by_cases h0 : u.2=0
    · rw [h0,Nat.sub_zero,Nat.mod_self] 
      rw [h0,Nat.zero_add,Nat.mod_eq_of_lt hrt] at hz
      exact hz
    · rw [Nat.mod_eq_of_lt (by omega : p-u.2 < p)]
      have hge : p ≤ u.2+v.2 := by
        apply Nat.le_of_not_gt; intro h
        rw [Nat.mod_eq_of_lt h] at hz
        omega
      have hlt2 : u.2+v.2 < p+p := by omega
      have hh : u.2+v.2-p < p := by omega
      have hsum : (u.2+v.2)%p = (u.2+v.2-p)%p := Nat.mod_eq_sub_mod hge
      rw [hsum,Nat.mod_eq_of_lt hh] at hz
      omega
  rcases v with ⟨b,v⟩
  cases b
  · have h : u.1 = true := by simpa using hn
    apply (hcheck u hu).2 h
    simpa only [← hcomp] using hv
  · apply (hcheck u hu).1
    simpa only [← hcomp] using hv

#print axioms split_residue_excludes_complement
/-- Here the total weight is 25, greater than 17, so the simple
positive-weight bound fails. The split certifies every cofactor absent. -/
theorem split_17_example (c : Nat) :
    ∀ ks ∈ choices [1,2,3,4], 17 ∣ (ks.map (fun k : Nat => 12/k)).sum → c ∉ ks :=
  split_residue_excludes_complement 17 12 c [1,2] [3,4] (by decide) (by decide +kernel)

#print axioms split_17_example
end Erdos287
