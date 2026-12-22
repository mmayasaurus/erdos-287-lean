module
public import ResidueDP
@[expose] public section
namespace Erdos287
/-- A row's optional weights can accommodate every requested sum if their
subset residues fill the entire modulus. -/
theorem saturated_optional_support (p : Nat) (hp : 0 < p)
    (ws : List Nat) (k : Nat)
    (hs : ∀ r, r < p → r ∈ reachableResidues p ws) :
    ∃ vs : List Nat, vs.Sublist ws ∧ p ∣ k + vs.sum := by
  let r := (p-k%p)%p
  have hr : r < p := Nat.mod_lt _ hp
  obtain ⟨vs,hsub,he⟩ := sublist_of_reachable p (hs r hr)
  refine ⟨vs,hsub,Nat.dvd_iff_mod_eq_zero.mpr ?_⟩
  rw [Nat.add_mod, he]
  dsimp [r]
  have hk := Nat.mod_lt k hp
  by_cases h : k%p = 0
  · simp [h]
  · have hlt : p-k%p < p := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hh : k%p + (p-k%p) = p := by omega
    rw [hh,Nat.mod_self]
#print axioms saturated_optional_support
end Erdos287
