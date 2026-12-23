module
public import SupportSaturation
@[expose] public section
namespace Erdos287
/-- Scaling all weights of a saturated collection by an invertible
coefficient preserves the ability to cancel any requested sum.
This is stated with an explicit modular inverse witness. -/
theorem scaled_reserve_cancels (p d inv target : Nat) (ws : List Nat)
    (hp : 0<p) (hinv : (d*inv)%p=1%p)
    (hfull : ∀ r, r<p → r∈reachableResidues p ws) :
    ∃ vs : List Nat, vs.Sublist ws ∧ p∣target+d*vs.sum := by
  obtain ⟨vs,hsub,hvd⟩ := saturated_optional_support p hp ws (inv*target) hfull
  refine ⟨vs,hsub,?_⟩
  have h : p∣d*(inv*target+vs.sum) := by
    obtain ⟨k,hk⟩ := hvd
    rw [hk]
    exact ⟨d*k, by ac_rfl⟩
  rw [Nat.mul_add] at h
  have he : (d*(inv*target))%p=target%p := by
    rw [← Nat.mul_assoc,Nat.mul_mod,hinv,Nat.mod_mul_mod]
    simp
  apply Nat.dvd_iff_mod_eq_zero.mpr
  have hh := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod,he] at hh
  rw [Nat.add_mod]
  exact hh
#print axioms scaled_reserve_cancels
end Erdos287
