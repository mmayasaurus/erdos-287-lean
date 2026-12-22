module
public import RequestEnumerate
public import SupportSaturation
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000
-- A small bitset construction computes only subset-sum feasibility.
def rotateResidues (p w x : Nat) : Nat :=
  let v := w % p
  ((x <<< v) &&& (2^p-1)) ||| ((x &&& (2^p-1)) >>> (p-v))
def bitReach (p : Nat) : List Nat → Nat
  | [] => 1
  | w::ws => let x := bitReach p ws; x ||| rotateResidues p w x
/-- Each set bit in the circular residue bitset has an exact subset witness. -/
theorem bitReach_sound (p : Nat) (hp : 0 < p) (ws : List Nat) (r : Nat)
    (hr : r < p) (h : (bitReach p ws).testBit r = true) :
    ∃ vs : List Nat, vs.Sublist ws ∧ vs.sum % p = r := by
  induction ws generalizing r with
  | nil =>
    have h0 : r = 0 := by
      change (2^0).testBit r = true at h
      rw [Nat.testBit_two_pow] at h; exact (of_decide_eq_true h).symm
    exact ⟨[], List.Sublist.slnil, by simp [h0]⟩
  | cons w ws ih =>
    simp only [bitReach, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨vs,hsub,he⟩ := ih r hr h
      exact ⟨vs,List.Sublist.cons w hsub,he⟩
    · simp only [rotateResidues, Nat.testBit_or, Nat.testBit_and,
        Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
        Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
      have hw := Nat.mod_lt w hp
      rcases h with ⟨⟨hge, hbit⟩, _⟩ | h
      · obtain ⟨vs,hsub,he⟩ := ih (r-w%p) (by omega) hbit
        refine ⟨w::vs,List.Sublist.cons_cons w hsub, ?_⟩
        simp only [List.sum_cons]; rw [Nat.add_mod, he]
        have hlt : r-w%p < p := by omega
        have hsum : w%p+(r-w%p)=r := by omega
        rw [hsum,Nat.mod_eq_of_lt hr]
      · have hidx : p-w%p+r < p := h.2
        obtain ⟨vs,hsub,he⟩ := ih (p-w%p+r) hidx h.1
        refine ⟨w::vs,List.Sublist.cons_cons w hsub, ?_⟩
        simp only [List.sum_cons]; rw [Nat.add_mod, he]
        have hsum : w%p+(p-w%p+r)=p+r := by omega
        rw [hsum,Nat.add_mod_left,Nat.mod_eq_of_lt hr]

theorem saturated_rank4_center :
    bitReach 1373 (((List.range' 9 20).filter (fun k => !([9,12,19,25,23,17,21].contains k))).map (fun k => 80313433200/k)) = 2^1373-1 := by decide +kernel
theorem saturated_rank5_center :
    bitReach 1373 (((List.range' 9 20).filter (fun k => !([9,19,25,23,17,26,21].contains k))).map (fun k => 80313433200/k)) = 2^1373-1 := by decide +kernel
/-- Full bitset saturation proves a subset witness for every residue. -/
theorem saturated_bitReach_all (p : Nat) (hp : 0 < p) (ws : List Nat)
    (h : bitReach p ws = 2^p-1) (r : Nat) (hr : r < p) :
    ∃ vs : List Nat, vs.Sublist ws ∧ vs.sum % p = r := by
  apply bitReach_sound p hp ws r hr
  rw [h,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hr

theorem rank4_all_residues_after_expansion (r : Nat) (hr : r < 1373) :
    let ws := ((List.range' 9 20).filter (fun k => !([9,12,19,25,23,17,21].contains k))).map (fun k => 80313433200/k)
    ∃ vs : List Nat, vs.Sublist ws ∧ vs.sum % 1373 = r :=
  saturated_bitReach_all 1373 (by decide) _ saturated_rank4_center r hr

theorem rank5_all_residues_after_expansion (r : Nat) (hr : r < 1373) :
    let ws := ((List.range' 9 20).filter (fun k => !([9,19,25,23,17,26,21].contains k))).map (fun k => 80313433200/k)
    ∃ vs : List Nat, vs.Sublist ws ∧ vs.sum % 1373 = r :=
  saturated_bitReach_all 1373 (by decide) _ saturated_rank5_center r hr
#print axioms bitReach_sound
#print axioms rank4_all_residues_after_expansion
#print axioms rank5_all_residues_after_expansion
#print axioms saturated_rank4_center
#print axioms saturated_rank5_center
end Erdos287
