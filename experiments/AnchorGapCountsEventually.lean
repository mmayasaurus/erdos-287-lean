module
public import AnchorSuperlinear
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
theorem min_mass_displacement_le_gap_counts (a b : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) (hm : (a::ys).getLast (by simp)=b)
    (t : Nat) (ht : t ≤ ys.length) (hr : b=a+ys.length+t) :
    (∑ i : Fin (a::ys).length,(sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val]:Nat))
       ≤  (a::ys).length * min t (ys.length-t) := by
  classical
  have hlast : (a::ys)[ys.length]'(by simp)=b := by
    have hh := List.getElem_length_sub_one_eq_getLast (l:=a::ys) (by simp)
    simpa using hh.trans hm
  have hpoint (i : Fin (a::ys).length) :
      sizeExtreme false a b (a::ys).length i.val-(a::ys)[i.val] ≤ min t (ys.length-t) := by
    have h1 := gap_index_distance (a::ys) hg 0 i.val (by omega) i.isLt
    have h2 := gap_index_distance (a::ys) hg i.val ys.length (by simpa using i.isLt) (by simp)
    rw [hlast] at h2
    simp only [List.getElem_cons_zero] at h1
    simp [sizeExtreme]
    omega
  calc
    _  ≤  ∑ i : Fin (a::ys).length,min t (ys.length-t) := Finset.sum_le_sum (fun i _=>hpoint i)
    _ = _ := by simp
/-- The number of gaps of each size in a hypothetical counterexample
eventually exceeds any prescribed fixed integer. -/
theorem eventually_both_gap_counts_unbounded (C : Nat) :
    ∃ B : Nat,∀ a b : Nat,B ≤ b→∀ ys : List Nat,
      Counterexample (a::ys) → (a::ys).getLast (by simp)=b →
      ∀ t : Nat,t ≤ ys.length → b=a+ys.length+t →
        C<t ∧ C<ys.length-t := by
  obtain ⟨B,hB⟩ := eventually_min_mass_displacement_superlinear C
  refine ⟨B,?_⟩
  intro a b hb ys h hm t ht hr
  have ha : 0<a := by have := h.2.1 a (by simp);omega
  have hh := hB a b hb ys h hm t ht hr
  have hbound := min_mass_displacement_le_gap_counts a b ys h.2.2.1 hm t ht hr
  have hn : (a::ys).length ≤ b := by simp;omega
  have hmin : C<min t (ys.length-t) := by
    by_contra hbad
    have hle : min t (ys.length-t) ≤ C := by omega
    have hprod := Nat.mul_le_mul hn hle
    rw [Nat.mul_comm b C] at hprod
    omega
  omega
#print axioms min_mass_displacement_le_gap_counts
#print axioms eventually_both_gap_counts_unbounded
end Erdos287
