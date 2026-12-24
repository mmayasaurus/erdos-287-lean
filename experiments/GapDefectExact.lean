module
public import GapDefectLower
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

/-- Telescoping identity: excess over the all-integer harmonic mass
is the exact sum of edge corrections. The harmonic baseline here
is the sum of edge contributions (not yet identified with an interval). -/
def edgeAllMass : List Nat → ℚ
  | [] | [_] => 0
  | a::b::xs => (1/(a:ℚ) + (if b=a+2 then 1/((a:ℚ)+1) else 0)) + edgeAllMass (b::xs)
def edgeCorrection : List Nat → ℚ
  | [] | [_] => 0
  | a::b::xs =>
    (if b=a+1 then (1/(a:ℚ)+1/(b:ℚ))/2
      else 1/((a:ℚ)*((a:ℚ)+1)*((a:ℚ)+2))) + edgeCorrection (b::xs)

theorem gap_edge_mass_exact (a : Nat) (ys : List Nat) (ha : 0<a)
    (hg : smallGaps (a::ys)) :
    2*unitSum (a::ys) =
      edgeAllMass (a::ys) + 1/(((a::ys).getLast (by simp)):ℚ) +
      (1/(a:ℚ)+1/(((a::ys).getLast (by simp)):ℚ))/2 + edgeCorrection (a::ys) := by
  induction ys generalizing a with
  | nil => simp [unitSum,edgeAllMass,edgeCorrection]; ring
  | cons b zs ih =>
    obtain ⟨hab,hgap,hrest⟩ := hg
    have hb := ha.trans hab
    have hh := ih b hb hrest
    have ha' : (0:ℚ)<a := by exact_mod_cast ha
    have hcase : b=a+1 ∨ b=a+2 := by omega
    rcases hcase with h|h
    · subst b
      simp only [List.getLast_cons_cons,edgeAllMass,edgeCorrection,if_true,if_pos rfl] at *
      have hne : ¬a+1=a+2 := by omega
      simp only [hne,if_false,add_zero,unitSum,List.map_cons,List.sum_cons] at *
      linarith
    · subst b
      have hne : ¬a+2=a+1 := by omega
      simp only [List.getLast_cons_cons,edgeAllMass,edgeCorrection,if_true,if_pos rfl,hne,if_false,unitSum,List.map_cons,List.sum_cons] at *
      have hcorr : (1/(a:ℚ)+1/((a:ℚ)+2))/2 =
          1/((a:ℚ)+1)+1/((a:ℚ)*((a:ℚ)+1)*((a:ℚ)+2)) := by
        field_simp
        <;> ring
      push_cast at hh ⊢
      linarith
/-- The edge baseline partitions the entire consecutive interval. -/
theorem edgeAllMass_baseline (a : Nat) (ys : List Nat)
    (hg : smallGaps (a::ys)) :
    edgeAllMass (a::ys) + 1/(((a::ys).getLast (by simp)):ℚ) =
      unitSum (List.range' a (((a::ys).getLast (by simp))-a+1)) := by
  induction ys generalizing a with
  | nil => simp [edgeAllMass,unitSum,List.range']
  | cons b zs ih =>
    obtain ⟨hab,hgap,hrest⟩ := hg
    have hh := ih b hrest
    have hbM : b≤(b::zs).getLast (by simp) := by
      have hm : (b::zs).getLast (by simp)∈b::zs := List.getLast_mem _
      rcases List.mem_cons.mp hm with h|h
      · omega
      · exact ((List.pairwise_cons.mp (smallGaps_ordered _ hrest)).1 _ h).le
    simp only [List.getLast_cons_cons,edgeAllMass]
    rw [show (b::zs).getLast (by simp)-a+1=(b-a)+((b::zs).getLast (by simp)-b+1) by omega,
      ←List.range'_append,unitSum_append]
    rw [show a+1*(b-a)=b by omega]
    rw [←hh]
    have hcase : b=a+1 ∨ b=a+2 := by omega
    rcases hcase with h|h
    · subst b
      rw [show a+1-a=1 by omega]
      have hne : ¬a+1=a+2 := by omega
      simp [hne,unitSum,List.range']
      <;> ring
    · subst b
      rw [show a+2-a=2 by omega]
      simp [unitSum,List.range',Nat.cast_add]
      <;> ring

theorem gap_harmonic_mass_exact (a : Nat) (ys : List Nat) (ha : 0<a)
    (hg : smallGaps (a::ys)) :
    2*unitSum (a::ys) =
      unitSum (List.range' a (((a::ys).getLast (by simp))-a+1)) +
      (1/(a:ℚ)+1/(((a::ys).getLast (by simp)):ℚ))/2 +
      edgeCorrection (a::ys) := by
  rw [←edgeAllMass_baseline a ys hg]
  exact gap_edge_mass_exact a ys ha hg

#print axioms gap_harmonic_mass_exact
#print axioms edgeAllMass_baseline
#print axioms gap_edge_mass_exact
end Erdos287
