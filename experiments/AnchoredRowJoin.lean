module
public import CutStateEquivalence
@[expose] public section
namespace Erdos287

def rowSubsets : List Nat → List (List Nat)
  | [] => [[]]
  | d::ds => rowSubsets ds ++ (rowSubsets ds).map (d::·)

theorem rowSubsets_complete {A B : List Nat} (h : A.Sublist B) :
    A∈rowSubsets B := by
  induction h with
  | slnil => simp [rowSubsets]
  | cons d h ih => exact List.mem_append.mpr (Or.inl ih)
  | cons_cons d h ih =>
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))

def anchoredRowPatterns (A : List Nat) (q : Nat) (D : List Nat) : List (List Nat) :=
  (rowSubsets D).filter (fun C=>decide (¬q∣(unitSum (A++C)).den))

/-- The selected row is a member of a finite complete pattern
list, anchored to the actual prefix. -/
theorem anchored_row_pattern_mem (A B D : List Nat) (p e : Nat)
    (hp : p.Prime) (he : 0<e) (hB : B.Pairwise (· < ·))
    (hpos : ∀ d∈B,0<d) (hD : D.Pairwise (· < ·))
    (hsub : ∀ d∈B,p^e∣d→d∈D)
    (hs : unitSum (A++B)=1) :
    B.filter (fun d=>decide (p^e∣d))∈anchoredRowPatterns A (p^e) D := by
  apply List.mem_filter.mpr
  constructor
  · apply rowSubsets_complete
    apply sorted_subset_sublist (hB.filter _) hD
    intro d hd
    obtain ⟨hm,hdiv⟩:=List.mem_filter.mp hd
    exact hsub d hm (of_decide_eq_true hdiv)
  · exact decide_eq_true (future_row_completion A B p e hp he hpos hs)

/-- Shared sites must make the same selection in both row views. -/
theorem anchored_rows_agree (B : List Nat) (q r : Nat) :
    (B.filter (fun d=>decide (q∣d))).filter (fun d=>decide (r∣d)) =
    (B.filter (fun d=>decide (r∣d))).filter (fun d=>decide (q∣d)) := by
  simp only [List.filter_filter]
  congr 1
  funext d
  exact Bool.and_comm _ _

/-- A gap edge with endpoints in the two rows must be covered by
the union of their selected sites. -/
theorem anchored_row_edge (B : List Nat) (q r n : Nat)
    (hq : q∣n) (hr : r∣(n+1)) (hg : n∈B ∨ n+1∈B) :
    n∈B.filter (fun d=>decide (q∣d)) ∨
      n+1∈B.filter (fun d=>decide (r∣d)) := by
  rcases hg with h|h
  · exact Or.inl (List.mem_filter.mpr ⟨h,decide_eq_true hq⟩)
  · exact Or.inr (List.mem_filter.mpr ⟨h,decide_eq_true hr⟩)

#print axioms anchored_row_pattern_mem
#print axioms anchored_rows_agree
#print axioms anchored_row_edge

def rowA57 := [9,11,12,14,15]
def row5D57 := [20,25,30,35,40,45,50,55]
def row7D57 := [21,28,35,42,49,56]

theorem anchored_rows_fixture57 (B : List Nat)
    (hB : B.Pairwise (· < ·))
    (hr : ∀ d∈B,16≤d ∧ d≤57)
    (hg : ∀ n,16≤n→n<57→n∈B ∨ n+1∈B)
    (hs : unitSum (rowA57++B)=1) : False := by
  let U := B.filter (fun d=>decide (5∣d))
  let V := B.filter (fun d=>decide (7∣d))
  have hu : U∈anchoredRowPatterns rowA57 5 row5D57 := by
    have h := anchored_row_pattern_mem rowA57 B row5D57 5 1 (by decide) (by decide) hB
      (fun d hd=>by have :=(hr d hd).1; omega) (by decide)
      (by
        intro d hd hdiv
        have hv : ∀ x∈Finset.Icc 16 57,5∣x→x∈row5D57 := by decide +kernel
        exact hv d (Finset.mem_Icc.mpr (hr d hd)) (by simpa using hdiv)) hs
    simpa [U] using h
  have hv : V∈anchoredRowPatterns rowA57 7 row7D57 := by
    have h := anchored_row_pattern_mem rowA57 B row7D57 7 1 (by decide) (by decide) hB
      (fun d hd=>by have :=(hr d hd).1; omega) (by decide)
      (by
        intro d hd hdiv
        have hv : ∀ x∈Finset.Icc 16 57,7∣x→x∈row7D57 := by decide +kernel
        exact hv d (Finset.mem_Icc.mpr (hr d hd)) (by simpa using hdiv)) hs
    simpa [V] using h
  have ha : (35∈U) ↔ (35∈V) := by simp [U,V]
  have h1 : 20∈U ∨ 21∈V := anchored_row_edge B 5 7 20 (by decide) (by decide) (hg 20 (by decide) (by decide))
  have h2 : 49∈V ∨ 50∈U := anchored_row_edge B 7 5 49 (by decide) (by decide) (hg 49 (by decide) (by decide))
  have h3 : 55∈U ∨ 56∈V := anchored_row_edge B 5 7 55 (by decide) (by decide) (hg 55 (by decide) (by decide))
  have hc : (anchoredRowPatterns rowA57 5 row5D57).all (fun X=>
      (anchoredRowPatterns rowA57 7 row7D57).all (fun Y=>
      decide (¬((35∈X↔35∈Y)∧(20∈X∨21∈Y)∧(49∈Y∨50∈X)∧(55∈X∨56∈Y)))))=true := by decide +kernel
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hc U hu) V hv
  exact (of_decide_eq_true hh) ⟨ha,h1,h2,h3⟩

#print axioms anchored_rows_fixture57
end Erdos287

namespace Erdos287
def rowA22 := [5,6]
def row2D22 := [8,10,12,14,16,18,20,22]
def row3D22 := [9,12,15,18,21]

theorem anchored_rows_fixture22 (B : List Nat)
    (hB : B.Pairwise (· < ·))
    (hr : ∀ d∈B,7≤d ∧ d≤22)
    (hg : ∀ n,7≤n→n<22→n∈B ∨ n+1∈B)
    (hs : unitSum (rowA22++B)=1) : False := by
  let U := B.filter (fun d=>decide (2∣d))
  let V := B.filter (fun d=>decide (3∣d))
  have hu : U∈anchoredRowPatterns rowA22 2 row2D22 := by
    have h := anchored_row_pattern_mem rowA22 B row2D22 2 1 (by decide) (by decide) hB
      (fun d hd=>by have :=(hr d hd).1;omega) (by decide)
      (by
        intro d hd hdiv
        have hv : ∀ x∈Finset.Icc 7 22,2∣x→x∈row2D22 := by decide +kernel
        exact hv d (Finset.mem_Icc.mpr (hr d hd)) (by simpa using hdiv)) hs
    simpa [U] using h
  have hv : V∈anchoredRowPatterns rowA22 3 row3D22 := by
    have h := anchored_row_pattern_mem rowA22 B row3D22 3 1 (by decide) (by decide) hB
      (fun d hd=>by have :=(hr d hd).1;omega) (by decide)
      (by
        intro d hd hdiv
        have hv : ∀ x∈Finset.Icc 7 22,3∣x→x∈row3D22 := by decide +kernel
        exact hv d (Finset.mem_Icc.mpr (hr d hd)) (by simpa using hdiv)) hs
    simpa [V] using h
  have h12 : (12∈U)↔(12∈V) := by simp [U,V]
  have h18 : (18∈U)↔(18∈V) := by simp [U,V]
  have h1 : 8∈U∨9∈V := anchored_row_edge B 2 3 8 (by decide) (by decide) (hg 8 (by decide) (by decide))
  have h2 : 9∈V∨10∈U := anchored_row_edge B 3 2 9 (by decide) (by decide) (hg 9 (by decide) (by decide))
  have h3 : 14∈U∨15∈V := anchored_row_edge B 2 3 14 (by decide) (by decide) (hg 14 (by decide) (by decide))
  have h4 : 15∈V∨16∈U := anchored_row_edge B 3 2 15 (by decide) (by decide) (hg 15 (by decide) (by decide))
  have h5 : 20∈U∨21∈V := anchored_row_edge B 2 3 20 (by decide) (by decide) (hg 20 (by decide) (by decide))
  have h6 : 21∈V∨22∈U := anchored_row_edge B 3 2 21 (by decide) (by decide) (hg 21 (by decide) (by decide))
  have hc : (anchoredRowPatterns rowA22 2 row2D22).all (fun X=>
    (anchoredRowPatterns rowA22 3 row3D22).all (fun Y=>
      decide (¬((12∈X↔12∈Y)∧(18∈X↔18∈Y)∧
      (8∈X∨9∈Y)∧(9∈Y∨10∈X)∧
      (14∈X∨15∈Y)∧(15∈Y∨16∈X)∧
      (20∈X∨21∈Y)∧(21∈Y∨22∈X)))))=true := by decide +kernel
  have hh := List.all_eq_true.mp (List.all_eq_true.mp hc U hu) V hv
  exact (of_decide_eq_true hh) ⟨h12,h18,h1,h2,h3,h4,h5,h6⟩
#print axioms anchored_rows_fixture22
end Erdos287
