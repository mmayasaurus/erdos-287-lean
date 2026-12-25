module
public import Mathlib.Tactic
public import Mathlib.Combinatorics.SetFamily.LYM
@[expose] public section
namespace Erdos287
open scoped BigOperators
open Finset

def flipWeight {ι : Type*} (w : ι→ℕ) (A : Finset ι) : ℕ := ∑ i∈A,w i

theorem flipWeight_strict {ι : Type*} [DecidableEq ι] (w : ι→ℕ) (A B : Finset ι)
    (hw : ∀ i,0<w i) (hs : A⊆B) (hne : A≠B) :
    flipWeight w A<flipWeight w B := by
  have hn : (B\A).Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    exact hne (Subset.antisymm hs (sdiff_eq_empty_iff_subset.mp he))
  have hp : 0<∑ i∈B\A,w i := Finset.sum_pos (fun i _=>hw i) hn
  have he := Finset.sum_sdiff (f:=w) hs
  unfold flipWeight
  omega

/-- Positive integer weighted subset-sum fibers are antichains. -/
theorem flip_equal_mass_antichain {ι : Type*} [DecidableEq ι] (w : ι→ℕ)
    (F : Finset (Finset ι)) (v : ℕ) (hw : ∀ i,0<w i)
    (hv : ∀ A∈F,flipWeight w A=v) :
    IsAntichain (·⊆·) (F : Set (Finset ι)) := by
  intro A hA B hB hne hs
  have h := flipWeight_strict w A B hw hs hne
  rw [hv A hA,hv B hB] at h
  exact Nat.lt_irrefl _ h

theorem flip_equal_mass_count {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι→ℕ)
    (F : Finset (Finset ι)) (v : ℕ) (hw : ∀ i,0<w i)
    (hv : ∀ A∈F,flipWeight w A=v) :
    F.card≤(Fintype.card ι).choose (Fintype.card ι/2) :=
  (flip_equal_mass_antichain w F v hw hv).sperner

theorem flip_residue_strict_step {ι : Type*} [DecidableEq ι] (w : ι→ℕ)
    (A B : Finset ι) (Q : ℕ) (hQ : 0<Q) (hw : ∀ i,0<w i)
    (hs : A⊆B) (hne : A≠B) (hr : flipWeight w A%Q=flipWeight w B%Q) :
    flipWeight w A+Q≤flipWeight w B := by
  have hl := flipWeight_strict w A B hw hs hne
  have hA := Nat.mod_add_div (flipWeight w A) Q
  have hB := Nat.mod_add_div (flipWeight w B) Q
  have hd : flipWeight w A/Q<flipWeight w B/Q := by
    by_contra h
    have hmul := Nat.mul_le_mul_left Q (show flipWeight w B/Q≤flipWeight w A/Q by omega)
    omega
  have hm := Nat.mul_le_mul_left Q (show flipWeight w A/Q+1≤flipWeight w B/Q by omega)
  rw [Nat.mul_add,Nat.mul_one] at hm
  omega

/-- Uniform modular fiber is an antichain if its full available
positive increment is smaller than one modulus. -/
theorem flip_residue_antichain {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι→ℕ)
    (F : Finset (Finset ι)) (Q r : ℕ) (hQ : 0<Q) (hw : ∀ i,0<w i)
    (hr : ∀ A∈F,flipWeight w A%Q=r) (hW : (∑ i,w i)<Q) :
    IsAntichain (·⊆·) (F : Set (Finset ι)) := by
  intro A hA B hB hne hs
  have h := flip_residue_strict_step w A B Q hQ hw hs hne ((hr A hA).trans (hr B hB).symm)
  have hB' : flipWeight w B≤∑ i,w i := Finset.sum_le_sum_of_subset (subset_univ B)
  omega

theorem flip_residue_count {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι→ℕ)
    (F : Finset (Finset ι)) (Q r : ℕ) (hQ : 0<Q) (hw : ∀ i,0<w i)
    (hr : ∀ A∈F,flipWeight w A%Q=r) (hW : (∑ i,w i)<Q) :
    F.card≤(Fintype.card ι).choose (Fintype.card ι/2) :=
  (flip_residue_antichain w F Q r hQ hw hr hW).sperner

/-- Any positive modulus: partition the residue fiber by the quotient.
Each part has fixed exact sum and hence obeys Sperner's bound. -/
theorem flip_residue_count_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι→ℕ) (F : Finset (Finset ι)) (Q r : ℕ) (hQ : 0<Q)
    (hw : ∀ i,0<w i) (hr : ∀ A∈F,flipWeight w A%Q=r) :
    F.card≤(((∑ i,w i)/Q)+1)*(Fintype.card ι).choose (Fintype.card ι/2) := by
  classical
  let W := ∑ i,w i
  let g := fun A : Finset ι=>flipWeight w A/Q
  let T := range (W/Q+1)
  have hmap : ∀ A∈F,g A∈T := by
    intro A hA
    have hh : flipWeight w A≤W := Finset.sum_le_sum_of_subset (subset_univ A)
    have hdiv := Nat.div_le_div_right hh (c:=Q)
    exact mem_range.mpr (by dsimp [g]; omega)
  have hpart : ∀ j∈T,(F.filter (fun A=>g A=j)).card≤
      (Fintype.card ι).choose (Fintype.card ι/2) := by
    intro j hj
    apply flip_equal_mass_count w _ (r+Q*j) hw
    intro A hA
    obtain ⟨ha,he⟩ := mem_filter.mp hA
    have h := Nat.mod_add_div (flipWeight w A) Q
    rw [hr A ha,show flipWeight w A/Q=j from he] at h
    exact h.symm
  have hsum : ∑ j∈T,(F.filter (fun A=>g A=j)).card=F.card := by
    exact (Finset.card_eq_sum_card_fiberwise (f:=g) (s:=F) (t:=T) hmap).symm
  calc
    F.card=∑ j∈T,(F.filter (fun A=>g A=j)).card := hsum.symm
    _≤∑ _j∈T,(Fintype.card ι).choose (Fintype.card ι/2) := sum_le_sum hpart
    _=(W/Q+1)*(Fintype.card ι).choose (Fintype.card ι/2) := by simp [T]

/-- Adjacent switches have a quadratic reciprocal increment. If the
common integer denominator L is divisible by every adjacent product,
their exact increment numerator is L/(d(d+1)). -/
theorem adjacent_flip_cleared (L d : ℕ) (hd : 0<d) (hL : d*(d+1)∣L) :
    0<L → 0<L/(d*(d+1)) ∧ L/d=L/(d+1)+L/(d*(d+1)) := by
  intro hpos
  obtain ⟨k,hk⟩ := hL
  have hkpos : 0<k := by
    by_contra hn
    have hz : k=0 := by omega
    simp [hk,hz] at hpos
  have hp : 0<d*(d+1) := Nat.mul_pos hd (by omega)
  have h0 : (d*(d+1)*k)/ (d*(d+1))=k := Nat.mul_div_cancel_left _ hp
  have h1 : (d*(d+1)*k)/d=(d+1)*k := by
    rw [Nat.mul_assoc,Nat.mul_div_cancel_left _ hd]
  have h2 : (d*(d+1)*k)/(d+1)=d*k := by
    rw [Nat.mul_comm d (d+1),Nat.mul_assoc,Nat.mul_div_cancel_left _ (by omega : 0<d+1)]
  rw [hk,h0,h1,h2]
  constructor
  · exact hkpos
  · ring

theorem adjacent_flip_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ℕ) (d : ι→ℕ) (F : Finset (Finset ι)) (v : ℕ)
    (hLpos : 0<L) (hd : ∀ i,0<d i) (hL : ∀ i,d i*(d i+1)∣L)
    (hv : ∀ A∈F,flipWeight (fun i=>L/(d i*(d i+1))) A=v) :
    F.card≤(Fintype.card ι).choose (Fintype.card ι/2) := by
  exact flip_equal_mass_count _ F v (fun i=>(adjacent_flip_cleared L (d i) (hd i) (hL i) hLpos).1) hv

#print axioms adjacent_flip_cleared
#print axioms adjacent_flip_count
#print axioms flip_equal_mass_count
#print axioms flip_residue_count
#print axioms flip_residue_count_general
end Erdos287
