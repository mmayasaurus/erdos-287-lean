module
public import Std
public import AlternatingDefects
@[expose] public section
namespace Erdos287
/-- Repeated forced omissions define disjoint intervals of defects:
from any strictly increasing list of forced zeros, an opposite-parity
neighbor pair contributes at least one distinct gap-one edge. -/
def transitions (L : List Nat) : Nat :=
  match L with
  | a :: b :: rest => (if (b-a)%2=1 then 1 else 0) + transitions (b::rest)
  | _ => 0
def defects (x : Nat → Nat) (a len : Nat) : Nat :=
  match len with
  | 0 => 0
  | n+1 => (if 2≤x a+x (a+1) then 1 else 0)+defects x (a+1) n

theorem defect_count_positive (x : Nat → Nat) (a len : Nat)
    (h : ∃ i, a≤i ∧ i<a+len ∧ 2≤x i+x (i+1)) :
    0 < defects x a len := by
  induction len generalizing a with
  | zero => obtain ⟨i,h1,h2,_⟩ := h; omega
  | succ len ih =>
    obtain ⟨i,h1,h2,h3⟩ := h
    by_cases hi : i=a
    · subst i
      simp [defects,h3]
      omega
    · have hrec := ih (a+1) ⟨i,by omega,by omega,h3⟩
      simp only [defects]
      omega

theorem defects_split (x : Nat → Nat) (a len k : Nat) :
    defects x a (len+k) = defects x a len + defects x (a+len) k := by
  induction len generalizing a with
  | zero => simp [defects]
  | succ len ih =>
    rw [Nat.succ_add, defects, defects, ih]
    rw [show a+1+len=a+(len+1) by omega]
    omega

theorem defect_count_lower (x : Nat → Nat) (a b : Nat)
    (hord : a≤b) (hz1 : x a=0) (hz2 : x b=0)
    (hgap : ∀ i, a≤i → i<b → 1≤x i+x (i+1)) :
    (b-a)%2 ≤ defects x a (b-a) := by
  by_cases hp : (b-a)%2=1
  · have hh := opposite_zeros_force_defect x a b hord hp hz1 hz2 hgap
    obtain ⟨i,h1,h2,h3⟩ := hh
    have hpos := defect_count_positive x a (b-a) ⟨i,h1,by omega,h3⟩
    omega
  · omega

/-- Arbitrarily many overlapping-at-endpoints omission intervals add
their opposite-parity defect costs, not merely the largest single cost. -/
theorem defect_chain_lower (x : Nat → Nat) (a : Nat) (L : List Nat)
    (hchain : (a::L).Pairwise (· ≤ ·))
    (hz : ∀ i ∈ a::L, x i=0)
    (hgap : ∀ i, a≤i → i<(a::L).getLast (by simp) → 1≤x i+x (i+1)) :
    transitions (a::L) ≤ defects x a ((a::L).getLast (by simp)-a) := by
  induction L generalizing a with
  | nil => simp [transitions, defects]
  | cons b L ih =>
    have hab : a≤b := (List.pairwise_cons.mp hchain).1 b (by simp)
    have htail := (List.pairwise_cons.mp hchain).2
    have hz1 := hz a (by simp)
    have hz2 := hz b (by simp)
    have hlast : b≤(b::L).getLast (by simp) := by
      cases L with
      | nil => simp
      | cons c L => exact (List.pairwise_cons.mp htail).1 _ (List.getLast_mem (by simp))
    have hg1 : ∀ i, a≤i → i<b → 1≤x i+x (i+1) := by
      intro i hai hib
      exact hgap i hai (by simpa using Nat.lt_of_lt_of_le hib hlast)
    have hg2 : ∀ i, b≤i → i<(b::L).getLast (by simp) → 1≤x i+x (i+1) := by
      intro i hbi hi
      exact hgap i (by omega) (by simpa using hi)
    have c1 := defect_count_lower x a b hab hz1 hz2 hg1
    have c2 := ih b htail (fun i hi => hz i (by simp [hi])) hg2
    have he : (a::b::L).getLast (by simp)-a =
        (b-a)+((b::L).getLast (by simp)-b) := by simp; omega
    rw [he, defects_split]
    simp only [transitions]
    have he' : a+(b-a)=b := by omega
    rw [he']
    split <;> omega

#print axioms defect_chain_lower
#print axioms defect_count_positive
#print axioms defects_split
#print axioms defect_count_lower
end Erdos287
