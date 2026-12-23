module
public import AlternatingDefects
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
@[expose] public section
namespace Erdos287
/-- Summing a decreasing edge cost over all required double-retained
edges gives a stronger bound than assigning every defect the minimum
cost across the whole interval. -/
def weightedDefects (x : ℕ → ℕ) (w : ℕ → ℚ) (a len : ℕ) : ℚ :=
  match len with
  | 0 => 0
  | n+1 => (if 2≤x a+x (a+1) then w (a+1) else 0) + weightedDefects x w (a+1) n

theorem weighted_defects_nonneg (x : ℕ → ℕ) (w : ℕ → ℚ)
    (a len : ℕ) (hw : ∀ i, 0≤w i) : 0≤weightedDefects x w a len := by
  induction len generalizing a with
  | zero => simp [weightedDefects]
  | succ len ih =>
    simp only [weightedDefects]
    split
    · exact add_nonneg (hw _) (ih _)
    · simpa using ih (a+1)

theorem weighted_defects_split (x : ℕ → ℕ) (w : ℕ → ℚ) (a len k : ℕ) :
    weightedDefects x w a (len+k) =
      weightedDefects x w a len + weightedDefects x w (a+len) k := by
  induction len generalizing a with
  | zero => simp [weightedDefects]
  | succ len ih =>
    rw [Nat.succ_add, weightedDefects, weightedDefects, ih]
    rw [show a+1+len=a+(len+1) by omega]
    rw [add_assoc]

theorem weighted_defect_hit (x : ℕ → ℕ) (w : ℕ → ℚ) (a len : ℕ)
    (hw : ∀ i, 0≤w i) (hm : Antitone w)
    (h : ∃ i, a≤i ∧ i<a+len ∧ 2≤x i+x (i+1)) :
    w (a+len) ≤ weightedDefects x w a len := by
  induction len generalizing a with
  | zero => obtain ⟨i,h1,h2,_⟩ := h; omega
  | succ len ih =>
    obtain ⟨i,h1,h2,h3⟩ := h
    by_cases hi : i=a
    · subst i
      simp [weightedDefects,h3]
      have hW : w (a+(len+1)) ≤ w (a+1) := hm (by omega)
      linarith [weighted_defects_nonneg x w (a+1) len hw]
    · have hh := ih (a+1) ⟨i,by omega,by omega,h3⟩
      rw [show a+1+len=a+(len+1) by omega] at hh
      simp only [weightedDefects]
      split
      · linarith [hw (a+1)]
      · simpa using hh

theorem weighted_opposite_zeros (x : ℕ → ℕ) (w : ℕ → ℚ) (a b : ℕ)
    (hw : ∀ i, 0≤w i) (hm : Antitone w)
    (hord : a≤b) (hp : (b-a)%2=1) (hz1 : x a=0) (hz2 : x b=0)
    (hgap : ∀ i, a≤i → i<b → 1≤x i+x (i+1)) :
    w b ≤ weightedDefects x w a (b-a) := by
  obtain ⟨i,h1,h2,h3⟩ := opposite_zeros_force_defect x a b hord hp hz1 hz2 hgap
  have hh := weighted_defect_hit x w a (b-a) hw hm ⟨i,h1,by omega,h3⟩
  rwa [show a+(b-a)=b by omega] at hh

def weightedTransitions (w : ℕ → ℚ) (L : List ℕ) : ℚ :=
  match L with
  | a :: b :: rest => (if (b-a)%2=1 then w b else 0) + weightedTransitions w (b::rest)
  | _ => 0

theorem weighted_defect_chain_lower (x : ℕ → ℕ) (w : ℕ → ℚ) (a : ℕ) (L : List ℕ)
    (hw : ∀ i, 0≤w i) (hm : Antitone w)
    (hchain : (a::L).Pairwise (· ≤ ·))
    (hz : ∀ i ∈ a::L, x i=0)
    (hgap : ∀ i, a≤i → i<(a::L).getLast (by simp) → 1≤x i+x (i+1)) :
    weightedTransitions w (a::L) ≤ weightedDefects x w a ((a::L).getLast (by simp)-a) := by
  induction L generalizing a with
  | nil => simp [weightedTransitions, weightedDefects]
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
    have c1 : (if (b-a)%2=1 then w b else 0) ≤ weightedDefects x w a (b-a) := by
      split
      · exact weighted_opposite_zeros x w a b hw hm hab ‹_› hz1 hz2 hg1
      · exact weighted_defects_nonneg x w a (b-a) hw
    have c2 := ih b htail (fun i hi => hz i (by simp [hi])) hg2
    have he : (a::b::L).getLast (by simp)-a =
        (b-a)+((b::L).getLast (by simp)-b) := by simp; omega
    rw [he, weighted_defects_split]
    simp only [weightedTransitions]
    have he' : a+(b-a)=b := by omega
    rw [he']
    exact add_le_add c1 c2

#print axioms weighted_defect_chain_lower
#print axioms weighted_defects_split
#print axioms weighted_opposite_zeros
end Erdos287
