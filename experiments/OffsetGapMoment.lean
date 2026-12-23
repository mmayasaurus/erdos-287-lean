module
public import SuffixMomentCombined
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.List.Range
@[expose] public section
namespace Erdos287

/-- Offsets start at zero. Each unit gap contributes to all subsequent
    offsets. This computes their sum without enumerating the positions. -/
def gapOffsets : List Nat → List Nat
  | []=>[0]
  | g::gs=>0::(gapOffsets gs).map (g+·)

theorem gap_offsets_length (gs : List Nat) : (gapOffsets gs).length=gs.length+1 := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [gapOffsets,ih]

theorem sum_map_add_const (xs : List Nat) (g : Nat) :
    (xs.map (g+·)).sum=xs.sum+xs.length*g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [ih,Nat.add_mul]
    omega

theorem gap_offsets_sum (g : Nat) (gs : List Nat) :
    (gapOffsets (g::gs)).sum=(gapOffsets gs).sum+(gs.length+1)*g := by
  simp [gapOffsets,sum_map_add_const,gap_offsets_length]

/-- Base first moment for n gaps of size 1 is n(n+1)/2;
    the excess first moment is a sum of weights of the doubled gaps. -/
def doubledWeight : List Nat → Nat
  | []=>0
  | g::gs=>(gs.length+1)*(g-1)+doubledWeight gs

theorem gap_first_moment_formula (gs : List Nat) (hg : ∀ g∈gs,1≤g) :
    2*(gapOffsets gs).sum=gs.length*(gs.length+1)+2*doubledWeight gs := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    have hg1 := hg g (by simp)
    have ht := ih (fun x hx=>hg x (by simp [hx]))
    rw [gap_offsets_sum,doubledWeight,List.length_cons]
    have hh : g=(g-1)+1 := by omega
    rw [hh] at ⊢
    have hz : (g-1+1)-1=g-1 := by omega
    rw [hz]
    nlinarith only [ht]


def doubledCount : List Nat→Nat
  | []=>0
  | g::gs=>(g-1)+doubledCount gs

theorem doubled_count_le_length (gs : List Nat) (hg : ∀ g∈gs,1≤g∧g≤2) :
    doubledCount gs≤gs.length := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    have h := hg g (by simp)
    have ht := ih (fun x hx=>hg x (by simp [hx]))
    simp [doubledCount]
    omega

theorem doubled_weight_bounds (gs : List Nat) (hg : ∀ g∈gs,1≤g∧g≤2) :
    doubledCount gs*(doubledCount gs+1)≤2*doubledWeight gs ∧
      2*doubledWeight gs≤doubledCount gs*(2*gs.length+1-doubledCount gs) := by
  induction gs with
  | nil => decide
  | cons g gs ih =>
    have h := hg g (by simp)
    have ht := ih (fun x hx=>hg x (by simp [hx]))
    have hk := doubled_count_le_length gs (fun x hx=>hg x (by simp [hx]))
    have hcases : g=1∨g=2 := by omega
    rcases hcases with h1|h2
    · subst g
      simp only [doubledCount,doubledWeight,Nat.sub_self,zero_add,mul_zero,List.length_cons] at *
      constructor
      · exact ht.1
      · exact ht.2.trans (Nat.mul_le_mul_left _ (by omega))
    · subst g
      simp only [doubledCount,doubledWeight,show 2-1=1 by decide,mul_one,List.length_cons]
      have e1 : 2*gs.length+1-doubledCount gs+doubledCount gs=2*gs.length+1 := by omega
      have e2 : 2*(gs.length+1)+1-(1+doubledCount gs)=2*gs.length+1-doubledCount gs+1 := by omega
      rw [e2]
      constructor
      · nlinarith [ht.1,hk]
      · nlinarith [ht.2,hk,e1]

#print axioms doubled_weight_bounds

#print axioms gap_offsets_sum
#print axioms gap_first_moment_formula
end Erdos287
