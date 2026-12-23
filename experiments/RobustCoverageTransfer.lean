module
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace Erdos287
open Finset
/-- An uncovered target must be preceded by a whole interval of
bad certificate centers if every good center has a robust margin.
A bound on the number of bad centers smaller than the interval
length consequently rules out an uncovered target. -/
theorem robust_coverage_transfer (good excluded : ℕ→Prop)
    [DecidablePred good] (L U X : ℕ) (_hLU : L≤U)
    (hcover : ∀ m,L≤m → m≤U → good m → excluded X)
    (hbad : ((Icc L U).filter (fun m=>¬good m)).card<U+1-L) :
    excluded X := by
  classical
  by_contra h
  have he : (Icc L U).filter (fun m=>¬good m)=Icc L U := by
    apply filter_eq_self.mpr
    intro m hm hg
    exact h (hcover m (mem_Icc.mp hm).1 (mem_Icc.mp hm).2 hg)
  rw [he,Nat.card_Icc] at hbad
  omega
/-- Global exceptional counts control a local interval if there are
fewer exceptions in the entire prefix than the interval contains. -/
theorem robust_coverage_from_prefix (good excluded : ℕ→Prop)
    [DecidablePred good] (L U X : ℕ) (hLU : L≤U)
    (hcover : ∀ m,L≤m → m≤U → good m → excluded X)
    (hbad : ((range (U+1)).filter (fun m=>¬good m)).card<U+1-L) :
    excluded X := by
  apply robust_coverage_transfer good excluded L U X hLU hcover
  have hs : (Icc L U).filter (fun m=>¬good m) ⊆
      (range (U+1)).filter (fun m=>¬good m) := by
    intro m hm
    obtain ⟨hi,hg⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp hi).2; omega),hg⟩
  exact (card_le_card hs).trans_lt hbad

/-- In particular, a center in the upper half of the prefix suffices
if a certificate at that center excludes up to twice its size. -/
theorem doubling_coverage (good excluded : ℕ→Prop) [DecidablePred good]
    (X : ℕ)
    (hcover : ∀ m,good m → m≤X → X≤2*m → excluded X)
    (hbad : ((range (X+1)).filter (fun m=>¬good m)).card<X+1-(X+1)/2) :
    excluded X := by
  apply robust_coverage_from_prefix good excluded ((X+1)/2) X X (by omega) _ hbad
  intro m hl hu hg
  exact hcover m hg hu (by omega)
/-- A certificate that extends by a rational factor b/a, with a>0
and b>a, covers the target if the preceding interval has fewer
exceptions than its cardinality. The integer L can be chosen as
ceil(a*X/b), making this directly usable with ordinary-density bounds. -/
theorem rational_margin_coverage (good excluded : ℕ→Prop) [DecidablePred good]
    (a b L X : ℕ) (hLX : L≤X) (hmargin : a*X≤b*L)
    (hcover : ∀ m,good m → m≤X → a*X≤b*m → excluded X)
    (hbad : ((range (X+1)).filter (fun m=>¬good m)).card<X+1-L) :
    excluded X := by
  apply robust_coverage_from_prefix good excluded L X X hLX _ hbad
  intro m hl hu hg
  exact hcover m hg hu (hmargin.trans (Nat.mul_le_mul_left b hl))
#print axioms rational_margin_coverage
#print axioms robust_coverage_transfer
#print axioms robust_coverage_from_prefix
#print axioms doubling_coverage
end Erdos287
