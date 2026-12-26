import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- A finite recursive loss budget. The strictly decreasing labels encode
a finite rooted tree (or a shared subproblem DAG). The loss remaining on
each path is bounded by E, and all leaf ratios have the common lower
bound m. Thus an arbitrarily deep decomposition loses at most E. -/
theorem recursive_entropy_budget (children:ℕ→Finset ℕ)
    (f g e E:ℕ→ℚ) (m:ℚ)
    (hm:0≤m) (hf:∀ n,0≤f n)
    (he:∀ n,0≤e n) (hE:∀ n,0≤E n ∧ E n≤1)
    (hdec:∀ n k,k∈children n→k<n)
    (hpath:∀ n k,k∈children n→E k+e n≤E n)
    (hleaf:∀ n,children n=∅→m*f n≤g n)
    (hgs:∀ n,children n≠∅→(∑ k∈children n,g k)≤g n)
    (hfs:∀ n,children n≠∅→(1-e n)*f n≤∑ k∈children n,f k)
    (n:ℕ) : m*(1-E n)*f n≤g n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0:children n=∅
    · have hmf:0≤m*f n:=mul_nonneg hm (hf n)
      calc
        m*(1-E n)*f n ≤ m*f n := by nlinarith [(hE n).1]
        _ ≤ g n := hleaf n h0
    · obtain ⟨k,hk⟩:=Finset.nonempty_iff_ne_empty.mpr h0
      have hep:e n≤E n:=by linarith [hpath n k hk,(hE k).1]
      have hfac:0≤m*(1-E n+e n):=mul_nonneg hm (by linarith [(hE n).2,he n])
      have hchild:∀ j∈children n,m*(1-E n+e n)*f j≤g j := by
        intro j hj
        have hh:=ih j (hdec n j hj)
        have hcoef:m*(1-E n+e n)≤m*(1-E j):=mul_le_mul_of_nonneg_left (by linarith [hpath n j hj]) hm
        exact (mul_le_mul_of_nonneg_right hcoef (hf j)).trans hh
      have hsum:=Finset.sum_le_sum hchild
      rw [←Finset.mul_sum] at hsum
      have hprod:1-E n≤(1-E n+e n)*(1-e n):=by
        nlinarith [mul_nonneg (he n) (sub_nonneg.mpr hep)]
      calc
        m*(1-E n)*f n ≤ m*((1-E n+e n)*(1-e n))*f n :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod hm) (hf n)
        _ = (m*(1-E n+e n))*((1-e n)*f n) := by ring
        _ ≤ (m*(1-E n+e n))*(∑ j∈children n,f j) :=
          mul_le_mul_of_nonneg_left (hfs n h0) hfac
        _ ≤ ∑ j∈children n,g j := hsum
        _ ≤ g n := hgs n h0
#print axioms recursive_entropy_budget
end Erdos287
