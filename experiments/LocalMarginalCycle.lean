import ParityCertificates
import Mathlib.Tactic
open scoped BigOperators
namespace LocalMarginalCycle
/-- Abstract cycle constraint with a prescribed sum of differences.
A global collection of pair assignments must have even parity. -/
theorem cyclic_sum_zero (n : ℕ) (x : Fin n→ZMod 2)
    (σ : Equiv.Perm (Fin n)) :
    (∑ i,(x i+x (σ i)))=0 := by
  rw [Finset.sum_add_distrib]
  have h : (∑ i,x (σ i))=∑ i,x i := Equiv.sum_comp σ x
  rw [h]
  exact (show ∀ a : ZMod 2,a+a=0 by decide +kernel) _
theorem odd_cycle_inconsistent (n : ℕ) (σ : Equiv.Perm (Fin n))
    (b : Fin n→ZMod 2) (hb : (∑ i,b i)=1) :
    ¬ ∃ x : Fin n→ZMod 2,∀ i,x i+x (σ i)=b i := by
  rintro ⟨x,h⟩
  have he : (∑ i,(x i+x (σ i))) = ∑ i,b i := Finset.sum_congr rfl fun i _=>h i
  rw [cyclic_sum_zero, hb] at he
  exact zero_ne_one he

/-- A local pair satisfying a parity constraint has a uniform
one-coordinate marginal; the two witnesses are complements. -/
theorem local_pair_uniform : ∀ b : ZMod 2,
    (∃ a c : ZMod 2,a=0∧c=1∧a+(a+b)=b∧c+(c+b)=b∧a+b≠c+b) := by decide +kernel

/-- For a finite path, both endpoint possibilities can be achieved
by propagating any prescribed edge differences. -/
def path (b : List (ZMod 2)) (a : ZMod 2) : List (ZMod 2) :=
    match b with
    | [] => [a]
    | h::t => a :: path t (a+h)
theorem path_length (b : List (ZMod 2)) (a : ZMod 2) :
    (path b a).length=b.length+1 := by
  induction b generalizing a with
  | nil => rfl
  | cons h t ih => simp [path,ih]
theorem path_head (b : List (ZMod 2)) (a : ZMod 2) : (path b a).head?=some a := by
  cases b <;> rfl
theorem path_complement (b : List (ZMod 2)) (a : ZMod 2) :
    path b (a+1) = (path b a).map (·+1) := by
  induction b generalizing a with
  | nil => rfl
  | cons h t ih =>
    simp only [path,List.map_cons,List.cons.injEq,true_and]
    rw [show a+1+h=a+h+1 by ring,ih]
#print axioms odd_cycle_inconsistent
#print axioms local_pair_uniform
#print axioms path_complement
end LocalMarginalCycle
