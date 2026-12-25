import BlockPeeling28
import Mathlib.Tactic
open BlockPeeling28
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-- For every deleted index two remaining cleared weights have gcd 1,
or more generally the gcd over all remaining weights is 1. -/
def otherGcd (i : Fin 28) : ℕ :=
    ((List.finRange 28).filter (· != i)).foldl (fun g j=>Nat.gcd g (W0 j).natAbs) 0
theorem other_gcd_one : ∀ i : Fin 28,otherGcd i=1 := by decide +kernel
theorem dvd_fold_gcd {ι : Type*} (L : List ι) (w : ι→ℕ) (q g : ℕ)
    (hg : q∣g) (h : ∀ i∈L,q∣w i) :
    q∣L.foldl (fun g i=>Nat.gcd g (w i)) g := by
  induction L generalizing g with
  | nil => exact hg
  | cons i L ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.dvd_gcd hg (h i (by simp))
    · intro j hj
      exact h j (List.mem_cons_of_mem _ hj)
theorem no_initial_singleton (i : Fin 28) (q : ℕ) (hq : 1<q)
    (h : ∀ j : Fin 28,j≠i→q∣(W0 j).natAbs) : False := by
  have hh : q∣otherGcd i := by
    unfold otherGcd
    apply dvd_fold_gcd
    · exact dvd_zero _
    · intro j hj
      have hn : j≠i := by simpa using (List.mem_filter.mp hj).2
      exact h j hn
  rw [other_gcd_one] at hh
  have := Nat.dvd_one.mp hh
  omega
#print axioms no_initial_singleton
