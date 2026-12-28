import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287
/-- An arbitrary zero-free column set misses the negative weight
of any erased member. This compact result avoids elaborating
full Fourier imports in the geometric argument. -/
theorem zero_free_erased_missing (Q:ℕ) (J:Finset ℕ)
    (w:ℕ→ZMod Q)
    (hzero:∀ S⊆J,S.Nonempty→(∑ q∈S,w q) ≠ 0)
    (d:ℕ) (hd:d∈J):
    ∀ S⊆J.erase d,(∑ q∈S,w q) ≠  -w d := by
  classical
  intro S hS he
  have hh:=hzero (insert d S) (Finset.insert_subset hd (hS.trans (Finset.erase_subset _ _))) (Finset.insert_nonempty _ _)
  apply hh
  rw [Finset.sum_insert (fun h=>(Finset.mem_erase.mp (hS h)).1 rfl),he,add_neg_cancel]
#print axioms zero_free_erased_missing
end Erdos287
