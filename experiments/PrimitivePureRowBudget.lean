import ActualDyadicFourierBudget
import PrimitiveZeroDecomposition
open Filter
open scoped BigOperators
namespace Erdos287

/-- Removing one element from a primitive neutral block leaves a
    zero-free set; this applies without enumerating its subsets. -/
theorem primitive_erase_zero_free {I G:Type*} [DecidableEq I] [AddCommGroup G]
    (w:I→G) (S:Finset I) (i:I) (hi:i∈S) (h:primitiveZero w S) :
    ∀ A⊆S.erase i,A.Nonempty→(∑ j∈A,w j)≠0 := by
  intro A hA hne
  apply h.2.2 A _ hne
  exact Finset.ssubset_of_subset_of_ssubset hA (Finset.erase_ssubset hi)

/-- At a sufficiently large scale an individual primitive ordinary
    high row has Q times its size at most M+Q, after removing any
    member and applying the tall-row theorem. -/
theorem eventual_pure_tall_block_budget (t Q:ℕ) (ht:0<t) :
    ∀ᶠ k:ℕ in atTop,∀ M B p:ℕ,M<2^(B+1)→B<t*(k+1)→
      0<p→p≤M→M<p*p→2^k≤M/p→∀ S:Finset ℕ,
      (∀ j∈S,0<j ∧ j≤M/p ∧ j.Coprime p)→
      primitiveZero (fun j:ℕ=>(j:ZMod p)⁻¹) S→
      (Q:ℝ)*(S.card:ℝ)≤M+Q := by
  filter_upwards [eventual_dyadic_tall_rows t Q ht] with k hk
  intro M B p hM hB hp hpM hhigh hheight S hS hprim
  obtain ⟨i,hi⟩ := hprim.1
  have h := hk M B hM hB ({p}:Finset ℕ) (fun _=>S.erase i)
    (by intro q hq; have h : q=p := Finset.mem_singleton.mp hq; subst q
        exact ⟨hp,hpM,hhigh,hheight⟩)
    (by intro q hq r hr hne; have h : q=p := Finset.mem_singleton.mp hq
        have h' : r=p := Finset.mem_singleton.mp hr; exact (hne (h.trans h'.symm)).elim)
    (by intro q hq j hj; have h : q=p := Finset.mem_singleton.mp hq; subst q
        exact hS j (Finset.mem_of_mem_erase hj))
    (by intro q hq; have h : q=p := Finset.mem_singleton.mp hq; subst q
        exact primitive_erase_zero_free _ S i hi hprim)
  simp only [Finset.sum_singleton] at h
  have he : (S.erase i).card+1=S.card := Finset.card_erase_add_one hi
  have he' : ((S.erase i).card:ℝ)+1=S.card := by exact_mod_cast he
  nlinarith
#print axioms primitive_erase_zero_free
#print axioms eventual_pure_tall_block_budget
end Erdos287
