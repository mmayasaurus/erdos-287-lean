module
public import BlockResidueParity
@[expose] public section
namespace Erdos287
/-- Three equal dyadic levels recur, but cannot sum to an integer
because there are an odd number of highest-level terms. -/
theorem three_dyadic_weights_fixture :
    ¬ ∑ i∈({0,1,2}:Finset ℕ),(fun _ : ℕ => 1) i = 2 := by
  intro h
  have hh := top_dyadic_block_even ({0,1,2}:Finset ℕ) (fun _ => 1) 2 (by decide) h
  revert hh
  decide +kernel

#print axioms three_dyadic_weights_fixture
end Erdos287
