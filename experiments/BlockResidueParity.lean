module
public import PartitionPeak
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace Erdos287
open Finset
open scoped BigOperators
/-- On any partition, the number of blocks with maximal 2-adic
denominator level must be even. Abstract cleared integer form. -/
theorem top_dyadic_block_even (B : Finset ℕ) (w : ℕ→ℕ) (D : ℕ)
    (hD : D%2=0) (hs : ∑ b∈B,w b=D) :
    (B.filter (fun b => w b%2=1)).card%2=0 := by
  have aux (S : Finset ℕ) :
      (∑ b∈S,w b)%2=(S.filter (fun b=>w b%2=1)).card%2 := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha,Nat.add_mod,ih]
      by_cases h : w a%2=1
      · rw [Finset.filter_insert,h,if_pos rfl,Finset.card_insert_of_notMem]
        · omega
        · exact fun hh => ha (Finset.mem_filter.mp hh).1
      · have hz : w a%2=0 := by omega
        rw [Finset.filter_insert,if_neg h,hz]
        simp
  rw [← aux,hs,hD]

#print axioms top_dyadic_block_even
end Erdos287
