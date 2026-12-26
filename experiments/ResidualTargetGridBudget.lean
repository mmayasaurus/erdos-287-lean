import AffineCutFamily
open scoped BigOperators
namespace Erdos287

/-- The reduced denominator of any exact target is bounded by the
    product of active cofactor grids. This yields an exact obstruction
    when a sparse core cannot carry enough denominator factors. -/
theorem target_den_product_budget {I:Type*} (S:Finset I) (x:I→ℚ) (C:I→ℕ)
    (T:ℚ) (hS:∑ i∈S,x i=T) (hC:∀ i∈S,(x i).den∣C i) :
    T.den∣∏ i∈S,C i := by
  rw [←hS]
  apply sum_den_dvd_common S x _
  intro i hi
  exact (hC i hi).trans (Finset.dvd_prod_of_mem C hi)

/-- If every active row grid is at most K^d, the reduced target
    denominator must fit inside K^(d times number of active rows). -/
theorem target_den_sparse_budget {I:Type*} (S:Finset I) (x:I→ℚ) (C:I→ℕ)
    (K d:ℕ) (T:ℚ) (hS:∑ i∈S,x i=T)
    (hC:∀ i∈S,(x i).den∣C i) (hpos:∀ i∈S,0<C i) (hbound:∀ i∈S,C i≤K^d) :
    T.den≤K^(d*S.card) := by
  have hd := target_den_product_budget S x C T hS hC
  have hn : 0<∏ i∈S,C i := Finset.prod_pos hpos
  calc
    _≤∏ i∈S,C i := Nat.le_of_dvd hn hd
    _≤∏ _i∈S,K^d := Finset.prod_le_prod' hbound
    _=_ := by rw [Finset.prod_const,←pow_mul]
#print axioms target_den_product_budget
#print axioms target_den_sparse_budget
end Erdos287
