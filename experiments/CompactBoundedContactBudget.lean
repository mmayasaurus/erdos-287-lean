import CompactPolyTrimFamily
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem pair_trim_budget (I:Finset ℕ) (R:ℕ→ℕ) (H A:ℕ)
    (hI:∀p∈I,p≤H) (hr:∀p∈I,p^R p≤A*(H+1)^4):
    1+∑ t∈I.product I,2*(t.1^R t.1-1)*(t.2^R t.2-1)≤
      (2*A^2+1)*(H+1)^10 := by
  let x:=H+1
  have hcard:I.card≤x:=by
    have hs:I⊆Finset.range (H+1):=fun p hp=>Finset.mem_range.mpr (by have:=hI p hp;omega)
    simpa [x] using Finset.card_le_card hs
  have hterm:∀ t∈I.product I,2*(t.1^R t.1-1)*(t.2^R t.2-1)≤2*(A*x^4)*(A*x^4):=by
    intro t ht
    obtain ⟨h1,h2⟩:=Finset.mem_product.mp ht
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 ((Nat.sub_le _ _).trans (hr _ h1))) ((Nat.sub_le _ _).trans (hr _ h2))
  have hsum:(∑ t∈I.product I,2*(t.1^R t.1-1)*(t.2^R t.2-1))≤2*A^2*x^10:=by
    calc
      _≤∑ t∈I.product I,2*(A*x^4)*(A*x^4):=Finset.sum_le_sum hterm
      _=I.card*I.card*(2*(A*x^4)*(A*x^4)):=by simp [Finset.card_product]
      _≤x*x*(2*(A*x^4)*(A*x^4)):=Nat.mul_le_mul_right _ (Nat.mul_le_mul hcard hcard)
      _=2*A^2*x^10:=by ring
  have hx:1≤x^10:=Nat.one_le_pow _ _ (by dsimp [x];omega)
  change 1+_≤(2*A^2+1)*x^10
  rw [Nat.add_mul,one_mul]
  exact (Nat.add_le_add hx hsum).trans_eq (Nat.add_comm _ _)
#print axioms pair_trim_budget
end Erdos287.FreeLayerLift
