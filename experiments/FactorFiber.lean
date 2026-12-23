module
public import ExceptionalPairLoss
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
@[expose] public section
namespace Erdos287
open Finset
/-- Every site labelled by a given prime p is a multiple of p;
if all candidates are at most M and p*B bound exceeds M, the
fiber has size at most B. -/
theorem multiple_fiber_bound (C : Finset ℕ) (f : ℕ→ℕ) (p B M : ℕ)
    (hp : 0<p) (hM : M<(B+1)*p)
    (hpos : ∀ n∈C,0<n)
    (hmax : ∀ n∈C,n≤M)
    (hd : ∀ n∈C,f n=p → p∣n) :
    (C.filter (fun n=>f n=p)).card≤B := by
  let T := C.filter (fun n=>f n=p)
  have hf : Set.InjOn (fun n : ℕ=>n/p) (↑T:Set ℕ) := by
    intro a ha b hb eq
    have da := hd a (mem_filter.mp ha).1 (mem_filter.mp ha).2
    have db := hd b (mem_filter.mp hb).1 (mem_filter.mp hb).2
    change a/p=b/p at eq
    have ea := Nat.div_mul_cancel da
    have eb := Nat.div_mul_cancel db
    rw [eq,eb] at ea
    exact ea.symm
  have hsub : T.image (fun n=>n/p) ⊆ Finset.Icc 1 B := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    have hnC := (mem_filter.mp hn).1
    have hdiv := hd n hnC (mem_filter.mp hn).2
    have hlow : 0<n/p := Nat.div_pos (Nat.le_of_dvd (hpos n hnC) hdiv) hp
    have hhi : n/p<B+1 := (Nat.div_lt_iff_lt_mul hp).mpr ((hmax n hnC).trans_lt hM)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hle := card_le_card hsub
  rwa [card_image_of_injOn hf, Nat.card_Icc, Nat.add_sub_cancel] at hle

#print axioms multiple_fiber_bound
end Erdos287
