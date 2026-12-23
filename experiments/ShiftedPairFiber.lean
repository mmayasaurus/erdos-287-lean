module
public import FactorFiber
@[expose] public section
namespace Erdos287
open Finset
/-- Shifted labels satisfy the same finite-fiber bound, by mapping
n to n+1. -/
theorem shifted_multiple_fiber_bound (C : Finset ℕ) (f : ℕ→ℕ) (p B M : ℕ)
    (hp : 0<p) (hM : M<(B+1)*p)
    (hmax : ∀ n∈C,n+1≤M)
    (hd : ∀ n∈C,f n=p → p∣n+1) :
    (C.filter (fun n=>f n=p)).card≤B := by
  let T := C.filter (fun n=>f n=p)
  have hf : Set.InjOn (fun n : ℕ=>(n+1)/p) (↑T:Set ℕ) := by
    intro a ha b hb eq
    have da := hd a (mem_filter.mp ha).1 (mem_filter.mp ha).2
    have db := hd b (mem_filter.mp hb).1 (mem_filter.mp hb).2
    change (a+1)/p=(b+1)/p at eq
    have ea := Nat.div_mul_cancel da
    have eb := Nat.div_mul_cancel db
    rw [eq,eb] at ea
    omega
  have hsub : T.image (fun n=>(n+1)/p) ⊆ Finset.Icc 1 B := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    have hnC := (mem_filter.mp hn).1
    have hdiv := hd n hnC (mem_filter.mp hn).2
    have hlow : 0<(n+1)/p := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hp
    have hhi : (n+1)/p<B+1 := (Nat.div_lt_iff_lt_mul hp).mpr ((hmax n hnC).trans_lt hM)
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hle := card_le_card hsub
  rwa [card_image_of_injOn hf, Nat.card_Icc, Nat.add_sub_cancel] at hle

/-- An exact shifted-multiple bridge: if enough consecutive pairs
carry labels in the near-scale band, exceptional label deletion
cannot destroy all candidates. This is purely finite combinatorics. -/
theorem good_shifted_pair (C E : Finset ℕ) (f g : ℕ→ℕ) (B M : ℕ)
    (hE : ∀ p∈E,0<p ∧ M<(B+1)*p)
    (hpos : ∀ n∈C,0<n)
    (hmax : ∀ n∈C,n+1≤M)
    (hf : ∀ n∈C,f n∣n)
    (hg : ∀ n∈C,g n∣n+1)
    (hC : 2*(E.card*B)<C.card) :
    ∃ n∈C,f n∉E ∧ g n∉E := by
  apply two_bad_label_survivor C E f g B _ _ hC
  · intro p hp
    exact multiple_fiber_bound C f p B M (hE p hp).1 (hE p hp).2 hpos
      (fun n hn=>by have := hmax n hn;omega) (fun n hn he=>he ▸ hf n hn)
  · intro p hp
    exact shifted_multiple_fiber_bound C g p B M (hE p hp).1 (hE p hp).2 hmax
      (fun n hn he=>he ▸ hg n hn)

#print axioms shifted_multiple_fiber_bound
#print axioms good_shifted_pair
end Erdos287
