import RestrictedPairCoverage
import BoundedDigitRefine
open scoped BigOperators
namespace Erdos287

/-- Dense actual residue pools need only two deletions, not the
total weight of the pool. The constant-cardinality bound is useful
for keeping reciprocal mass inside a narrow target window. -/
theorem pair_digit_budget (p:ℕ) (hp:p.Prime) (hodd:2<p)
    (C:Finset ℕ) (w:ℕ→ℕ) (H:ℕ)
    (hinj:Set.InjOn (fun i:ℕ=>(w i:ZMod p)) C)
    (hsize:p+1<2*C.card) (hH:∀ i∈C,w i≤H) :
    ∀ r<p,∃ S⊆C,S.card=2 ∧ (∑ i∈S,w i)%p=r ∧ ∑ i∈S,w i≤2*H := by
  classical
  intro r hr
  let A:=C.image (fun i=>(w i:ZMod p))
  have hA:A.card=C.card:=Finset.card_image_of_injOn hinj
  obtain ⟨x,hx,y,hy,hne,he⟩:=distinct_pair_cover p hp hodd A (by rwa [hA]) (r:ZMod p)
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hy
  have hij:i≠j:=fun h=>hne (congrArg (fun i:ℕ=>(w i:ZMod p)) h)
  refine ⟨{i,j},by intro n hn; simp at hn; rcases hn with rfl|rfl <;> assumption,by simp [hij],?_,?_⟩
  · rw [Finset.sum_insert (by simp [hij]),Finset.sum_singleton]
    have hm:((w i+w j:ℕ):ZMod p)=(r:ZMod p):=by push_cast; exact he
    have hh: w i+w j≡r [MOD p]:=(ZMod.natCast_eq_natCast_iff _ _ _).mp hm
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hr] using hh
  · rw [Finset.sum_insert (by simp [hij]),Finset.sum_singleton]
    have h1:=hH i hi
    have h2:=hH j hj
    omega
#print axioms pair_digit_budget
end Erdos287
