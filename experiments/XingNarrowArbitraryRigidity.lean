import XingNarrowMomentTransfer
import ReciprocalMomentReconstruction
namespace Erdos287
open scoped BigOperators
/-- For bounded-size subsets of an arbitrarily translated narrow
integer interval, reciprocal mass alone determines the subset.
The offset moments through R−1 and the exact sum recover every root. -/
theorem xing_narrow_arbitrary_rigid (S T:Finset ℤ) (L W R:ℕ)
    (hL:0<L) (hR:0<R) (hW:1≤W)
    (hS:∀ x∈S,0≤x∧x≤(W:ℤ)) (hT:∀ x∈T,0≤x∧x≤(W:ℤ))
    (hSc:S.card≤R) (hTc:T.card≤R)
    (hsize:R*W^R<L)
    (he:∑ x∈S,(1:ℚ)/(L+x)=∑ x∈T,(1:ℚ)/(L+x)):S=T := by
  classical
  have hsize' (j:ℕ) (hj:j≤R-1):R*W^(j+1)<L:=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW (by omega))).trans_lt hsize
  have hm:=xing_narrow_moment_transfer S T L W R hL hS hT hSc hTc he (R-1) hsize'
  have hc:S.card=T.card:=by
    have hz:=hm 0 (by omega)
    simpa using hz
  by_cases hz:S.card=0
  · have hz':T.card=0:=by omega
    rw [Finset.card_eq_zero.mp hz,Finset.card_eq_zero.mp hz']
  let equiv:S≃T:=Fintype.equivOfCardEq (by simpa using hc)
  let x:S→ℤ:=fun i=>(L:ℤ)+i.val
  let y:S→ℤ:=fun i=>(L:ℤ)+(equiv i).val
  have hposx:∀ i:S,0<x i:=by
    intro i
    have h:(0:ℤ)≤(i:ℤ):=(hS (i:ℤ) i.property).1
    dsimp [x]
    omega
  have hposy:∀ i:S,0<y i:=by
    intro i
    have h:0≤(equiv i).val:=(hT (equiv i).val (equiv i).property).1
    dsimp [y]
    omega
  have hrec:∑ i:S,(1:ℚ)/(x i:ℚ)=∑ i:S,(1:ℚ)/(y i:ℚ):=by
    rw [show (∑ i:S,(1:ℚ)/(y i:ℚ))=∑ i:T,(1:ℚ)/((L:ℤ)+i.val:ℤ) from equiv.sum_comp (fun i:T=>(1:ℚ)/((L:ℤ)+i.val:ℤ))]
    simp only [x,Int.cast_add,Int.cast_natCast,Finset.univ_eq_attach]
    rw [Finset.sum_attach S (fun i:ℤ=>(1:ℚ)/((L:ℚ)+i)),Finset.sum_attach T (fun i:ℤ=>(1:ℚ)/((L:ℚ)+i))]
    exact he
  have hmoment:∀ j<Fintype.card S,MomentNewtonReconstruction.p x j=MomentNewtonReconstruction.p y j:=by
    intro j hj
    have hj':j≤R-1:=by
      have hh:Fintype.card S=S.card:=by simp
      omega
    unfold MomentNewtonReconstruction.p
    rw [show (∑ i:S,(y i)^j)=∑ i:T,((L:ℤ)+i.val)^j from equiv.sum_comp (fun i:T=>((L:ℤ)+i.val)^j)]
    simp only [x,Finset.univ_eq_attach]
    rw [Finset.sum_attach S (fun i:ℤ=>((L:ℤ)+i)^j),Finset.sum_attach T (fun i:ℤ=>((L:ℤ)+i)^j)]
    simp_rw [add_pow]
    rw [Finset.sum_comm,Finset.sum_comm (s:=T)]
    apply Finset.sum_congr rfl
    intro k hk
    have hk':k≤j:=by have hh:=Finset.mem_range.mp hk;omega
    have hmk:=hm (j-k) (by omega)
    have h1 (U:Finset ℤ): (∑ i∈U,(L:ℤ)^k*i^(j-k)*j.choose k)=
      (L:ℤ)^k*(j.choose k:ℤ)*(∑ i∈U,i^(j-k)):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [h1,h1,hmk]
  have hr:0<Fintype.card S:=by simpa using Nat.pos_of_ne_zero hz
  have hEq:=ReciprocalMomentReconstruction.reciprocal_moment_image_eq x y hr hposx hposy hmoment hrec
  ext a
  constructor
  · intro ha
    have hax:(L:ℤ)+a∈Set.range x:=⟨⟨a,ha⟩,rfl⟩
    rw [hEq] at hax
    obtain ⟨i,hi⟩:=hax
    have heq:(equiv i).val=a:=by dsimp [y] at hi;omega
    exact heq ▸ (equiv i).property
  · intro ha
    have hay:(L:ℤ)+a∈Set.range y:=⟨equiv.symm ⟨a,ha⟩,by simp [y]⟩
    rw [←hEq] at hay
    obtain ⟨i,hi⟩:=hay
    have heq:i.val=a:=by dsimp [x] at hi;omega
    exact heq ▸ i.property
#print axioms xing_narrow_arbitrary_rigid
end Erdos287
