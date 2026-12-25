import ExactResidueReconstruction
import SparseResidueMenu
open scoped BigOperators
namespace ExactSparseCollision

/-- Finite all-scale collision criterion: if the product of sparse
row capacities and quota capacity is below the size of a Boolean cube,
two assignments have exactly the same integer weight and quotas.
The product of the coprime moduli must exceed all attainable masses. -/
theorem sparse_exact_collision {ι I Q : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] [DecidableEq Q]
    (w : ι→ℕ) (p : I→ℕ) (q : (ι→Bool)→Q)
    (quota : Finset Q)
    (hc : ∀ i j,i≠j→(p i).Coprime (p j))
    (hm : ∀ x : ι→Bool, (∑ i,if x i then w i else 0)<∏ j,p j)
    (hq : ∀ x,q x∈quota)
    (hsmall : (∏ j,2^((Finset.univ.filter fun i=>w i%p j≠0).card))*quota.card <
      2^Fintype.card ι) :
    ∃ x y : ι→Bool,x≠y ∧
      (∑ i,if x i then w i else 0)=(∑ i,if y i then w i else 0) ∧ q x=q y := by
  classical
  let S : Finset (ι→Bool) := Finset.univ
  let mass := fun x : ι→Bool=>∑ i,if x i then w i else 0
  let menu := fun j=>S.image (fun x=>mass x%p j)
  have hb : ∀ j, (menu j).card ≤ 2^((Finset.univ.filter fun i=>w i%p j≠0).card) :=
    fun j=>SparseResidueMenu.row_menu_card w (p j)
  have hp : (∏ j,(menu j).card) ≤ ∏ j,2^((Finset.univ.filter fun i=>w i%p j≠0).card) :=
    Finset.prod_le_prod' (fun j _=>hb j)
  have hs : (∏ j,(menu j).card)*quota.card < S.card := by
    have hle := Nat.mul_le_mul_right quota.card hp
    have hcard : S.card=2^Fintype.card ι := by simp [S,Fintype.card_fun]
    omega
  obtain ⟨x,_,y,_,hne,he,hq'⟩ := ExactResidueReconstruction.exact_collision_crt
    S p mass q menu quota hc (fun x _=>hm x)
    (fun x hx j=>Finset.mem_image.mpr ⟨x,hx,rfl⟩) (fun x _=>hq x) hs
  exact ⟨x,y,hne,he,hq'⟩
#print axioms sparse_exact_collision
end ExactSparseCollision
