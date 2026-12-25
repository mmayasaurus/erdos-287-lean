import JointResidueEntropy
import Mathlib.Tactic
open scoped BigOperators
namespace QuotaMenuCollision

/-- Exact quotas can be added to a finite row representation without
requiring injectivity or independence of the individual rows. -/
theorem joint_rows_quota_image {X I G Q : Type*} [DecidableEq X] [DecidableEq I]
    [DecidableEq G] [DecidableEq Q] [Fintype I]
    (S : Finset X) (f : X→I→G) (q : X→Q)
    (menus : I→Finset G) (quota : Finset Q)
    (hf : ∀ x∈S,∀ i,f x i∈menus i)
    (hq : ∀ x∈S,q x∈quota) :
    (S.image fun x=>(f x,q x)).card ≤ (∏ i,(menus i).card)*quota.card := by
  classical
  have hsub : (S.image fun x=>(f x,q x)) ⊆ (S.image f) ×ˢ quota := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x,hx,rfl⟩,hq x hx⟩
  calc
    _ ≤ ((S.image f) ×ˢ quota).card := Finset.card_le_card hsub
    _ = (S.image f).card*quota.card := Finset.card_product _ _
    _ ≤ _ := Nat.mul_le_mul_right _ (JointResidueEntropy.joint_image_bound S f menus hf)

/-- If the joint row representation determines the exact mass, the
product-of-menus bound produces a collision in exact mass and quotas. -/
theorem exact_collision_of_menu_capacity {X I G Q R : Type*} [DecidableEq X]
    [DecidableEq I] [DecidableEq G] [DecidableEq Q] [Fintype I]
    (S : Finset X) (f : X→I→G) (q : X→Q) (mass : X→R)
    (menus : I→Finset G) (quota : Finset Q)
    (hf : ∀ x∈S,∀ i,f x i∈menus i)
    (hq : ∀ x∈S,q x∈quota)
    (hm : ∀ x∈S,∀ y∈S,f x=f y→mass x=mass y)
    (hsmall : (∏ i,(menus i).card)*quota.card < S.card) :
    ∃ x∈S,∃ y∈S,x≠y ∧ mass x=mass y ∧ q x=q y := by
  classical
  have hb := joint_rows_quota_image S f q menus quota hf hq
  by_contra! hn
  have hi : Set.InjOn (fun x=>(f x,q x)) S := by
    intro x hx y hy he
    by_contra hne
    exact hn x hx y hy hne (hm x hx y hy (congrArg Prod.fst he)) (congrArg Prod.snd he)
  have hc := Finset.card_image_of_injOn hi
  omega

#print axioms joint_rows_quota_image
#print axioms exact_collision_of_menu_capacity
end QuotaMenuCollision
