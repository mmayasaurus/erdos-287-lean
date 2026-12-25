import Mathlib.Tactic
open scoped BigOperators
namespace JointResidueEntropy

/-- A finite product of row menus bounds the image of the joint map. -/
theorem joint_image_bound {α ι β : Type*} [DecidableEq β] [DecidableEq ι]
    [Fintype ι] [DecidableEq α] (S : Finset α) (f : α→ι→β) (menu : ι→Finset β)
    (h : ∀ x∈S,∀ i,f x i∈menu i) :
    (S.image f).card ≤ ∏ i,(menu i).card := by
  classical
  let T := Finset.pi Finset.univ menu
  have hsub : S.image f ⊆ T.image (fun g i => g i (Finset.mem_univ i)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    apply Finset.mem_image.mpr
    refine ⟨fun i hi=>f x i,?_,rfl⟩
    exact Finset.mem_pi.mpr (fun i hi=>h x hx i)
  calc
    _ ≤ (T.image (fun g i => g i (Finset.mem_univ i))).card := Finset.card_le_card hsub
    _ ≤ T.card := Finset.card_image_le
    _ = _ := Finset.card_pi _ _

/-- If the product of row menu sizes is less than the number of
candidate repairs, joint residues cannot uniquely identify them all. -/
theorem joint_collision {α ι β : Type*} [DecidableEq β] [DecidableEq ι]
    [Fintype ι] [DecidableEq α] (S : Finset α) (f : α→ι→β) (menu : ι→Finset β)
    (h : ∀ x∈S,∀ i,f x i∈menu i)
    (hs : ∏ i,(menu i).card < S.card) :
    ∃ x∈S,∃ y∈S,x≠y ∧ f x=f y := by
  classical
  have hb := joint_image_bound S f menu h
  by_contra! hn
  have hi : Set.InjOn f S := by
    intro x hx y hy he
    by_contra hne
    exact hn x hx y hy hne he
  have hc := Finset.card_image_of_injOn hi
  omega

#print axioms joint_image_bound
#print axioms joint_collision
end JointResidueEntropy
