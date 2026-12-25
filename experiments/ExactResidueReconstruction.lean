import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.GCD.BigOperators
import QuotaMenuCollision
open scoped BigOperators
namespace ExactResidueReconstruction

/-- A product of pairwise coprime moduli detects equality below it.
For the entropy argument it is also enough to supply the product
divisibility independently, e.g. via the CRT theorem. -/
theorem exact_of_mod_bounded (D x y : ℕ)
    (hx : x<D) (hy : y<D) (h : x%D=y%D) : x=y := by
  rwa [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h

theorem div_of_mod_eq_pair (m n x y : ℕ) (hc : m.Coprime n)
    (h1 : x%m=y%m) (h2 : x%n=y%n) : x%(m*n)=y%(m*n) := by
  exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨h1,h2⟩

theorem mod_eq_product {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (m : ι→ℕ) (x y : ℕ)
    (hc : ∀ i∈S,∀ j∈S,i≠j→(m i).Coprime (m j))
    (h : ∀ i∈S,x%m i=y%m i) :
    x%(∏ i∈S,m i)=y%(∏ i∈S,m i) := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.mod_one]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi]
    apply div_of_mod_eq_pair
    · apply Nat.coprime_prod_right_iff.mpr
      intro j hj
      apply hc i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
      intro he
      subst j
      exact hi hj
    · exact h i (Finset.mem_insert_self _ _)
    · exact ih (fun a ha b hb hab=>hc a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab)
        (fun j hj=>h j (Finset.mem_insert_of_mem hj))

theorem exact_collision_crt {X I Q : Type*} [DecidableEq X] [DecidableEq I]
    [DecidableEq Q] [Fintype I] (S : Finset X) (m : I→ℕ) (mass : X→ℕ) (q : X→Q)
    (menus : I→Finset ℕ) (quota : Finset Q)
    (hc : ∀ i j,i≠j→(m i).Coprime (m j))
    (hm : ∀ x∈S,mass x < ∏ i,m i)
    (hmenu : ∀ x∈S,∀ i,mass x%m i∈menus i)
    (hq : ∀ x∈S,q x∈quota)
    (hsmall : (∏ i,(menus i).card)*quota.card < S.card) :
    ∃ x∈S,∃ y∈S,x≠y ∧ mass x=mass y ∧ q x=q y := by
  apply QuotaMenuCollision.exact_collision_of_menu_capacity S (fun x i=>mass x%m i) q mass menus quota hmenu hq _ hsmall
  intro x hx y hy he
  apply exact_of_mod_bounded _ _ _ (hm x hx) (hm y hy)
  exact mod_eq_product Finset.univ m _ _ (fun i _ j _ hij=>hc i j hij) (fun i _=>congrFun he i)

#print axioms exact_collision_crt
#print axioms mod_eq_product
#print axioms exact_of_mod_bounded
#print axioms div_of_mod_eq_pair
end ExactResidueReconstruction
