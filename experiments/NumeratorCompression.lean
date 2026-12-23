module
public import ExceptionCounting
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section
namespace Erdos287
open scoped BigOperators

def possibleSums (cs : Finset Nat) (w : Nat → Nat) : Finset Nat :=
  cs.powerset.image (fun s=>∑ j∈s,w j)

theorem possible_sums_union (cs ds : Finset Nat) (w : Nat→Nat) :
    (possibleSums (cs∪ds) w).card ≤ (possibleSums cs w).card*(possibleSums ds w).card := by
  classical
  let P := (possibleSums cs w).product (possibleSums ds w)
  have hsub : possibleSums (cs∪ds) w ⊆ P.image (fun z=>z.1+z.2) := by
    intro n hn
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hn
    have hcs := Finset.mem_powerset.mp hs
    let a := s∩cs
    let b := s\cs
    have ha : a⊆cs := Finset.inter_subset_right
    have hb : b⊆ds := by
      intro x hx
      have h := Finset.mem_sdiff.mp hx
      rcases Finset.mem_union.mp (hcs h.1) with h1 | h2
      · exact (h.2 h1).elim
      · exact h2
    have hd : Disjoint a b := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2
    have hU : a∪b=s := by
      ext x
      simp [a,b]
    have hsum : (∑ j∈a,w j)+(∑ j∈b,w j) = ∑ j∈s,w j := by
      rw [← Finset.sum_union hd,hU]
    refine Finset.mem_image.mpr ⟨(∑ j∈a,w j,∑ j∈b,w j),?_,hsum⟩
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_image.mpr ⟨a,Finset.mem_powerset.mpr ha,rfl⟩,
      Finset.mem_image.mpr ⟨b,Finset.mem_powerset.mpr hb,rfl⟩⟩
  calc
    _ ≤ (P.image (fun z=>z.1+z.2)).card := Finset.card_le_card hsub
    _ ≤ P.card := Finset.card_image_le
    _ = _ := Finset.card_product _ _

/-- A single reciprocal identity eliminates at least one of the eight
    possible subset numerators of a triple. -/
theorem triple_collision_bound (a b c : Nat) (w : Nat→Nat)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (h : w a=w b+w c) :
    (possibleSums {a,b,c} w).card≤7 := by
  classical
  let P := ({a,b,c}:Finset Nat).powerset
  let f : Finset Nat→Nat := fun s=>∑ j∈s,w j
  have hmem : ({a}:Finset Nat)∈P := by simp [P,Finset.mem_powerset]
  have hmem' : ({b,c}:Finset Nat)∈P := by simp [P,Finset.mem_powerset,Finset.subset_iff]
  have hne : ({a}:Finset Nat)≠{b,c} := by
    intro he
    have hb : b∈({a}:Finset Nat) := by rw [he];simp
    exact hab (by simpa [eq_comm] using hb)
  have hf : f {a} = f {b,c} := by simp [f,hbc,h]
  have hsub : P.image f ⊆ (P.erase {a}).image f := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hd
    by_cases he : s={a}
    · subst s
      exact Finset.mem_image.mpr ⟨{b,c},Finset.mem_erase.mpr ⟨hne.symm,hmem'⟩,hf.symm⟩
    · exact Finset.mem_image.mpr ⟨s,Finset.mem_erase.mpr ⟨he,hs⟩,rfl⟩
  have hc := Finset.card_le_card hsub
  have hci := Finset.card_image_le (s:=P.erase {a}) (f:=f)
  have hP : P.card=8 := by simp [P,hab,hac,hbc]
  have hm : (P.erase {a}).card=7 := by rw [Finset.card_erase_of_mem hmem,hP]
  change (P.image f).card≤7
  omega

theorem possible_sums_list_union (blocks : List (Finset Nat)) (w : Nat→Nat) :
    (possibleSums (blocks.foldr (·∪·) ∅) w).card ≤
      (blocks.map (fun b=>(possibleSums b w).card)).prod := by
  induction blocks with
  | nil => simp [possibleSums]
  | cons b bs ih =>
    simp only [List.foldr_cons,List.map_cons,List.prod_cons]
    exact (possible_sums_union b _ w).trans (Nat.mul_le_mul_left _ ih)

theorem reciprocal_identity_weights (u A : Nat) (hu : 0<u) (hdiv : 6*u∣A) :
    A/(2*u)=A/(3*u)+A/(6*u) := by
  obtain ⟨k,rfl⟩ := hdiv
  have h1 : 6*u*k = (2*u)*(3*k) := by ring
  have h2 : 6*u*k = (3*u)*(2*k) := by ring
  have h3 : 6*u*k = (6*u)*k := rfl
  conv_lhs => rw [h1,Nat.mul_div_cancel_left _ (by omega)]
  conv_rhs =>
    lhs
    rw [h2,Nat.mul_div_cancel_left _ (by omega)]
  rw [h3,Nat.mul_div_cancel_left _ (by omega)]
  omega

theorem reciprocal_triple_compressed (u A : Nat) (hu : 0<u) (hdiv : 6*u∣A) :
    (possibleSums {2*u,3*u,6*u} (fun j => A/j)).card≤7 := by
  apply triple_collision_bound
  · omega
  · omega
  · omega
  · exact reciprocal_identity_weights u A hu hdiv

/-- Uniformly scale row weights: the number of distinct subset numerators
    can only decrease when all weights are multiplied by one constant. -/
theorem scaled_sum_count (cs : Finset Nat) (w : Nat→Nat) (C : Nat) :
    (possibleSums cs (fun j=>C*w j)).card≤(possibleSums cs w).card := by
  have he : possibleSums cs (fun j=>C*w j)=(possibleSums cs w).image (C*·) := by
    ext n
    constructor
    · intro hn
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_image.mpr ⟨∑ j∈s,w j,Finset.mem_image.mpr ⟨s,hs,rfl⟩,by rw [Finset.mul_sum]⟩
    · intro hn
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨s,hs,by rw [Finset.mul_sum]⟩
  rw [he]
  exact Finset.card_image_le

#print axioms scaled_sum_count
#print axioms reciprocal_triple_compressed
#print axioms possible_sums_list_union
#print axioms triple_collision_bound
#print axioms possible_sums_union
end Erdos287
