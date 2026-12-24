module
public import NumeratorFiber
public import AnchoredRowJoin
public import Mathlib.Data.Nat.ModEq
@[expose] public section
namespace Erdos287
open Finset
open scoped BigOperators Classical

/-- A block of isolated modular weights is determined by its
residue whenever the allowed subsets have distinct modular
signatures. Other blocks may be fixed arbitrarily. -/
theorem row_signature_projection (U P : Finset Nat) (w : Nat→Nat) (m T : Nat)
    (F : Finset (Finset Nat))
    (hinj : Set.InjOn (fun S : Finset Nat=>(∑ d∈S,w d)%m) (↑F : Set (Finset Nat))) :
    Set.InjOn (fun S : Finset Nat=>S\P)
      (↑(U.powerset.filter (fun S=>(∑ d∈S,w d)%m=T ∧ S∩P∈F)) : Set (Finset Nat)) := by
  classical
  intro A hA B hB hdiff
  change A\P=B\P at hdiff
  have ha := (mem_filter.mp hA).2
  have hb := (mem_filter.mp hB).2
  have hAd : Disjoint (A\P) (A∩P) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
  have hBd : Disjoint (B\P) (B∩P) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
  have hAu : (A\P)∪(A∩P)=A := by ext x;simp
  have hBu : (B\P)∪(B∩P)=B := by ext x;simp
  have hsumA : ((∑ d∈A\P,w d)+(∑ d∈A∩P,w d))%m=T := by
    rw [←sum_union hAd,hAu,ha.1]
  have hsumB : ((∑ d∈B\P,w d)+(∑ d∈B∩P,w d))%m=T := by
    rw [←sum_union hBd,hBu,hb.1]
  rw [hdiff] at hsumA
  have hm : Nat.ModEq m ((∑ d∈B\P,w d)+(∑ d∈A∩P,w d))
      ((∑ d∈B\P,w d)+(∑ d∈B∩P,w d)) := hsumA.trans hsumB.symm
  have he := Nat.ModEq.add_left_cancel (Nat.ModEq.refl (∑ d∈B\P,w d)) hm
  have hj := hinj ha.2 hb.2 he
  change A∩P=B∩P at hj
  rw [←hAu,←hBu,hdiff,hj]

/-- The same argument retains the absence of adjacent omissions
in the projected choices. -/
theorem row_signature_gap_fiber (U P : Finset Nat) (w : Nat→Nat) (m T : Nat)
    (F : Finset (Finset Nat))
    (hinj : Set.InjOn (fun S : Finset Nat=>(∑ d∈S,w d)%m) (↑F : Set (Finset Nat))) :
    ((gapChoices U).filter (fun S=>(∑ d∈S,w d)%m=T ∧ S∩P∈F)).card≤
      (gapChoices (U\P)).card := by
  classical
  apply card_le_card_of_injOn (fun S : Finset Nat=>S\P)
  · intro S hs
    have h := mem_gapChoices.mp (mem_filter.mp hs).1
    exact mem_gapChoices.mpr
      ⟨fun d hd=>mem_sdiff.mpr ⟨h.1 (mem_sdiff.mp hd).1,(mem_sdiff.mp hd).2⟩,
       fun a ha b hb=>h.2 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1⟩
  · intro A ha B hb he
    apply row_signature_projection U P w m T F hinj
      (mem_filter.mpr ⟨mem_powerset.mpr (mem_gapChoices.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩)
      (mem_filter.mpr ⟨mem_powerset.mpr (mem_gapChoices.mp (mem_filter.mp hb).1).1,(mem_filter.mp hb).2⟩)
    exact he

#print axioms row_signature_projection
#print axioms row_signature_gap_fiber
end Erdos287

namespace Erdos287
open Finset
open scoped BigOperators Classical
/-- Even if a modular signature is not unique, a uniform bound
on the size of its fiber bounds the multiplicity of the
projection. -/
theorem row_signature_bounded_fiber (U P : Finset Nat) (w : Nat→Nat)
    (m T K : Nat) (F : Finset (Finset Nat))
    (hcap : ∀ r : Nat,(F.filter (fun S=>(∑ d∈S,w d)%m=r)).card≤K) :
    ((gapChoices U).filter (fun S=>(∑ d∈S,w d)%m=T ∧ S∩P∈F)).card≤
      (gapChoices (U\P)).card*K := by
  classical
  let V := (gapChoices U).filter (fun S=>(∑ d∈S,w d)%m=T ∧ S∩P∈F)
  let W := gapChoices (U\P)
  have hproj : ∀ S∈V,S\P∈W := by
    intro S hs
    have h := mem_gapChoices.mp (mem_filter.mp hs).1
    exact mem_gapChoices.mpr
      ⟨fun d hd=>mem_sdiff.mpr ⟨h.1 (mem_sdiff.mp hd).1,(mem_sdiff.mp hd).2⟩,
       fun a ha b hb=>h.2 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1⟩
  change V.card≤W.card*K
  rw [Nat.mul_comm]
  apply Finset.card_le_mul_card_image_of_maps_to (f:=fun S : Finset Nat=>S\P) hproj K
  intro Q hQ
  let X := V.filter (fun S=>S\P=Q)
  by_cases hX : X.Nonempty
  · obtain ⟨A,hA⟩:=hX
    have ha := mem_filter.mp (mem_filter.mp hA).1
    have hQ' := (mem_filter.mp hA).2
    let r := (∑ d∈A∩P,w d)%m
    have hle : X.card≤(F.filter (fun S=>(∑ d∈S,w d)%m=r)).card := by
      apply card_le_card_of_injOn (fun S : Finset Nat=>S∩P)
      · intro B hB
        have hb := mem_filter.mp (mem_filter.mp hB).1
        have hsame := (mem_filter.mp hB).2.trans hQ'.symm
        have hAd : Disjoint (A\P) (A∩P) := by
          rw [Finset.disjoint_left];intro d hd he;exact (mem_sdiff.mp hd).2 (mem_inter.mp he).2
        have hBd : Disjoint (B\P) (B∩P) := by
          rw [Finset.disjoint_left];intro d hd he;exact (mem_sdiff.mp hd).2 (mem_inter.mp he).2
        have hAu : (A\P)∪(A∩P)=A := by ext d;simp
        have hBu : (B\P)∪(B∩P)=B := by ext d;simp
        have hsa : ((∑ d∈A\P,w d)+(∑ d∈A∩P,w d))%m=T := by
          rw [←sum_union hAd,hAu,ha.2.1]
        have hsb : ((∑ d∈B\P,w d)+(∑ d∈B∩P,w d))%m=T := by
          rw [←sum_union hBd,hBu,hb.2.1]
        rw [hsame] at hsb
        have hh : Nat.ModEq m ((∑ d∈A\P,w d)+(∑ d∈B∩P,w d))
            ((∑ d∈A\P,w d)+(∑ d∈A∩P,w d)) := hsb.trans hsa.symm
        exact mem_filter.mpr ⟨hb.2.2,Nat.ModEq.add_left_cancel' _ hh⟩
      · intro A' ha' B' hb' he
        change A'∩P=B'∩P at he
        have hdiff := (mem_filter.mp ha').2.trans (mem_filter.mp hb').2.symm
        have hAu : (A'\P)∪(A'∩P)=A' := by ext d;simp
        have hBu : (B'\P)∪(B'∩P)=B' := by ext d;simp
        rw [←hAu,←hBu,hdiff,he]
    exact hle.trans (hcap r)
  · have hzero : X.card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hX)
    exact hzero ▸ Nat.zero_le K

#print axioms row_signature_bounded_fiber
end Erdos287

namespace Erdos287
open Finset
open scoped BigOperators Classical
/-- If the full weight sum is smaller than the modulus, no
modular collision can occur except a genuine equal subset sum.
This is the exact limitation of magnitude-only row bounds. -/
theorem row_signature_from_integer_injective (P : Finset Nat) (w : Nat→Nat)
    (m : Nat) (hm : (∑ d∈P,w d)<m)
    (hinj : Set.InjOn (fun S : Finset Nat=>∑ d∈S,w d) (↑P.powerset : Set (Finset Nat))) :
    Set.InjOn (fun S : Finset Nat=>(∑ d∈S,w d)%m) (↑P.powerset : Set (Finset Nat)) := by
  classical
  intro A hA B hB h
  have ha : (∑ d∈A,w d)<m := (sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hA)
    (fun _ _ _=>Nat.zero_le _)).trans_lt hm
  have hb : (∑ d∈B,w d)<m := (sum_le_sum_of_subset_of_nonneg (mem_powerset.mp hB)
    (fun _ _ _=>Nat.zero_le _)).trans_lt hm
  change (∑ d∈A,w d)%m=(∑ d∈B,w d)%m at h
  rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at h
  exact hinj hA hB h

/-- The zero residue target is unique under the magnitude test,
even if other signatures may collide. -/
theorem row_zero_signature_unique (P : Finset Nat) (w : Nat→Nat) (m : Nat)
    (hm : (∑ d∈P,w d)<m) (hpos : ∀ d∈P,0<w d)
    (S : Finset Nat) (hS : S⊆P) (h : (∑ d∈S,w d)%m=0) : S=∅ := by
  have hlt : (∑ d∈S,w d)<m := (sum_le_sum_of_subset_of_nonneg hS
    (fun _ _ _=>Nat.zero_le _)).trans_lt hm
  rw [Nat.mod_eq_of_lt hlt] at h
  by_contra hn
  obtain ⟨d,hd⟩ := ne_empty_iff_nonempty.mp hn
  have hw : w d≤∑ d∈S,w d := single_le_sum (fun d _=>Nat.zero_le (w d)) hd
  exact (not_le_of_gt (hpos d (hS hd))) (h ▸ hw)

#print axioms row_signature_from_integer_injective
#print axioms row_zero_signature_unique
end Erdos287

namespace Erdos287
open Finset
open scoped BigOperators Classical
/-- A nonempty zero-signature packet can exist only at a prime
dividing the finite product of positive subset weights. Thus
one finite family controls its exact exceptional prime set. -/
def packetExceptionalProduct (P : Finset Nat) (w : Nat→Nat) : Nat :=
  ∏ S∈P.powerset.filter (fun S=>S.Nonempty),∑ d∈S,w d

theorem packet_zero_exceptional (P S : Finset Nat) (w : Nat→Nat) (p : Nat)
    (hS : S⊆P) (hn : S.Nonempty) (h : p∣∑ d∈S,w d) :
    p∣packetExceptionalProduct P w :=
  h.trans (dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_powerset.mpr hS,hn⟩))

theorem packet_nonexceptional_zero (P S : Finset Nat) (w : Nat→Nat) (p : Nat)
    (hS : S⊆P) (h : p∣∑ d∈S,w d)
    (hn : ¬p∣packetExceptionalProduct P w) : S=∅ := by
  by_contra he
  exact hn (packet_zero_exceptional P S w p hS (ne_empty_iff_nonempty.mp he) h)

theorem packet_exceptional_product_pos (P : Finset Nat) (w : Nat→Nat)
    (h : ∀ d∈P,0<w d) : 0<packetExceptionalProduct P w := by
  unfold packetExceptionalProduct
  apply Nat.pos_of_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro S hS
  obtain ⟨hsub,hn⟩ := mem_filter.mp hS
  obtain ⟨d,hd⟩ := hn
  have hh : w d≤∑ x∈S,w x := single_le_sum (fun _ _=>Nat.zero_le _) hd
  exact (Nat.ne_of_gt ((h d (mem_powerset.mp hsub hd)).trans_le hh))

#print axioms packet_zero_exceptional
#print axioms packet_nonexceptional_zero
#print axioms packet_exceptional_product_pos
end Erdos287

namespace Erdos287
open Finset
open scoped BigOperators Classical
def packetExceptionalDistinctProduct (P : Finset Nat) (w : Nat→Nat) : Nat :=
  ∏ n∈((P.powerset.filter (fun S=>S.Nonempty)).image (fun S=>∑ d∈S,w d)),n

theorem packet_zero_exceptional_distinct (P S : Finset Nat) (w : Nat→Nat) (p : Nat)
    (hS : S⊆P) (hn : S.Nonempty) (h : p∣∑ d∈S,w d) :
    p∣packetExceptionalDistinctProduct P w :=
  h.trans (dvd_prod_of_mem _ (mem_image.mpr ⟨S,mem_filter.mpr ⟨mem_powerset.mpr hS,hn⟩,rfl⟩))

#print axioms packet_zero_exceptional_distinct
end Erdos287

namespace Erdos287
def packet53189Patterns : List (List Nat) :=
  (rowSubsets (List.range' 7 12)).filter
    (fun S=>decide ((S.map (fun c=>12252240/c)).sum%53189=0))

theorem packet53189_classification :
    packet53189Patterns=[[],[10,11,13,15,16,17],[9,11,13,16,17,18]] := by decide +kernel
#print axioms packet53189_classification
end Erdos287
