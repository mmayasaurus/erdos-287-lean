module
public import PacketSignature
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section
namespace Erdos287
open Finset
open scoped BigOperators Classical

/-- All packet restrictions can be multiplied, without assuming
independence or even disjointness of the packets. Prescribed
omissions A and prescribed retentions B are not counted again. -/
theorem packet_product_gap_bound (U I A B : Finset Nat)
    (P : Nat → Finset Nat) (F : Nat → Finset (Finset Nat)) :
    ((gapChoices U).filter (fun S => A⊆S ∧ Disjoint S B ∧
       ∀ i∈I,S∩P i∈F i)).card ≤
      (gapChoices (U \ (I.biUnion P ∪ (A ∪ B)))).card *
      ∏ i∈I,(F i).card := by
  classical
  rw [← Finset.card_pi, ← Finset.card_product]
  let D := I.biUnion P ∪ (A ∪ B)
  apply card_le_card_of_injOn (fun S : Finset Nat =>
    (S\D, fun i (_ : i∈I) => S∩P i))
  · intro S hS
    have h := mem_filter.mp hS
    have hg := mem_gapChoices.mp h.1
    apply mem_product.mpr
    refine ⟨mem_gapChoices.mpr ⟨?_,?_⟩, mem_pi.mpr h.2.2.2⟩
    · intro x hx
      exact mem_sdiff.mpr ⟨hg.1 (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    · intro a ha b hb
      exact hg.2 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
  · intro S hS T hT he
    have hS' := (mem_filter.mp hS).2
    have hT' := (mem_filter.mp hT).2
    have hd := congrArg Prod.fst he
    have hp := congrArg Prod.snd he
    ext x
    by_cases hx : x∈I.biUnion P
    · obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
      have hh := congrFun (congrFun hp i) hi
      have e := congrArg (fun E : Finset Nat=>x∈E) hh
      simpa [hxi] using e
    · by_cases ha : x∈A
      · exact iff_of_true (hS'.1 ha) (hT'.1 ha)
      · by_cases hb : x∈B
        · exact iff_of_false (fun hs=>disjoint_left.mp hS'.2.1 hs hb)
            (fun ht=>disjoint_left.mp hT'.2.1 ht hb)
        · have hn : x∉D := by simp [D,hx,ha,hb]
          have e := congrArg (fun E : Finset Nat=>x∈E) hd
          simpa [hn] using e

#print axioms packet_product_gap_bound

/-- A single inconsistent row annihilates the combined bound,
even after prescribed choices and all other rows are included. -/
theorem packet_product_empty_row (U I A B : Finset Nat)
    (P : Nat → Finset Nat) (F : Nat → Finset (Finset Nat))
    (i : Nat) (hi : i∈I) (hzero : F i=∅) :
    ((gapChoices U).filter (fun S => A⊆S ∧ Disjoint S B ∧
       ∀ i∈I,S∩P i∈F i))=∅ := by
  classical
  apply card_eq_zero.mp
  apply Nat.eq_zero_of_le_zero
  have h := packet_product_gap_bound U I A B P F
  have hz : (∏ i∈I,(F i).card)=0 :=
    Finset.prod_eq_zero hi (by simp [hzero])
  simpa [hz] using h

#print axioms packet_product_empty_row
end Erdos287

namespace Erdos287
open Finset
open scoped BigOperators Classical
/-- For a new overlapping packet, count only its *new* sites.
The restriction on its overlap with the old region is already
known. Each old pattern has at most K possible new patterns. -/
theorem packet_overlap_extension_bound (F G : Finset (Finset Nat)) (D P : Finset Nat) (K : Nat)
    (hcap : ∀ Q : Finset Nat, (G.filter (fun W => W∩D=Q)).card≤K) :
    (((D∪P).powerset.filter (fun S=>S∩D∈F ∧ S∩P∈G))).card ≤ F.card*K := by
  classical
  let X := (D∪P).powerset.filter (fun S=>S∩D∈F ∧ S∩P∈G)
  change X.card≤F.card*K
  rw [Nat.mul_comm]
  apply Finset.card_le_mul_card_image_of_maps_to (f:=fun S : Finset Nat=>S∩D) (t:=F)
    (fun S hS=>(mem_filter.mp hS).2.1) K
  intro Q hQ
  have h : (X.filter (fun S=>S∩D=Q)).card≤
      (G.filter (fun W=>W∩D=Q∩P)).card := by
    apply card_le_card_of_injOn (fun S : Finset Nat=>S∩P)
    · intro S hS
      have hs := mem_filter.mp hS
      apply mem_filter.mpr
      refine ⟨(mem_filter.mp hs.1).2.2, ?_⟩
      rw [←hs.2]
      ext n
      simp [and_assoc, and_comm]
    · intro S hS T hT he
      change S∩P=T∩P at he
      have hs := mem_filter.mp hS
      have ht := mem_filter.mp hT
      have hD := hs.2.trans ht.2.symm
      have hsubS := mem_powerset.mp (mem_filter.mp hs.1).1
      have hsubT := mem_powerset.mp (mem_filter.mp ht.1).1
      ext n
      by_cases hd : n∈D
      · have hh := congrArg (fun W : Finset Nat=>n∈W) hD
        simpa [hd] using hh
      · by_cases hp : n∈P
        · have hh := congrArg (fun W : Finset Nat=>n∈W) he
          simpa [hp] using hh
        · exact iff_of_false (fun h=>by simpa [hd,hp] using hsubS h)
            (fun h=>by simpa [hd,hp] using hsubT h)
  exact h.trans (hcap _)

#print axioms packet_overlap_extension_bound
end Erdos287

namespace Erdos287
open Finset
open scoped BigOperators Classical
def packetOverlapL : Nat := 5342931457063200
def packetOverlapP3 : Finset Nat := {18,21,24,27,30,33,36}
def packetOverlapP2 : Finset Nat := {18,20,22,24,26,28,30,32,34,36}
def packetOverlapF (P : Finset Nat) (m t : Nat) : Finset (Finset Nat) :=
  P.powerset.filter (fun S => (∑ d∈S,packetOverlapL/d)%m=t)
def packetOverlapF3 := packetOverlapF packetOverlapP3 27 17
def packetOverlapF2 := packetOverlapF packetOverlapP2 32 13
theorem packet_overlap_fixture_row_sizes :
    packetOverlapF3.card=11 ∧ packetOverlapF2.card=64 := by decide +kernel

-- Only eight of the 64 dyadic-row choices can agree with any
-- particular ternary-row choice at all the shared sites.
theorem packet_overlap_fixture_cap :
    ∀ Q∈(packetOverlapP2∩packetOverlapP3).powerset,
      (packetOverlapF2.filter (fun W=>W∩packetOverlapP3=Q)).card≤8 := by decide +kernel

theorem packet_overlap_fixture_bound :
    (((packetOverlapP3∪packetOverlapP2).powerset.filter (fun S=>
      S∩packetOverlapP3∈packetOverlapF3 ∧ S∩packetOverlapP2∈packetOverlapF2))).card≤88 := by
  have hcap : ∀ Q : Finset Nat, (packetOverlapF2.filter (fun W=>W∩packetOverlapP3=Q)).card≤8 := by
    intro Q
    by_cases hQ : Q⊆packetOverlapP2∩packetOverlapP3
    · exact packet_overlap_fixture_cap Q (mem_powerset.mpr hQ)
    · have he : (packetOverlapF2.filter (fun W=>W∩packetOverlapP3=Q))=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro W hW
        have hw := mem_filter.mp hW
        have ht := mem_powerset.mp (mem_filter.mp hw.1).1
        apply hQ
        rw [←hw.2]
        exact inter_subset_inter ht (Subset.rfl)
      simp [he]
  simpa [packet_overlap_fixture_row_sizes.1] using packet_overlap_extension_bound
    packetOverlapF3 packetOverlapF2 packetOverlapP3 packetOverlapP2 8 hcap

#print axioms packet_overlap_fixture_row_sizes
#print axioms packet_overlap_fixture_cap
#print axioms packet_overlap_fixture_bound
end Erdos287

namespace Erdos287
open Finset
open scoped Classical BigOperators

/-- Exact join via compatible pairs is equivalent to searching
the union of sites, and avoids enumerating all its subsets. -/
theorem packet_overlap_exact_join (D P : Finset Nat) (F G : Finset (Finset Nat))
    (hF : ∀ S∈F,S⊆D) (hG : ∀ S∈G,S⊆P) :
    (((D∪P).powerset.filter (fun S=>S∩D∈F ∧ S∩P∈G))).card =
    ((F ×ˢ G).filter (fun z=>z.1∩P=z.2∩D)).card := by
  classical
  apply card_bij' (fun S _=>(S∩D,S∩P)) (fun z _=>z.1∪z.2)
  · intro S hS
    have h := (mem_filter.mp hS).2
    exact mem_filter.mpr ⟨mem_product.mpr h,by simp [inter_comm,inter_left_comm]⟩
  · intro z hz
    have h := mem_filter.mp hz
    have hp := mem_product.mp h.1
    have ha := hF z.1 hp.1
    have hb := hG z.2 hp.2
    have hd : (z.1∪z.2)∩D=z.1 := by
      rw [union_inter_distrib_right,inter_eq_left.mpr ha,←h.2]
      exact union_eq_left.mpr inter_subset_left
    have he : (z.1∪z.2)∩P=z.2 := by
      rw [union_inter_distrib_right,inter_eq_left.mpr hb,h.2]
      exact union_eq_right.mpr inter_subset_left
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset_union ha hb),by rw [hd,he];exact hp⟩
  · intro S hS
    have hs := mem_powerset.mp (mem_filter.mp hS).1
    rw [←inter_union_distrib_left,inter_eq_left.mpr hs]
  · intro z hz
    have h := mem_filter.mp hz
    have hp := mem_product.mp h.1
    have hd : (z.1∪z.2)∩D=z.1 := by
      rw [union_inter_distrib_right,inter_eq_left.mpr (hF _ hp.1),←h.2]
      exact union_eq_left.mpr inter_subset_left
    have he : (z.1∪z.2)∩P=z.2 := by
      rw [union_inter_distrib_right,inter_eq_left.mpr (hG _ hp.2),h.2]
      exact union_eq_right.mpr inter_subset_left
    exact Prod.ext hd he

theorem packet_overlap_fixture_exact :
    (((packetOverlapP3∪packetOverlapP2).powerset.filter (fun S=>
      S∩packetOverlapP3∈packetOverlapF3 ∧ S∩packetOverlapP2∈packetOverlapF2))).card=40 := by
  rw [packet_overlap_exact_join packetOverlapP3 packetOverlapP2 packetOverlapF3 packetOverlapF2
    (fun S hS=>mem_powerset.mp (mem_filter.mp hS).1)
    (fun S hS=>mem_powerset.mp (mem_filter.mp hS).1)]
  decide +kernel
#print axioms packet_overlap_exact_join
#print axioms packet_overlap_fixture_exact
end Erdos287

namespace Erdos287
open Finset
open scoped BigOperators Classical
/-- The exact overlap join can be counted from signature fibers.
This permits a histogram computation rather than comparing the
Cartesian product of the two full lists. -/
theorem packet_overlap_histogram (D P : Finset Nat) (F G : Finset (Finset Nat))
    (hF : ∀ S∈F,S⊆D) (hG : ∀ S∈G,S⊆P) :
    (((D∪P).powerset.filter (fun S=>S∩D∈F ∧ S∩P∈G))).card =
      ∑ Q∈(D∩P).powerset,
        (F.filter (fun S=>S∩P=Q)).card *
        (G.filter (fun S=>S∩D=Q)).card := by
  classical
  rw [packet_overlap_exact_join D P F G hF hG]
  let X := (F ×ˢ G).filter (fun z=>z.1∩P=z.2∩D)
  have hm : Set.MapsTo (fun z : Finset Nat × Finset Nat => z.1∩P)
       (↑X : Set (Finset Nat × Finset Nat)) (↑(D∩P).powerset : Set (Finset Nat)) := by
    intro z hz
    exact mem_powerset.mpr (inter_subset_inter (hF _ (mem_product.mp (mem_filter.mp hz).1).1) (Subset.rfl))
  change X.card = _
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro Q hQ
  rw [←card_product]
  congr 1
  ext z
  simp [X]
  constructor
  · rintro ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
    exact ⟨⟨h1,h4⟩,h2,h3.symm.trans h4⟩
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩
    exact ⟨⟨⟨h1,h3⟩,h2.trans h4.symm⟩,h2⟩
#print axioms packet_overlap_histogram
end Erdos287
