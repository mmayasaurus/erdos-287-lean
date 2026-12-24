module
public import NumeratorEntropyLower
public import ForcedOmissionEntropy
@[expose] public section
namespace Erdos287
open Finset
open scoped BigOperators Classical

/-- A prescribed numerator uniquely determines the choices on an
isolated-weight set once all other choices are fixed. The
isolation assumptions need only hold inside that set. -/
theorem numerator_fiber_projection (U P : Finset Nat) (w : Nat→Nat) (T : Nat)
    (_hP : P⊆U)
    (hi : ∀ p∈P,¬p∣w p)
    (hd : ∀ p∈P,∀ q∈P,p≠q→p∣w q) :
    Set.InjOn (fun S : Finset Nat=>S\P)
      (↑(U.powerset.filter (fun S=>∑ d∈S,w d=T)) : Set (Finset Nat)) := by
  classical
  intro A hA B hB hdiff
  have ha := mem_filter.mp hA
  have hb := mem_filter.mp hB
  have hAP : A∩P⊆P := inter_subset_right
  have hBP : B∩P⊆P := inter_subset_right
  have hAd : Disjoint (A\P) (A∩P) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
  have hBd : Disjoint (B\P) (B∩P) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
  have hAu : (A\P)∪(A∩P)=A := by ext x; simp
  have hBu : (B\P)∪(B∩P)=B := by ext x; simp
  have hsumA : (∑ d∈A\P,w d)+(∑ d∈A∩P,w d)=T := by
    rw [←sum_union hAd,hAu,ha.2]
  have hsumB : (∑ d∈B\P,w d)+(∑ d∈B∩P,w d)=T := by
    rw [←sum_union hBd,hBu,hb.2]
  change A\P=B\P at hdiff
  rw [hdiff] at hsumA
  have he : (∑ d∈A∩P,w d)=(∑ d∈B∩P,w d) := by omega
  have hi' := isolated_weight_injective P w hi hd (mem_powerset.mpr hAP)
    (mem_powerset.mpr hBP) he
  rw [←hAu,←hBu,hdiff,hi']

theorem numerator_fiber_count (U P : Finset Nat) (w : Nat→Nat) (T : Nat)
    (hP : P⊆U)
    (hi : ∀ p∈P,¬p∣w p)
    (hd : ∀ p∈P,∀ q∈P,p≠q→p∣w q) :
    (U.powerset.filter (fun S=>∑ d∈S,w d=T)).card≤2^(U\P).card := by
  classical
  rw [←card_powerset]
  apply card_le_card_of_injOn (fun S : Finset Nat=>S\P)
  · intro S hs
    have h := mem_powerset.mp (mem_filter.mp hs).1
    exact mem_powerset.mpr (fun d hd=>mem_sdiff.mpr ⟨h (mem_sdiff.mp hd).1,(mem_sdiff.mp hd).2⟩)
  · exact numerator_fiber_projection U P w T hP hi hd

/-- Retain the gap restriction on the omitted sites after
projecting away isolated choices. The count is at most the
number of gap-valid choices on the remaining sites, not just
the number of unrestricted subsets. -/
theorem gap_numerator_fiber_count (U P : Finset Nat) (w : Nat→Nat) (T : Nat)
    (hP : P⊆U)
    (hi : ∀ p∈P,¬p∣w p)
    (hd : ∀ p∈P,∀ q∈P,p≠q→p∣w q) :
    ((gapChoices U).filter (fun S=>∑ d∈S,w d=T)).card≤(gapChoices (U\P)).card := by
  classical
  apply card_le_card_of_injOn (fun S : Finset Nat=>S\P)
  · intro S hs
    have h := mem_gapChoices.mp (mem_filter.mp hs).1
    exact mem_gapChoices.mpr
      ⟨fun d hd=>mem_sdiff.mpr ⟨h.1 (mem_sdiff.mp hd).1,(mem_sdiff.mp hd).2⟩,
       fun a ha b hb=>h.2 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1⟩
  · intro A ha B hb he
    apply numerator_fiber_projection U P w T hP hi hd
      (mem_filter.mpr ⟨mem_powerset.mpr (mem_gapChoices.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩)
      (mem_filter.mpr ⟨mem_powerset.mpr (mem_gapChoices.mp (mem_filter.mp hb).1).1,(mem_filter.mp hb).2⟩)
    exact he

#print axioms numerator_fiber_projection
#print axioms numerator_fiber_count
#print axioms gap_numerator_fiber_count
end Erdos287

namespace Erdos287
open Finset
open scoped BigOperators Classical
theorem labeled_isolated_weight_injective (P : Finset Nat) (w m : Nat→Nat)
    (h : ∀ p∈P,¬m p∣w p)
    (hd : ∀ p∈P,∀ q∈P,p≠q→m p∣w q) :
    Set.InjOn (fun S : Finset Nat=>∑ p∈S,w p) (↑P.powerset : Set (Finset Nat)) := by
  classical
  intro S hS T hT he
  have hs : S⊆P := mem_powerset.mp hS
  have ht : T⊆P := mem_powerset.mp hT
  have single : ∀ A B : Finset Nat,A⊆P→B⊆P→
      (∑ p∈A,w p)=(∑ p∈B,w p)→A⊆B := by
    intro A B ha hb hab p hp
    by_contra hn
    have hpp := ha hp
    have hB : m p∣∑ q∈B,w q := dvd_sum (fun q hq=>hd p hpp q (hb hq) (fun e=>hn (e ▸ hq)))
    have hE : m p∣∑ q∈A.erase p,w q := dvd_sum (fun q hq=>
      hd p hpp q (ha (mem_erase.mp hq).2) (fun e=>(mem_erase.mp hq).1 e.symm))
    have hA : m p∣∑ q∈A,w q := by rw [hab];exact hB
    rw [←sum_erase_add _ _ hp] at hA
    exact h p hpp ((Nat.dvd_add_iff_right hE).mpr hA)
  exact Subset.antisymm (single S T hs ht he) (single T S ht hs he.symm)

theorem labeled_isolated_projection (U P : Finset Nat) (w m : Nat→Nat) (T : Nat)
    (_hP : P⊆U) (hi : ∀ p∈P,¬m p∣w p)
    (hd : ∀ p∈P,∀ q∈P,p≠q→m p∣w q) :
    Set.InjOn (fun S : Finset Nat=>S\P)
      (↑(U.powerset.filter (fun S=>∑ d∈S,w d=T)) : Set (Finset Nat)) := by
  classical
  intro A hA B hB hdiff
  have ha := mem_filter.mp hA
  have hb := mem_filter.mp hB
  have hAP : A∩P⊆P := inter_subset_right
  have hBP : B∩P⊆P := inter_subset_right
  have hAd : Disjoint (A\P) (A∩P) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
  have hBd : Disjoint (B\P) (B∩P) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hy).2
  have hAu : (A\P)∪(A∩P)=A := by ext x; simp
  have hBu : (B\P)∪(B∩P)=B := by ext x; simp
  have hsumA : (∑ d∈A\P,w d)+(∑ d∈A∩P,w d)=T := by
    rw [←sum_union hAd,hAu,ha.2]
  have hsumB : (∑ d∈B\P,w d)+(∑ d∈B∩P,w d)=T := by
    rw [←sum_union hBd,hBu,hb.2]
  change A\P=B\P at hdiff
  rw [hdiff] at hsumA
  have he : (∑ d∈A∩P,w d)=(∑ d∈B∩P,w d) := by omega
  have hi' := labeled_isolated_weight_injective P w m hi hd (mem_powerset.mpr hAP)
    (mem_powerset.mpr hBP) he
  rw [←hAu,←hBu,hdiff,hi']

#print axioms labeled_isolated_weight_injective
#print axioms labeled_isolated_projection
end Erdos287

namespace Erdos287
open Finset
open scoped BigOperators Classical
/-- A mixed isolation family yields the same sharper gap-fiber
bound. The isolated weights may be composite denominators with
different prime-power witnesses. -/
theorem labeled_gap_numerator_fiber_count (U P : Finset Nat) (w m : Nat→Nat) (T : Nat)
    (hP : P⊆U) (hi : ∀ p∈P,¬m p∣w p)
    (hd : ∀ p∈P,∀ q∈P,p≠q→m p∣w q) :
    ((gapChoices U).filter (fun S=>∑ d∈S,w d=T)).card≤(gapChoices (U\P)).card := by
  classical
  apply card_le_card_of_injOn (fun S : Finset Nat=>S\P)
  · intro S hs
    have h := mem_gapChoices.mp (mem_filter.mp hs).1
    exact mem_gapChoices.mpr
      ⟨fun d hd=>mem_sdiff.mpr ⟨h.1 (mem_sdiff.mp hd).1,(mem_sdiff.mp hd).2⟩,
       fun a ha b hb=>h.2 a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1⟩
  · intro A ha B hb he
    apply labeled_isolated_projection U P w m T hP hi hd
      (mem_filter.mpr ⟨mem_powerset.mpr (mem_gapChoices.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩)
      (mem_filter.mpr ⟨mem_powerset.mpr (mem_gapChoices.mp (mem_filter.mp hb).1).1,(mem_filter.mp hb).2⟩)
    exact he

#print axioms labeled_gap_numerator_fiber_count
end Erdos287

namespace Erdos287
open Finset
open scoped BigOperators Classical
/-- If a target has a nonempty fiber and every isolated choice
is enough to distinguish the fiber, a gap-valid projection
with at most one member leaves at most one full solution. This
does not assert that the remaining candidate really works. -/
theorem isolated_fiber_unique_when_projection_singleton (U P : Finset Nat)
    (w m : Nat→Nat) (T : Nat) (hP : P⊆U)
    (hi : ∀ p∈P,¬m p∣w p)
    (hd : ∀ p∈P,∀ q∈P,p≠q→m p∣w q)
    (hcard : (gapChoices (U\P)).card≤1) :
    ((gapChoices U).filter (fun S=>∑ d∈S,w d=T)).card≤1 :=
  (labeled_gap_numerator_fiber_count U P w m T hP hi hd).trans hcard

#print axioms isolated_fiber_unique_when_projection_singleton
end Erdos287
