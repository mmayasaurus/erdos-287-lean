module
public import Mathlib.Data.Finset.Card
@[expose] public section
namespace Erdos287
open Finset
/-- Almost all residues can be attained while any one prescribed
target is missing. This explains the deterministic limitation of
a small hole-count estimate. -/
theorem singleton_missing_target (p t : ℕ) (ht : t<p) :
    ∃ S : Finset ℕ, S⊆range p ∧ t∉S ∧ S.card=p-1 := by
  refine ⟨(range p).erase t,erase_subset _ _,notMem_erase _ _,?_⟩
  rw [card_erase_of_mem (mem_range.mpr ht),card_range]

/-- Two single-contact requests can be supported even if the joint
request is absent and exactly one modular remainder is missing. -/
theorem two_supported_one_missing (p a b c : ℕ)
    (ha : a<p) (hb : b<p) (hc : c<p) (hac : a≠c) (hbc : b≠c) :
    ∃ S : Finset ℕ, S⊆range p ∧ a∈S ∧ b∈S ∧ c∉S ∧ S.card=p-1 := by
  refine ⟨(range p).erase c,erase_subset _ _,?_ ,?_ ,notMem_erase _ _,?_⟩
  · exact mem_erase.mpr ⟨hac,mem_range.mpr ha⟩
  · exact mem_erase.mpr ⟨hbc,mem_range.mpr hb⟩
  · rw [card_erase_of_mem (mem_range.mpr hc),card_range]
#print axioms two_supported_one_missing
end Erdos287
