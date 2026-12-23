module
public import RowCompatibility
@[expose] public section
namespace Erdos287
/-- A surviving row pattern must agree with every known assignment.
An impossible filtered row therefore rules out the total assignment. -/
def matchesKnown (sites : List Nat) (pat : List Bool) (known : Nat→Option Bool) : Prop :=
  ∀ i : Fin sites.length, ∀ v, known sites[i.val]=some v → pat[i.val]?=some v

theorem row_filter_sound (sites : List Nat) (patterns : List (List Bool))
    (b : Nat→Bool) (known : Nat→Option Bool)
    (h : rowAllowed sites patterns b)
    (hk : ∀ n v, known n=some v → b n=v) :
    ∃ pat∈patterns,matchesKnown sites pat known := by
  refine ⟨sites.map b,h,?_⟩
  intro i v hv
  rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt]
  simp [hk _ _ hv]

/-- Forced values from the remaining patterns are valid, even when
rows have already been filtered by other rows. -/
theorem row_propagation_sound (sites : List Nat) (patterns : List (List Bool))
    (b : Nat→Bool) (known : Nat→Option Bool)
    (h : rowAllowed sites patterns b)
    (hk : ∀ n v,known n=some v → b n=v)
    (i : Fin sites.length) (v : Bool)
    (hf : ∀ pat∈patterns,matchesKnown sites pat known → pat[i.val]?=some v) :
    b sites[i.val]=v := by
  have hm : matchesKnown sites (sites.map b) known := by
    intro j u hu
    rw [List.getElem?_map,List.getElem?_eq_getElem j.isLt]
    simp [hk _ _ hu]
  have hv := hf (sites.map b) h hm
  simpa only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some,Option.some.injEq] using hv

theorem row_gap_propagation (b : Nat→Bool) (n : Nat)
    (h : ∀ n,b n=true ∨ b (n+1)=true) (hn : b n=false) :
    b (n+1)=true := by simpa [hn] using h n

#print axioms row_filter_sound
#print axioms row_propagation_sound
#print axioms row_gap_propagation
end Erdos287
