module
public import RowFixedPoint
@[expose] public section
namespace Erdos287
def edgepatterns47 : List (List Bool) := [[false,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false],[true,false,true,false,true,true,false,false],[false,false,true,false,true,false,true,false],[true,true,false,true,true,false,false,true],[true,true,false,false,false,false,true,true]]
theorem edge_row47_patterns : ∀ a b c d e f g h : Bool,
    47 ∣ ((if a then 6930 else 0)+(if b then 5544 else 0)+(if c then 4620 else 0)+(if d then 3960 else 0)+(if e then 3465 else 0)+(if f then 3080 else 0)+(if g then 2772 else 0)+(if h then 2520 else 0) : Nat) →
    [a,b,c,d,e,f,g,h] ∈ edgepatterns47 := by decide +kernel
def edgepatterns53 : List (List Bool) := [[false,false,false,false,false,false],[false,false,true,true,false,true]]
theorem edge_row53_patterns : ∀ a b c d e f : Bool,
    53 ∣ ((if a then 630 else 0)+(if b then 504 else 0)+(if c then 420 else 0)+(if d then 360 else 0)+(if e then 315 else 0)+(if f then 280 else 0) : Nat) →
    [a,b,c,d,e,f] ∈ edgepatterns53 := by decide +kernel
def edgepatterns59 : List (List Bool) := [[false,false,false,false,false,false],[true,false,true,true,true,false],[false,false,true,true,false,true]]
theorem edge_row59_patterns : ∀ a b c d e f : Bool,
    59 ∣ ((if a then 280 else 0)+(if b then 210 else 0)+(if c then 168 else 0)+(if d then 140 else 0)+(if e then 120 else 0)+(if f then 105 else 0) : Nat) →
    [a,b,c,d,e,f] ∈ edgepatterns59 := by decide +kernel
def edgepatterns67 : List (List Bool) := [[false,false,false,false,false]]
theorem edge_row67_patterns : ∀ a b c d e : Bool,
    67 ∣ ((if a then 140 else 0)+(if b then 105 else 0)+(if c then 84 else 0)+(if d then 70 else 0)+(if e then 60 else 0) : Nat) →
    [a,b,c,d,e] ∈ edgepatterns67 := by decide +kernel
theorem four_row_three_edges (b : Nat→Bool)
    (h47 : rowAllowed [188,235,282,329,376,423,470,517] edgepatterns47 b)
    (h53 : rowAllowed [212,265,318,371,424,477] edgepatterns53 b)
    (h59 : rowAllowed [177,236,295,354,413,472] edgepatterns59 b)
    (h67 : rowAllowed [201,268,335,402,469] edgepatterns67 b)
    (hgap235 : b 235=true ∨ b 236=true)
    (hgap423 : b 423=true ∨ b 424=true)
    (hgap469 : b 469=true ∨ b 470=true) : False := by
  have h424 := row_propagation_sound [212,265,318,371,424,477] edgepatterns53 b (fun _=>none)
    h53 (by simp) ⟨4,by decide⟩ false (by intro pat hp _; simp [edgepatterns53] at hp; rcases hp with rfl|rfl <;> decide)
  have h236 := row_propagation_sound [177,236,295,354,413,472] edgepatterns59 b (fun _=>none)
    h59 (by simp) ⟨1,by decide⟩ false (by intro pat hp _; simp [edgepatterns59] at hp; rcases hp with rfl|rfl|rfl <;> decide)
  have h469 := row_propagation_sound [201,268,335,402,469] edgepatterns67 b (fun _=>none)
    h67 (by simp) ⟨4,by decide⟩ false (by intro pat hp _; simp [edgepatterns67] at hp; subst pat; decide)
  change b 424=false at h424
  change b 236=false at h236
  change b 469=false at h469
  have h423 : b 423=true := by simpa [h424] using hgap423
  have h235 : b 235=true := by simpa [h236] using hgap235
  have h470 : b 470=true := by simpa [h469] using hgap469
  have bad : ∀ pat∈edgepatterns47, ¬(pat[1]?=some true ∧ pat[5]?=some true ∧ pat[6]?=some true) := by decide +kernel
  apply bad (List.map b [188,235,282,329,376,423,470,517]) h47
  simp [h423,h235,h470]

#print axioms four_row_three_edges
end Erdos287
