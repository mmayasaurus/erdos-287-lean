module
public import RowFixedPoint
@[expose] public section
namespace Erdos287
def patterns47 : List (List Bool) := [[false,false,false,false,false,false,false,false],[true,false,true,true,false,false,false,false],[true,false,true,false,true,true,false,false],[false,false,true,false,true,false,true,false],[true,true,false,true,true,false,false,true],[true,true,false,false,false,false,true,true]]
theorem row47_patterns : ∀ a b c d e f g h : Bool,
    47 ∣ ((if a then 6930 else 0)+(if b then 5544 else 0)+(if c then 4620 else 0)+(if d then 3960 else 0)+(if e then 3465 else 0)+(if f then 3080 else 0)+(if g then 2772 else 0)+(if h then 2520 else 0) : Nat) →
    [a,b,c,d,e,f,g,h] ∈ patterns47 := by decide +kernel
def patterns53 : List (List Bool) := [[false,false,false,false,false,false],[false,false,true,true,false,true]]
theorem row53_patterns : ∀ a b c d e f : Bool,
    53 ∣ ((if a then 630 else 0)+(if b then 504 else 0)+(if c then 420 else 0)+(if d then 360 else 0)+(if e then 315 else 0)+(if f then 280 else 0) : Nat) →
    [a,b,c,d,e,f] ∈ patterns53 := by decide +kernel
def patterns59 : List (List Bool) := [[false,false,false,false,false,false],[true,false,true,true,true,false],[false,false,true,true,false,true]]
theorem row59_patterns : ∀ a b c d e f : Bool,
    59 ∣ ((if a then 280 else 0)+(if b then 210 else 0)+(if c then 168 else 0)+(if d then 140 else 0)+(if e then 120 else 0)+(if f then 105 else 0) : Nat) →
    [a,b,c,d,e,f] ∈ patterns59 := by decide +kernel
def patterns67 : List (List Bool) := [[false,false,false,false,false]]
theorem row67_patterns : ∀ a b c d e : Bool,
    67 ∣ ((if a then 140 else 0)+(if b then 105 else 0)+(if c then 84 else 0)+(if d then 70 else 0)+(if e then 60 else 0) : Nat) →
    [a,b,c,d,e] ∈ patterns67 := by decide +kernel
theorem four_row_165_520 (b : Nat→Bool)
    (h47 : rowAllowed [188,235,282,329,376,423,470,517] patterns47 b)
    (h53 : rowAllowed [212,265,318,371,424,477] patterns53 b)
    (h59 : rowAllowed [177,236,295,354,413,472] patterns59 b)
    (h67 : rowAllowed [201,268,335,402,469] patterns67 b)
    (hg : ∀ n,b n=true ∨ b (n+1)=true) : False := by
  have h424 := row_propagation_sound [212,265,318,371,424,477] patterns53 b (fun _=>none)
    h53 (by simp) ⟨4,by decide⟩ false (by intro pat hp _; simp [patterns53] at hp; rcases hp with rfl|rfl <;> decide)
  have h236 := row_propagation_sound [177,236,295,354,413,472] patterns59 b (fun _=>none)
    h59 (by simp) ⟨1,by decide⟩ false (by intro pat hp _; simp [patterns59] at hp; rcases hp with rfl|rfl|rfl <;> decide)
  have h469 := row_propagation_sound [201,268,335,402,469] patterns67 b (fun _=>none)
    h67 (by simp) ⟨4,by decide⟩ false (by intro pat hp _; simp [patterns67] at hp; subst pat; decide)
  change b 424=false at h424
  change b 236=false at h236
  change b 469=false at h469
  have h423 : b 423=true := by simpa [h424] using hg 423
  have h235 : b 235=true := by simpa [h236] using hg 235
  have h470 : b 470=true := by simpa [h469] using hg 469
  have bad : ∀ pat∈patterns47, ¬(pat[1]?=some true ∧ pat[5]?=some true ∧ pat[6]?=some true) := by decide +kernel
  apply bad (List.map b [188,235,282,329,376,423,470,517]) h47
  simp [h423,h235,h470]

#print axioms four_row_165_520
end Erdos287
