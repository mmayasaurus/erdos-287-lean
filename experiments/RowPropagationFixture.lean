module
public import RowFixedPoint
@[expose] public section
namespace Erdos287
/-- The 17-row permits either no sites or 17,34,85. Since both
patterns omit 68, the 23-row omission 69 contradicts the gap rule. -/
theorem coupled_row_17_23 (b : Nat→Bool)
    (h17 : rowAllowed [17,34,51,68,85]
      [[false,false,false,false,false],[true,true,false,false,true]] b)
    (h23 : rowAllowed [23,46,69,92] [[false,false,false,false]] b)
    (hg : ∀ n,b n=true ∨ b (n+1)=true) : False := by
  have h68 := row_propagation_sound [17,34,51,68,85]
    [[false,false,false,false,false],[true,true,false,false,true]] b (fun _=>none)
    h17 (by simp) (⟨3,by decide⟩) false (by intro pat hp _; simp at hp; rcases hp with rfl|rfl <;> decide)
  have h69 := row_propagation_sound [23,46,69,92]
    [[false,false,false,false]] b (fun _=>none)
    h23 (by simp) (⟨2,by decide⟩) false (by intro pat hp _; simp at hp; subst pat; decide)
  have ht := hg 68
  change b 68=false at h68
  change b 69=false at h69
  simp [h68,h69] at ht

#print axioms coupled_row_17_23
end Erdos287

namespace Erdos287
/-- Genuine propagated contradiction: the 2-row omits 64 and the
17-row omits 51. The gap rule then requires both 65 and 52, but no
pattern of the 13-row permits these two sites together. -/
theorem propagated_three_row_17_100 (b : Nat→Bool)
    (h2 : rowAllowed [64] [[false]] b)
    (h17 : rowAllowed [17,34,51,68,85]
      [[false,false,false,false,false],[true,true,false,false,true]] b)
    (h13 : rowAllowed [26,39,52,65,78,91]
      [[false,false,false,false,false,false],
       [true,true,true,false,false,false],
       [true,false,false,true,true,false],
       [true,true,false,true,false,true],
       [false,false,false,false,true,true],
       [true,true,true,false,true,true]] b)
    (hg : ∀ n,b n=true ∨ b (n+1)=true) : False := by
  have h64 := row_propagation_sound [64] [[false]] b (fun _=>none)
    h2 (by simp) (⟨0,by decide⟩) false (by intro pat hp _; simp at hp; subst pat; decide)
  have h51 := row_propagation_sound [17,34,51,68,85]
    [[false,false,false,false,false],[true,true,false,false,true]] b (fun _=>none)
    h17 (by simp) (⟨2,by decide⟩) false (by intro pat hp _; simp at hp; rcases hp with rfl|rfl <;> decide)
  change b 64=false at h64
  change b 51=false at h51
  have h65 := row_gap_propagation b 64 hg h64
  have h52 := row_gap_propagation b 51 hg h51
  let known : Nat→Option Bool := fun n => if n=52 ∨ n=65 then some true else none
  have hknown : ∀ n v,known n=some v → b n=v := by
    intro n v hv
    simp only [known] at hv
    split at hv
    · rename_i hn
      rcases hn with rfl|rfl
      · simpa [h52] using hv.symm
      · simpa [h65] using hv.symm
    · contradiction
  have hh := row_filter_sound _ _ b known h13 hknown
  have hbad : ¬ ∃ pat∈([[false,false,false,false,false,false],
       [true,true,true,false,false,false],
       [true,false,false,true,true,false],
       [true,true,false,true,false,true],
       [false,false,false,false,true,true],
       [true,true,true,false,true,true]] : List (List Bool)),
       matchesKnown [26,39,52,65,78,91] pat known := by
    intro ⟨pat,hp,hm⟩
    have h1 := hm (⟨2,by decide⟩) true (by decide)
    have h2 := hm (⟨3,by decide⟩) true (by decide)
    have hc : ∀ x∈([[false,false,false,false,false,false],
       [true,true,true,false,false,false],
       [true,false,false,true,true,false],
       [true,true,false,true,false,true],
       [false,false,false,false,true,true],
       [true,true,true,false,true,true]] : List (List Bool)),
       ¬(x[2]?=some true ∧ x[3]?=some true) := by decide +kernel
    exact hc pat hp ⟨h1,h2⟩
  exact hbad hh

#print axioms propagated_three_row_17_100
end Erdos287
