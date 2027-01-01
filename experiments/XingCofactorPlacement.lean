import XingProductJoin
open scoped BigOperators
namespace Erdos287

/-- Division places an independently chosen cofactor in the target interval.
The usable width loses at most two integer sites. -/
theorem xing_cofactor_placement (X Z B:ℕ) (hB:0<B) (hX:0<X) (hXZ:X≤Z) :
    let u:ℕ:=(X+B-1)/B
    let v:ℕ:=Z/B
    (0<u) ∧ (∀ d∈Finset.Icc u v,X≤B*d∧B*d≤Z) ∧
      Z-X≤B*(v-u+2) := by
  dsimp
  have hu : 0<(X+B-1)/B := Nat.div_pos (by omega) hB
  have h1 : X≤B*((X+B-1)/B) := by
    have hs:=Nat.mod_lt (X+B-1) hB
    have he:=Nat.mod_add_div (X+B-1) B
    omega
  have h2 : B*(Z/B)≤Z:=Nat.mul_div_le _ _
  have h3 : B*((X+B-1)/B)≤X+B-1:=Nat.mul_div_le _ _
  have h4 : Z < B*(Z/B+1):=by
    have hs:=Nat.mod_lt Z hB
    have he:=Nat.mod_add_div Z B
    rw [mul_add,mul_one]
    omega
  refine ⟨hu,?_,?_⟩
  · intro d hd
    obtain ⟨hl,hh⟩:=Finset.mem_Icc.mp hd
    exact ⟨h1.trans (Nat.mul_le_mul_left _ hl),(Nat.mul_le_mul_left _ hh).trans h2⟩
  · have hh : Z-X≤B*(Z/B+1) - B*((X+B-1)/B) + B := by omega
    have hsub := Nat.mul_sub_left_distrib B (Z/B+1) ((X+B-1)/B)
    rw [← hsub] at hh
    have hie : Z/B+1-(X+B-1)/B ≤ Z/B-((X+B-1)/B)+1 := by omega
    rw [show 2 = 1+1 by decide, ←add_assoc, mul_add,mul_one]
    exact hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_left B hie) B)

#print axioms xing_cofactor_placement
end Erdos287
