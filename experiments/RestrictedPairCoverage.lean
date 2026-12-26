import DigitReserveBudget
open scoped Pointwise BigOperators
namespace Erdos287

/-- A simple restricted two-sum bound: for any fixed residue, the
pairings x↦r−x leave at most one diagonal. A set of size more than
(p+1)/2 therefore realizes all residues by two distinct sites.
This separate elementary theorem avoids importing the deep
general restricted-sum theorem. -/
theorem distinct_pair_cover (p:ℕ) (hp:p.Prime) (hodd:2<p) (A:Finset (ZMod p))
    (hsize:p+1<2*A.card) :
    ∀ r:ZMod p,∃ x∈A,∃ y∈A,x≠y ∧ x+y=r := by
  classical
  letI : Fact p.Prime:=⟨hp⟩
  intro r
  let B:=A.image (fun x=>r-x)
  have hB:B.card=A.card:=Finset.card_image_of_injOn (fun x hx y hy he=>sub_right_injective he)
  have hU:=Finset.card_le_univ (s:=A∪B)
  rw [ZMod.card] at hU
  have hcard:=Finset.card_union_add_card_inter A B
  have hbig:1<(A∩B).card:=by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(A∩B).card by omega)
  have hmore:((A∩B).erase x).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨y,hy⟩:=hmore
  have hxy:y≠x:=(Finset.mem_erase.mp hy).1
  have hy':y∈A∩B:=(Finset.mem_erase.mp hy).2
  have hp2:(2:ZMod p)≠0 := by
    intro h
    have hv:=congrArg ZMod.val h
    have hv' : ((2:ℕ):ZMod p)=0 := by exact_mod_cast h
    have hh := (ZMod.natCast_eq_zero_iff _ _).mp hv'
    have hl := Nat.le_of_dvd (by decide : 0<2) hh
    omega
  have witness : ∀ z∈A∩B, z+z≠r→∃ x∈A,∃ y∈A,x≠y ∧ x+y=r := by
    intro z hz hne
    obtain ⟨ha,hb⟩:=Finset.mem_inter.mp hz
    obtain ⟨t,ht,he⟩:=Finset.mem_image.mp hb
    refine ⟨z,ha,t,ht,?_,?_⟩
    · intro h
      subst t
      exact hne (by linear_combination -he)
    · linear_combination -he
  by_cases h:x+x=r
  · apply witness y hy'
    intro hyh
    apply hxy
    apply mul_left_cancel₀ hp2
    calc
      _ = y+y:=by ring
      _ = r:=hyh
      _ = x+x:=h.symm
      _ = _:=by ring
  · exact witness x hx h
#print axioms distinct_pair_cover
end Erdos287
