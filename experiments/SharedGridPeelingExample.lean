import SharedGridFamilyPeeling
open scoped BigOperators
namespace Erdos287
/-- Even with enormous individual grids, private factors can be
    eliminated. Each row's shared grid is tiny in this path example.
    The exact integer target must be zero. -/
theorem shared_grid_path_example (x:Fin 3→ℚ) (t:ℚ)
    (ht:t.den∣1) (hs:∑ i:Fin 3,x i=t)
    (h0:(x 0).den∣2*1000000007)
    (h1:(x 1).den∣2*3*1000000009)
    (h2:(x 2).den∣3*1000000033)
    (hm:∀ i:Fin 3,|x i|≤1/1000) : t=0 := by
  let C : Fin 3→ℕ := ![2*1000000007,2*3*1000000009,3*1000000033]
  apply shared_grid_peeling Finset.univ x C (fun _=>1) 1000 1 t
    (by decide) hs ht _ _ _
  · intro i hi
    fin_cases i
    · simpa [C] using h0
    · simpa [C] using h1
    · simpa [C] using h2
  · intro i hi
    exact hm i
  · intro U hU he
    obtain ⟨i,hi⟩ := he
    refine ⟨i,hi,?_⟩
    have hsub : U.erase i⊆Finset.univ.erase i := Finset.erase_subset_erase _ hU
    have hD := Finset.lcm_dvd (f:=C) (s:=U.erase i) (fun j hj=>Finset.dvd_lcm (hsub hj))
    have hG : Nat.gcd (C i) (Nat.lcm 1 ((U.erase i).lcm C))∣
      Nat.gcd (C i) (Nat.lcm 1 ((Finset.univ.erase i).lcm C)) := Nat.dvd_gcd
        (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans
          (Nat.lcm_dvd (Nat.dvd_lcm_left _ _) (hD.trans (Nat.dvd_lcm_right _ _))))
    have hpos : 0<Nat.gcd (C i) (Nat.lcm 1 ((U.erase i).lcm C)) := by
      apply Nat.gcd_pos_of_pos_left
      fin_cases i <;> decide
    refine ⟨hpos,?_⟩
    have hbound : Nat.gcd (C i) (Nat.lcm 1 ((Finset.univ.erase i).lcm C))<1000 := by
      fin_cases i <;> decide
    have hpos' : 0<Nat.gcd (C i) (Nat.lcm 1 ((Finset.univ.erase i).lcm C)) := by
      apply Nat.gcd_pos_of_pos_left
      fin_cases i <;> decide
    simpa using (Nat.le_of_dvd hpos' hG).trans_lt hbound
#print axioms shared_grid_path_example
end Erdos287
