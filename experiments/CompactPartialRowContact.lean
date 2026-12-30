import CompactPoleLayerDominance
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- A positive cofactor row has an exact pole depth after partial cancellation. -/
theorem partial_row_depth (J:Finset ℕ) (p e C:ℕ) (hp:p.Prime) (hC:0<C)
    (hJ:∀ j∈J,0<j∧j∣C) (hn:J.Nonempty):
    (∑ j∈J,(1:ℚ)/(p^e*j:ℕ)).den.factorization p=
      e+C.factorization p-(∑ j∈J,C/j).factorization p := by
  let N:=∑ j∈J,C/j
  have hrow:(∑ j∈J,(1:ℚ)/(p^e*j:ℕ))=(N:ℚ)/(p^e*C:ℕ):=by
    dsimp [N]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have h:=hJ j hj
    have hEq:((C/j:ℕ):ℚ)*(j:ℚ)=C:=by exact_mod_cast Nat.div_mul_cancel h.2
    have hj0:(j:ℚ)≠0:=by exact_mod_cast h.1.ne'
    have hp0:(p:ℚ)≠0:=by exact_mod_cast hp.ne_zero
    have hC0:(C:ℚ)≠0:=by exact_mod_cast hC.ne'
    field_simp
    nlinarith [hEq]
  have hN:0<N:=by
    obtain ⟨j,hj⟩:=hn
    have hpos:0<C/j:=Nat.div_pos (Nat.le_of_dvd hC (hJ j hj).2) (hJ j hj).1
    exact hpos.trans_le (Finset.single_le_sum (fun b hb=>Nat.zero_le _) hj)
  rw [hrow,power_grid_den_factorization p e N C hp hN hC]

theorem partial_row_dominance (J:Finset ℕ) (p e C:ℕ) (y:ℚ) (hp:p.Prime) (hC:0<C)
    (hJ:∀ j∈J,0<j∧j∣C) (hn:J.Nonempty)
    (h:y.den.factorization p<e+C.factorization p-(∑ j∈J,C/j).factorization p):
    ((∑ j∈J,(1:ℚ)/(p^e*j:ℕ))+y).den.factorization p=
      e+C.factorization p-(∑ j∈J,C/j).factorization p := by
  have hh:=partial_row_depth J p e C hp hC hJ hn
  rw [←hh] at h ⊢
  exact den_factorization_strict_max _ _ _ hp h

/-- Concrete partial cancellation example: 1/18+1/36=1/12 loses
one power of three but retains another. The lower row 1/5 cannot
clear the surviving power. -/
theorem partial_row_fixture :
    ((1:ℚ)/18+1/36).den.factorization 3=1 ∧
    ((1:ℚ)/18+1/36+1/5).den.factorization 3=1 := by decide +kernel
#print axioms partial_row_dominance
#print axioms partial_row_fixture
end Erdos287.CompactPole
