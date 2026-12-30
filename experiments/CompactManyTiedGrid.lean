import CompactTiedPoleAggregate
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- A common cofactor grid suffices for any number of tied rows. -/
theorem many_tied_grid_depth {ι:Type*} (I:Finset ι) (N C:ι→ℕ) (p e L:ℕ)
    (hp:p.Prime) (hL:0<L) (hLp:¬p∣L)
    (hC:∀ i∈I,0<C i∧C i∣L) (hN:∀ i∈I,0<N i) (hI:I.Nonempty):
    (∑ i∈I,(N i:ℚ)/(p^e*C i:ℕ)).den.factorization p=
      e-(∑ i∈I,N i*(L/C i)).factorization p := by
  let T:=∑ i∈I,N i*(L/C i)
  have hT:0<T:=by
    obtain ⟨i,hi⟩:=hI
    have h:0<L/C i:=Nat.div_pos (Nat.le_of_dvd hL (hC i hi).2) (hC i hi).1
    exact (Nat.mul_pos (hN i hi) h).trans_le (Finset.single_le_sum (f:=fun j=>N j*(L/C j)) (fun j hj=>Nat.zero_le _) hi)
  have hEq:(∑ i∈I,(N i:ℚ)/(p^e*C i:ℕ))=(T:ℚ)/(p^e*L:ℕ):=by
    dsimp [T]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    have hmul:((L/C i:ℕ):ℚ)*(C i:ℚ)=L:=by exact_mod_cast Nat.div_mul_cancel (hC i hi).2
    have hc0:(C i:ℚ)≠0:=by exact_mod_cast (hC i hi).1.ne'
    have hp0:(p:ℚ)≠0:=by exact_mod_cast hp.ne_zero
    have hl0:(L:ℚ)≠0:=by exact_mod_cast hL.ne'
    field_simp
    nlinarith
  rw [hEq,power_grid_den_factorization p e T L hp hT hL]
  have hv:L.factorization p=0:=by
    by_contra! hn
    have h:1≤L.factorization p:=by omega
    have hh:p^1∣L:=(hp.pow_dvd_iff_le_factorization hL.ne').mpr h
    exact hLp (by simpa using hh)
  rw [hv,Nat.add_zero]
#print axioms many_tied_grid_depth
end Erdos287.CompactPole
