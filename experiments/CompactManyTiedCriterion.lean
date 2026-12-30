import CompactManyTiedGrid
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0

/-- Exact tied-row cancellation at a requested surviving level. -/
theorem tied_grid_clears_level_iff {ι:Type*} (I:Finset ι) (N C:ι→ℕ) (p e L d:ℕ)
    (hp:p.Prime) (hL:0<L) (hLp:¬p∣L)
    (hC:∀ i∈I,0<C i∧C i∣L) (hN:∀ i∈I,0<N i) (hI:I.Nonempty):
    (∑ i∈I,(N i:ℚ)/(p^e*C i:ℕ)).den.factorization p≤d ↔
      p^(e-d)∣∑ i∈I,N i*(L/C i) := by
  have hT:0<∑ i∈I,N i*(L/C i):=by
    obtain ⟨i,hi⟩:=hI
    have h:0<L/C i:=Nat.div_pos (Nat.le_of_dvd hL (hC i hi).2) (hC i hi).1
    exact (Nat.mul_pos (hN i hi) h).trans_le (Finset.single_le_sum (f:=fun j=>N j*(L/C j)) (fun j hj=>Nat.zero_le _) hi)
  rw [many_tied_grid_depth I N C p e L hp hL hLp hC hN hI,
    hp.pow_dvd_iff_le_factorization hT.ne']
  omega

theorem tied_grid_clears_prime_iff {ι:Type*} (I:Finset ι) (N C:ι→ℕ) (p e L:ℕ)
    (hp:p.Prime) (hL:0<L) (hLp:¬p∣L)
    (hC:∀ i∈I,0<C i∧C i∣L) (hN:∀ i∈I,0<N i) (hI:I.Nonempty):
    ¬p∣(∑ i∈I,(N i:ℚ)/(p^e*C i:ℕ)).den ↔
      p^e∣∑ i∈I,N i*(L/C i) := by
  let r:ℚ:=∑ i∈I,(N i:ℚ)/(p^e*C i:ℕ)
  have hh:p∣r.den↔1≤r.den.factorization p:=by
    simpa using (hp.pow_dvd_iff_le_factorization (n:=r.den) (k:=1) r.den_ne_zero)
  change (¬p∣r.den)↔_
  rw [hh,not_le]
  have he:r.den.factorization p<1↔r.den.factorization p≤0:=by omega
  rw [he]
  simpa [r] using tied_grid_clears_level_iff I N C p e L 0 hp hL hLp hC hN hI
#print axioms tied_grid_clears_level_iff
#print axioms tied_grid_clears_prime_iff
end Erdos287.CompactPole
