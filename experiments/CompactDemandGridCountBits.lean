import CompactDemandGridBits
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
set_option exponentiation.threshold 10000000

theorem packed_grid_count_interval (E B L M k:ℕ) (xs:List ℕ) (hnd:xs.Nodup)
    (hB:gridNumerator E xs.toFinset<B) (hLM:L+M≤B)
    (hcheck:(positiveBits (fun x=>B+E/x) xs >>> (B*k+L)) &&& (2^M-1)=2^M-1):
    ∀ j<M,∃ U⊆xs.toFinset,U.card=k ∧ gridNumerator E U=L+j := by
  intro j hj
  have h:=congrArg (fun n:ℕ=>n.testBit j) hcheck
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one] at h
  simp [hj] at h
  obtain ⟨U,hU,he⟩:=positiveBits_sound (fun x=>B+E/x) xs hnd (B*k+L+j)
    (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at he
  change U.card*B+gridNumerator E U=B*k+L+j at he
  rw [Nat.mul_comm U.card B] at he
  have hnum:gridNumerator E U<B:=(Finset.sum_le_sum_of_subset hU).trans_lt hB
  have htar:L+j<B:=by omega
  have hmod:=congrArg (fun n:ℕ=>n%B) he
  rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hnum,
    Nat.add_assoc,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt htar] at hmod
  have hBp:0<B:=by omega
  have he':B*U.card=B*k:=by omega
  exact ⟨U,hU,Nat.eq_of_mul_eq_mul_left hBp he',hmod⟩

#print axioms packed_grid_count_interval
end Erdos287
