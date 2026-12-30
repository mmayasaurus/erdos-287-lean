import CompactAllTrimContacts
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- Geometric endpoint blocks supply injective exponent increments
for all tracked bases, with an explicit common bound. -/
theorem endpoint_log_block (H B m:ℕ) (hp:2≤H) (hB:0<B)
    (p:ℕ) (h2:2≤p) (hH:p≤H):
    let a:=fun i=>Nat.log p (B*H^i)-Nat.log p B
    (∀ i<m,a i≤m*H) ∧ Set.InjOn a (↑(Finset.range m):Set ℕ) ∧
      ∀ i<m,Nat.log p (B*H^i)=Nat.log p B+a i := by
  dsimp only
  let E:=Nat.log p B
  let a:=fun i=>Nat.log p (B*H^i)-E
  have hbase:p^E≤B:=Nat.pow_log_le_self _ hB.ne'
  have hupper:B<p^(E+1):=Nat.lt_pow_succ_log_self (by omega) B
  have hh:∀ i,0<B*H^i:=fun i=>Nat.mul_pos hB (pow_pos (by omega) _)
  have hHpow:H≤p^H:=by
    have h:=Nat.lt_two_pow_self (n:=H)
    exact h.le.trans (Nat.pow_le_pow_left h2 H)
  have hmono:∀ i,Nat.log p B≤Nat.log p (B*H^i):=by
    intro i
    apply Nat.log_mono_right
    simpa using Nat.mul_le_mul_left B (Nat.one_le_pow i H (by omega))
  refine ⟨?_,?_,fun i hi=>by dsimp [a,E] at *;have :=hmono i;omega⟩
  · intro i hi
    have hb:B*H^i<p^(E+1+i*H):=by
      have hmul:=Nat.mul_lt_mul_of_pos_right hupper (pow_pos (show 0<H by omega) i)
      apply hmul.trans_le
      rw [pow_add p (E+1) (i*H),Nat.mul_comm i H,pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hHpow i)
    have hl:Nat.log p (B*H^i)<E+1+i*H:=(Nat.log_lt_iff_lt_pow (by omega) (hh i).ne').mpr hb
    have hbound:i*H≤m*H:=Nat.mul_le_mul_right _ hi.le
    dsimp [a,E] at *
    omega
  · intro i hi j hj he
    have hstrict:∀ i j:ℕ,i<j→Nat.log p (B*H^i)<Nat.log p (B*H^j):=by
      intro i j hij
      let L:=Nat.log p (B*H^i)
      have hL:p^L≤B*H^i:=Nat.pow_log_le_self _ (hh i).ne'
      have hpow:H^(i+1)≤H^j:=Nat.pow_le_pow_right (by omega) (by omega)
      have hB':p^(L+1)≤B*H^j:=by
        rw [pow_succ]
        calc
          p^L*p≤(B*H^i)*H:=Nat.mul_le_mul hL hH
          _=B*H^(i+1):=by rw [pow_succ];ring
          _≤B*H^j:=Nat.mul_le_mul_left B hpow
      exact (Nat.le_log_of_pow_le (by omega) hB')
    have h1:=hmono i
    have h2:=hmono j
    change Nat.log p (B*H^i)-E=Nat.log p (B*H^j)-E at he
    rcases lt_trichotomy i j with h|h|h
    · have :=hstrict i j h;omega
    · exact h
    · have :=hstrict j i h;omega
#print axioms endpoint_log_block
end Erdos287.FreeLayerLift
