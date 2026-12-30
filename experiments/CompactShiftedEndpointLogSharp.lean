import CompactTrimAllScale
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- An additive offset need not compromise injectivity of logarithmic
exponent blocks if the geometric multiplier is at least twice every
tracked prime. -/
theorem shifted_endpoint_log_block_sharp (G B C m p:ℕ) (hG:2≤G) (hB:0<B)
    (hC:C≤B) (h2:2≤p) (hp:2*p≤G):
    let X:=fun i=>B*G^i+C
    let E:=Nat.log p (B+C)
    let a:=fun i=>Nat.log p (X i)-E
    (∀ i<m,a i≤m*(Nat.log 2 G+1)) ∧ Set.InjOn a (↑(Finset.range m):Set ℕ) ∧
      ∀ i<m,Nat.log p (X i)=E+a i := by
  dsimp only
  let X:=fun i=>B*G^i+C
  let E:=Nat.log p (B+C)
  let a:=fun i=>Nat.log p (X i)-E
  have h0:0<B+C:=by omega
  have hupper:B+C<p^(E+1):=Nat.lt_pow_succ_log_self (by omega) _
  have hX:∀ i,0<X i:=fun i=>by dsimp [X]; positivity
  let k:=Nat.log 2 G+1
  have hGpow:G≤p^k:=(Nat.lt_pow_succ_log_self (by decide:1<2) G).le.trans (Nat.pow_le_pow_left h2 k)
  have hmono:∀ i,E≤Nat.log p (X i):=by
    intro i
    apply Nat.log_mono_right
    have hh:=Nat.mul_le_mul_left B (Nat.one_le_pow i G (by omega))
    dsimp [X]
    omega
  refine ⟨?_,?_,fun i hi=>by change Nat.log p (X i)=E+(Nat.log p (X i)-E);have :=hmono i;omega⟩
  · intro i hi
    have hx:X i≤(B+C)*G^i:=by
      dsimp [X]
      have hh:=Nat.mul_le_mul_left C (Nat.one_le_pow i G (by omega))
      rw [Nat.add_mul]
      omega
    have hb:X i<p^(E+1+i*k):=by
      have hmul:=Nat.mul_lt_mul_of_pos_right hupper (pow_pos (show 0<G by omega) i)
      apply hx.trans_lt (hmul.trans_le ?_)
      rw [pow_add p (E+1) (i*k),Nat.mul_comm i k,pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hGpow i)
    have hl:Nat.log p (X i)<E+1+i*k:=(Nat.log_lt_iff_lt_pow (by omega) (hX i).ne').mpr hb
    have hbound:i*k≤m*k:=Nat.mul_le_mul_right _ hi.le
    change Nat.log p (X i)-E≤m*k
    omega
  · intro i hi j hj he
    have hstrict:∀ i j:ℕ,i<j→Nat.log p (X i)<Nat.log p (X j):=by
      intro i j hij
      let L:=Nat.log p (X i)
      have hL:p^L≤X i:=Nat.pow_log_le_self _ (hX i).ne'
      have hpow:G^(i+1)≤G^j:=Nat.pow_le_pow_right (by omega) (by omega)
      have hXi:X i≤2*(B*G^i):=by
        have hh:=Nat.mul_le_mul_left B (Nat.one_le_pow i G (by omega))
        dsimp [X]
        omega
      have hpX:p*X i≤X j:=by
        calc
          p*X i≤p*(2*(B*G^i)):=Nat.mul_le_mul_left _ hXi
          _=(B*G^i)*(2*p):=by ring
          _≤(B*G^i)*G:=Nat.mul_le_mul_left _ hp
          _=B*G^(i+1):=by rw [pow_succ];ring
          _≤B*G^j:=Nat.mul_le_mul_left B hpow
          _≤X j:=by dsimp [X];omega
      have hB':p^(L+1)≤X j:=by
        rw [pow_succ']
        exact (Nat.mul_le_mul_left p hL).trans hpX
      exact (Nat.le_log_of_pow_le (by omega) hB')
    have h1:=hmono i
    have h2':=hmono j
    change Nat.log p (X i)-E=Nat.log p (X j)-E at he
    rcases lt_trichotomy i j with h|h|h
    · have :=hstrict i j h;omega
    · exact h
    · have :=hstrict j i h;omega
#print axioms shifted_endpoint_log_block_sharp
end Erdos287.FreeLayerLift
