import GreedyZeroSumBlock
import Mathlib.Tactic
open scoped BigOperators Pointwise
/-- Entirely integral Bernoulli threshold, sufficient for the greedy expansion. -/
theorem greedy_integer_power (p n k L : ℕ) (hn : 0<n)
    (hp : p≤2^L) (hk : 2*n*L≤k) :
    p*(2*n)^k<2*(2*n+1)^k := by
  have hbase : 0<2*n := by omega
  have hb := pow_add_mul_le_add_pow (R:=ℕ) (a:=2*n) (b:=1) (by omega) (by omega) (2*n)
  have he : (2*n)^(2*n-1)*(2*n)=(2*n)^(2*n) := by
    rw [←pow_succ,show 2*n-1+1=2*n by omega]
  simp only [Nat.cast_id] at hb
  have hb' : 2*(2*n)^(2*n)≤(2*n+1)^(2*n) := by
    rw [mul_one,show 2*n*(2*n)^(2*n-1)=(2*n)^(2*n) by rw [mul_comm,he]] at hb
    omega
  have hL := Nat.pow_le_pow_left hb' L
  rw [mul_pow,←pow_mul,←pow_mul] at hL
  have hk' : k=2*n*L+(k-2*n*L) := by omega
  have hh : 2^L*(2*n)^k≤(2*n+1)^k := by
    conv_lhs => rw [hk',pow_add,←mul_assoc]
    conv_rhs => rw [hk',pow_add]
    exact Nat.mul_le_mul hL (Nat.pow_le_pow_left (by omega : 2*n≤2*n+1) _)
  have hp' := Nat.mul_le_mul_right ((2*n)^k) hp
  have hpos : 0<(2*n+1)^k := Nat.pow_pos (by omega)
  omega
#print axioms greedy_integer_power
/-- For n=ceil(p/t), the parameters t and L can be chosen by integer arithmetic:
p≤n*t and n*t≤p+t (ceiling bound). -/
theorem greedy_integer_size (p n t L : ℕ) (ht : 0<t)
    (hL : 4*L≤t) (hsq : 4*p*L≤t*t)
    (hceil : n*t≤p+t) : 2*n*L≤t := by
  have h₁ := Nat.mul_le_mul_right (4*L) hceil
  have h₂ := Nat.mul_le_mul_left t hL
  have hh : (2*n*L)*t≤t*t := by nlinarith
  exact Nat.le_of_mul_le_mul_right hh ht
#print axioms greedy_integer_size
section
variable {p : ℕ} [NeZero p]
/-- Two blocks of at least 2t distinct nonzero residues suffice under
the integer threshold. -/
theorem greedy_integer_blocks (hp : p.Prime) (A B : Finset (ZMod p))
    (hd : Disjoint A B) (ha : 0∉A) (hb : 0∉B) (n t L : ℕ)
    (hn : 0<n) (ht : 0<t)
    (hAs : 2*t≤A.card) (hBs : 2*t≤B.card)
    (hcap : p≤n*t) (hpow : p≤2^L) (hk : 2*n*L≤t) :
    ∃ C⊆A∪B,C.Nonempty ∧ (∑ i∈C,i)=0 := by
  apply greedy_zero_sum_blocks hp A B hd ha hb n t hn (by omega) (by omega)
  · have hh := Nat.mul_le_mul_left n (show t≤A.card-t by omega)
    omega
  · have hh := Nat.mul_le_mul_left n (show t≤B.card-t by omega)
    omega
  · exact greedy_integer_power p n t L hn hpow hk
#print axioms greedy_integer_blocks
end
