import CompactOddMass
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem odd_exp_square_le (p e:ℕ) (hp:3≤p):e^2≤p^e:=by
  induction e with
  | zero=>simp
  | succ e ih =>
    change (e+1)^2≤p^e*p
    by_cases h:e=0
    · simp [h];omega
    by_cases h':e=1
    · rw [h',pow_one]
      nlinarith
    have he:2≤e:=by omega
    have h1:=Nat.mul_le_mul_right (p^e) hp
    have h2:=Nat.mul_le_mul_left 3 ih
    have h3:(e+1)^2≤3*e^2:=by nlinarith
    exact h3.trans (h2.trans (by simpa [Nat.mul_comm] using h1))

theorem odd_pool_budget (H B C:ℕ) (e:ℕ→ℕ) (hC:0<C)
    (hB:((max 3 (lowerSevenFamily H).cap*(oddFamily H).card+1)*C)^2≤B)
    (hpw:∀ p∈oddFamily H,p^(e p)≤B):
    ((oddFamily H).biUnion (oddRow H e)).card*C≤B := by
  let K:=max 3 (lowerSevenFamily H).cap
  let I:=oddFamily H
  let Z:=K*I.card
  let T:=(Z+1)*C
  have hh:∀ p∈I,e p*T≤B:=by
    intro p hp
    have he:(e p)^2≤B:=(odd_exp_square_le p (e p) (oddFamily_props H p hp).2.1).trans (hpw p hp)
    have hc:T^2≤B:=hB
    by_contra! hn
    have eq:(e p*T)^2=(e p)^2*T^2:=by ring
    have h2:(e p)^2*T^2≤B*B:=Nat.mul_le_mul he hc
    have h3:=Nat.pow_lt_pow_left hn (by decide:2≠0)
    rw [eq,pow_two] at h3
    omega
  have hcard: (I.biUnion (oddRow H e)).card≤∑ p∈I,K*e p:=by
    apply Finset.card_biUnion_le.trans
    exact Finset.sum_le_sum (fun p hp=>odd_row_card H p e hp)
  have hs:(∑ p∈I,K*e p)*T ≤ Z*B:=by
    rw [Finset.sum_mul]
    calc
      _≤∑ _p∈I,K*B:=by
        apply Finset.sum_le_sum
        intro p hp
        have h:=hh p hp
        nlinarith
      _=Z*B:=by simp [Z];ring
  have hCT: (I.biUnion (oddRow H e)).card*T≤Z*B:=(Nat.mul_le_mul_right _ hcard).trans hs
  change (I.biUnion (oddRow H e)).card*((Z+1)*C)≤Z*B at hCT
  by_contra! hn
  have hmul:=Nat.mul_lt_mul_of_pos_right hn (show 0<Z+1 by omega)
  nlinarith

#print axioms odd_pool_budget
end Erdos287.FreeLayerLift
