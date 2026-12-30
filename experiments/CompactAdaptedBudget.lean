import CompactAdaptedJointApply
open scoped BigOperators
namespace Erdos287.FreeLayerLift.AdaptedMenuFamily
set_option maxHeartbeats 0
variable {H L V:ℕ} {e:ℕ→ℕ} {K:Finset ℕ}
theorem adapted_pool_budget (F:AdaptedMenuFamily H L V e K) (B C:ℕ)
    (hB:((F.cap*(oddFamily H).card+1)*C)^2≤B)
    (hpw:∀ p∈oddFamily H,p^(e p)≤B):
    ((oddFamily H).biUnion F.row).card*C≤B := by
  let I:=oddFamily H
  let Z:=F.cap*I.card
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
  have hcard: (I.biUnion F.row).card≤∑ p∈I,F.cap*e p:=by
    apply Finset.card_biUnion_le.trans
    exact Finset.sum_le_sum (fun p hp=>F.row_card p hp)
  have hs:(∑ p∈I,F.cap*e p)*T ≤ Z*B:=by
    rw [Finset.sum_mul]
    calc
      _≤∑ _p∈I,F.cap*B:=by
        apply Finset.sum_le_sum
        intro p hp
        have h:=hh p hp
        nlinarith
      _=Z*B:=by simp [Z];ring
  have hCT: (I.biUnion F.row).card*T≤Z*B:=(Nat.mul_le_mul_right _ hcard).trans hs
  change (I.biUnion F.row).card*((Z+1)*C)≤Z*B at hCT
  by_contra! hn
  have hmul:=Nat.mul_lt_mul_of_pos_right hn (show 0<Z+1 by omega)
  nlinarith

theorem dyadic_exp_square (e:ℕ) (he:4≤e):e^2≤2^e:=by
  induction e with
  | zero=>omega
  | succ e ih=>
    by_cases h:e=3
    · subst e; decide
    have h4:4≤e:=by omega
    have h1:=ih h4
    have h2:(e+1)^2≤2*e^2:=by nlinarith
    rw [show 2^(e+1)=2^e*2 by rw [pow_succ]]
    exact h2.trans (by omega)

theorem dyadic_budget (E B C:ℕ) (hE:4≤E) (hp:2^E≤B) (hc:C^2≤B):E*C≤B:=by
  have he: E^2≤B:=(dyadic_exp_square E hE).trans hp
  by_contra! h
  have hh:=Nat.pow_lt_pow_left h (by decide:2≠0)
  rw [show (E*C)^2=E^2*C^2 by ring,pow_two] at hh
  have hh':E^2*C^2≤B*B:=Nat.mul_le_mul he hc
  omega

#print axioms adapted_pool_budget
#print axioms dyadic_budget
end Erdos287.FreeLayerLift.AdaptedMenuFamily
