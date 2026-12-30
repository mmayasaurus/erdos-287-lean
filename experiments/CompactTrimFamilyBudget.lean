import CompactTrimFamilyJoint
import CompactFinalTargetMargin
open scoped BigOperators
namespace Erdos287.FreeLayerLift.TrimFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {B:ℕ} {I:Finset ℕ} {R:ℕ→ℕ}

theorem pool_card (F:TrimFamily B I R) (hP:∀ p∈I,p.Prime):
    (I.biUnion F.row).card≤(∑ p∈I,max 1 (deepBase p).card)*Nat.log 2 B := by
  apply Finset.card_biUnion_le.trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p hp
  apply (F.row_card p hp).trans
  apply Nat.mul_le_mul_left
  have h:Nat.log p B≤Nat.log 2 B:=Nat.log_anti_left (by decide:1<2) (show 2≤p from (hP p hp).two_le)
  omega

theorem trim_union_card (A B:ℕ) (I:Finset ℕ) (R:ℕ→ℕ) (hA:0<A)
    (hP:∀ p∈I,p.Prime∧R p≤Nat.log p B):
    (I.biUnion (fun p=>multiTopTrim A B p (R p))).card≤∑ p∈I,p^R p := by
  apply Finset.card_biUnion_le.trans
  exact Finset.sum_le_sum (fun p hp=>(multi_top_trim_card A B p (R p) (hP p hp).1 hA (hP p hp).2).le)

theorem eventual_log_budget (C Q:ℕ):∃ Bmin:ℕ,∀ B≥Bmin,C*Nat.log 2 B*Q≤B := by
  let K:=C*Q
  refine ⟨2^(2*K+4),?_⟩
  intro B hB
  let e:=Nat.log 2 B
  have hE:2*K+4≤e:=Nat.le_log_of_pow_le (by decide:1<2) hB
  have hpow:2^e≤B:=Nat.pow_log_le_self _ (by have :=pow_pos (by decide:0<2) (2*K+4);omega)
  have hm:K*e≤2^e:=by
    have hs:∀ n:ℕ,4≤n→n*n≤2^n:=by
      intro n hn
      induction n with
      | zero=>omega
      | succ n ih=>
        by_cases h:4≤n
        · have hh:=ih h
          rw [pow_succ]
          nlinarith only [hh,show 4≤n from h,show 0≤(n-1)*(n-1) by omega]
        · have he:n=3:=by omega
          subst n
          decide
    have hke:K≤e:=by omega
    exact (Nat.mul_le_mul_right e hke).trans (hs e (by omega))
  dsimp [K] at hm
  calc
    C*Nat.log 2 B*Q=C*Q*e:=by dsimp [e];ring
    _≤2^e:=hm
    _≤B:=hpow

#print axioms pool_card
#print axioms trim_union_card
#print axioms eventual_log_budget
end Erdos287.FreeLayerLift.TrimFamily
