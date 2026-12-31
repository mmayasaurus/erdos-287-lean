import XingCarrierPhase
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 1000000

/-- A shared deletion budget can be paid once per deleted carrier.
The weights can be optimized subject to the prefix inequalities. -/
theorem carrier_deletion_budget
    (A S D:Finset ℕ) (C:ℕ→ℕ→Finset ℕ) (chosen B err:ℕ→ℕ)
    (eligible:ℕ→Finset ℕ) (w:ℕ→ℕ→ℕ) (Q T k:ℕ)
    (hC:∀ a∈A,C a (chosen a)⊆S)
    (hB:∀ a∈A,B a≤∑ n∈C a (chosen a),w a n)
    (hel:∀ a∈A,∀ n∈C a (chosen a),a∈eligible n)
    (hp:∀ n∈S,∀ a∈eligible n,
      (∑ b∈(eligible n).filter (fun b=>b≤a),w b n)≤min T (a^2*(Q/n)^2))
    (he:∀ a∈A,∀ n∈C a (chosen a),n∉D→a≤err n)
    (hk:D.card≤k):
    (∑ a∈A,B a)≤(∑ n∈S\D, (err n)^2*(Q/n)^2)+k*T := by
  classical
  have hb:=carrier_global_budget A S C w chosen B
    (fun n=>if n∈D then T else (err n)^2*(Q/n)^2) hC hB (by
    intro n hn
    rw [←Finset.sum_filter]
    let U:=A.filter fun a=>n∈C a (chosen a)
    have hU:U⊆eligible n:=by
      intro a ha
      exact hel a (Finset.mem_filter.mp ha).1 n (Finset.mem_filter.mp ha).2
    change (∑ a∈U,w a n)≤_
    split_ifs with hd
    · have H:=carrier_prefix_budget (eligible n) (fun a=>w a n)
        (U.sup id) T ((Q/n)^2) U hU (hp n hn) (by
        intro a ha
        exact Finset.le_sup (f:=id) ha)
      exact H.trans (min_le_left _ _)
    · have H:=carrier_prefix_budget (eligible n) (fun a=>w a n)
        (err n) T ((Q/n)^2) U hU (hp n hn) (by
        intro a ha
        exact he a (Finset.mem_filter.mp ha).1 n (Finset.mem_filter.mp ha).2 hd)
      exact H.trans (min_le_right _ _))
  have hsplit:(∑ n∈S,if n∈D then T else (err n)^2*(Q/n)^2) =
      (∑ n∈S∩D,T)+(∑ n∈S\D,(err n)^2*(Q/n)^2):=by
    rw [←Finset.sum_filter_add_sum_filter_not S (fun n=>n∈D)
      (fun n=>if n∈D then T else (err n)^2*(Q/n)^2)]
    congr 1
    · apply Finset.sum_congr
      · ext n; simp [and_comm]
      · intro n hn; simp [(Finset.mem_inter.mp hn).2]
    · apply Finset.sum_congr
      · ext n; simp
      · intro n hn; simp [(Finset.mem_sdiff.mp hn).2]
  rw [hsplit] at hb
  have hc:(S∩D).card≤k:=(Finset.card_le_card Finset.inter_subset_right).trans hk
  simp only [Finset.sum_const,nsmul_eq_mul] at hb
  calc
    _ ≤ (S∩D).card*T + ∑ n∈S\D,(err n)^2*(Q/n)^2 := hb
    _ ≤ k*T + ∑ n∈S\D,(err n)^2*(Q/n)^2 := Nat.add_le_add_right (Nat.mul_le_mul_right T hc) _
    _ = _ := Nat.add_comm _ _

#print axioms carrier_deletion_budget
end Erdos287
