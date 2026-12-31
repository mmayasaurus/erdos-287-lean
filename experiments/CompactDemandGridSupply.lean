import CompactDemandGridRank
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def gridNumerator (E:ℕ) (F:Finset ℕ):ℕ:=∑ x∈F,E/x

theorem grid_inverse_sum (p E:ℕ) [Fact p.Prime] (F:Finset ℕ) (w:ℕ→ℕ)
    (hE:0 < E) (hEp:E < p)
    (hF:∀ x∈F,0 < x ∧ x∣E ∧ (w x:ZMod p)=(x:ZMod p)⁻¹):
    ((∑ x∈F,w x:ℕ):ZMod p)=(gridNumerator E F:ZMod p)*(E:ZMod p)⁻¹ := by
  classical
  have nonzero (x:ℕ) (hx:0 < x) (hxp:x < p):(x:ZMod p)≠0:=by
    intro hh
    have :=Nat.le_of_dvd hx ((ZMod.natCast_eq_zero_iff x p).mp hh)
    omega
  unfold gridNumerator
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨hx0,hxd,hw⟩:=hF x hx
  have hxE:=Nat.le_of_dvd hE hxd
  have hh:((E/x:ℕ):ZMod p)*(x:ZMod p)=(E:ZMod p):=by
    rw [←Nat.cast_mul,Nat.div_mul_cancel hxd]
  rw [hw]
  field_simp [nonzero x hx0 (hxE.trans_lt hEp),nonzero E hE hEp]
  linear_combination -hh

theorem inverse_grid_supplied_anchor_rank (p K E:ℕ) [Fact p.Prime]
    (D F:Finset ℕ) (w:ℕ→ℕ) (T:ℕ→Finset ℕ)
    (hE:0 < E) (hD:∀ d∈D,E < d ∧ d≤K) (hp:3*E*K^2 < p)
    (hK:E≤K)
    (hF:∀ x∈F,0 < x ∧ x∣E ∧ (w x:ZMod p)=(x:ZMod p)⁻¹)
    (hMass:gridNumerator E F≤2*E)
    (hw:∀ d∈D,(w d:ZMod p)=(d:ZMod p)⁻¹)
    (hT:∀ d∈D,(((∑ x∈D,w x)+(∑ x∈T d,w x):ℕ):ZMod p)=(w d:ZMod p)):
    (witnessAnchors p D F w T).card=D.card := by
  classical
  have hEp:E < p:=by nlinarith [Nat.le_mul_self K, Nat.mul_le_mul_right (K^2) (show 1≤3*E by omega)]
  apply inverse_grid_toggle_anchor_rank p K E D F w T (fun d=>gridNumerator E (T d∩F))
    hE hD _ hp hw hT
  · intro d hd
    apply grid_inverse_sum p E (T d∩F) w hE hEp
    intro x hx
    exact hF x (Finset.mem_inter.mp hx).2
  · intro d hd
    exact (Finset.sum_le_sum_of_subset (Finset.inter_subset_right (s₁:=T d) (s₂:=F))).trans hMass

#print axioms grid_inverse_sum
#print axioms inverse_grid_supplied_anchor_rank
end Erdos287
