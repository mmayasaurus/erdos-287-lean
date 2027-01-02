import CompactPengZeroPairCount
namespace Erdos287.CompactPole
noncomputable section
open Finset
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p
def compactZeroCount {k:ℕ} (a:Fin k→ℕ) (W L R:ℕ) (lam:(Fin k→ℕ)→₀ℝ):ℝ:=
  ∑ r∈Ioc L R,if W∣r then compactSieveSquare a lam r else 0

theorem compact_zero_count_expansion {k:ℕ} (a:Fin k→ℕ) (W L R:ℕ) (lam:(Fin k→ℕ)→₀ℝ):
    compactZeroCount a W L R lam=
      ∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactZeroPairCount a W L R d f:=by
  classical
  unfold compactZeroCount compactSieveSquare compactZeroPairCount
  simp_rw [Finset.mul_sum,Finset.sum_comm (s:=lam.support) (t:=Finset.Ioc L R)]
  apply Finset.sum_congr rfl
  intro r hr
  rw [pow_two,Finset.sum_mul_sum]
  by_cases h:W∣r
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro f hf
    have hiff:(∀ j,Nat.lcm (d j) (f j)∣a j*r+1)↔(∀ j,d j∣a j*r+1)∧(∀ j,f j∣a j*r+1):=by
      constructor
      · intro h; exact ⟨fun j=>(Nat.dvd_lcm_left _ _).trans (h j),fun j=>(Nat.dvd_lcm_right _ _).trans (h j)⟩
      · intro h j;exact Nat.lcm_dvd (h.1 j) (h.2 j)
    simp only [h,true_and,hiff]
    by_cases hD:∀ j,d j∣a j*r+1 <;> by_cases hF:∀ j,f j∣a j*r+1 <;> simp [hD,hF]
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro d hd
    apply Finset.sum_eq_zero
    intro f hf
    simp [h]

theorem compact_zero_count_error {k:ℕ} (a:Fin k→ℕ) (W L R:ℕ) (lam:(Fin k→ℕ)→₀ℝ)
    (hW:0<W) (hA:compactSlopeConditions a W)
    (hSF:∀ d∈lam.support,∀ j,Squarefree (d j)) (hLR:L≤R):
    |compactZeroCount a W L R lam-((R:ℝ)-L)*(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactZeroDensity W d f)|≤
      (∑ d∈lam.support,|lam d|)^2:=by
  rw [compact_zero_count_expansion]
  have he:(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactZeroPairCount a W L R d f)-
    ((R:ℝ)-L)*(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactZeroDensity W d f)=
      ∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*(compactZeroPairCount a W L R d f-((R:ℝ)-L)*compactZeroDensity W d f):=by
    simp_rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro d hd
    apply Finset.sum_congr rfl
    intro f hf
    ring
  rw [he]
  simpa only [one_mul] using
    compact_weighted_double_error_le lam.support lam _ (fun d hd f hf=>compact_zero_pair_error a W L R d f hW hA (hSF d hd) (hSF f hf) hLR)
#print axioms compact_zero_count_expansion
#print axioms compact_zero_count_error
end
end Erdos287.CompactPole
