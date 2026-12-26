import DyadicRepairSelection
import TargetParityBackbone
open scoped BigOperators
namespace Erdos287

/-- Removing only interior even sites from a full interval, then
retaining their immediate odd neighbors, gives a gap-safe mask.
Here all other odd sites remain available for subsequent repairs. -/
def repairedParityMask (a M:ℕ) (O:Finset ℕ) : Finset ℕ :=
  (Finset.Icc a M).filter (fun n=>(n%2=0 ∧ n∉O) ∨ n=a ∨ n=M ∨
    (n%2=1 ∧ (n-1∈O ∨ n+1∈O)))

theorem repaired_parity_mask_gap (a M:ℕ) (O:Finset ℕ)
    (hab:a≤M) (hO:∀ n∈O,a<n ∧ n<M ∧ n%2=0) :
    gapSafe (repairedParityMask a M O) a M := by
  refine ⟨?_,?_,?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hab⟩,Or.inr (Or.inl rfl)⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hab,le_rfl⟩,Or.inr (Or.inr (Or.inl rfl))⟩
  · intro i hi him
    have hI:i∈Finset.Icc a M:=Finset.mem_Icc.mpr ⟨hi,him.le⟩
    have hI':i+1∈Finset.Icc a M:=Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    have hpar:i%2=0 ∨ (i+1)%2=0:=by omega
    rcases hpar with hp|hp
    · by_cases h:i∈O
      · right
        apply Finset.mem_filter.mpr
        refine ⟨hI',Or.inr (Or.inr (Or.inr ⟨by omega,Or.inl ?_⟩))⟩
        simpa using h
      · exact Or.inl (Finset.mem_filter.mpr ⟨hI,Or.inl ⟨hp,h⟩⟩)
    · by_cases h:i+1∈O
      · exact Or.inl (Finset.mem_filter.mpr ⟨hI,Or.inr (Or.inr (Or.inr ⟨by omega,Or.inr h⟩))⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hI',Or.inl ⟨hp,h⟩⟩)

/-- An odd reciprocal has a cleared weight divisible by the full
dyadic power; adding any odd correction preserves 2-integrality. -/
theorem odd_weight_full_dyadic (M n:ℕ) (hn:0<n ∧ n≤M) (hodd:n%2=1) :
    2^Nat.log 2 M∣Nat.lcmUpto M/n := by
  letI:Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
  have hcop:n.Coprime 2:=Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun h=>by have :=Nat.dvd_iff_mod_eq_zero.mp h;omega) |>.symm
  have hd:2^Nat.log 2 M∣Nat.lcmUpto M:=(power_layer_lcm_unit M 2).1
  have hnD:n∣Nat.lcmUpto M:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega,hn.2⟩)
  have hh:2^Nat.log 2 M∣(Nat.lcmUpto M/n)*n:=by rw [Nat.div_mul_cancel hnD]; exact hd
  exact (hcop.symm.pow_left _).dvd_of_dvd_mul_right hh

theorem odd_correction_preserves_dyadic (M:ℕ) (A R:Finset ℕ)
    (hA:2^Nat.log 2 M∣∑ n∈A,Nat.lcmUpto M/n)
    (hR:∀ n∈R,0<n ∧ n≤M ∧ n%2=1)
    (hd:Disjoint A R) : 2^Nat.log 2 M∣∑ n∈A∪R,Nat.lcmUpto M/n := by
  rw [Finset.sum_union hd]
  exact dvd_add hA (Finset.dvd_sum (fun n hn=>odd_weight_full_dyadic M n ⟨(hR n hn).1,(hR n hn).2.1⟩ (hR n hn).2.2))
#print axioms repaired_parity_mask_gap
#print axioms odd_weight_full_dyadic
#print axioms odd_correction_preserves_dyadic
end Erdos287
