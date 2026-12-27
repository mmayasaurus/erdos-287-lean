import TargetFourierCount
import RobustReserveEffectiveLoss
open scoped BigOperators
namespace Erdos287
/-- Removing a bounded number of witness sites from each frequency
preserves a quantitative energy lower bound. The deletion budget is
frequency-specific, not the number of arbitrary forbidden sites. -/
theorem pruned_frequency_energy {ι:Type*} [DecidableEq ι]
    (J R W:Finset ι) (x:ι→ℝ) (c E:ℝ)
    (hW:W⊆J) (hWenergy:∀ j∈W,c≤(x j)^2)
    (hc:0≤c) (hbudget:E≤((W\R).card:ℝ)*c):
    E≤∑ j∈J\R,(x j)^2 := by
  have hsub:W\R⊆J\R:=fun j hj=>Finset.mem_sdiff.mpr ⟨hW (Finset.mem_sdiff.mp hj).1,(Finset.mem_sdiff.mp hj).2⟩
  calc
    _≤((W\R).card:ℝ)*c:=hbudget
    _=∑ _j∈W\R,c:=by simp
    _≤∑ j∈W\R,(x j)^2:=Finset.sum_le_sum (fun j hj=>hWenergy j (Finset.mem_sdiff.mp hj).1)
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _=>sq_nonneg _)
/-- Uniform energy survives pruning if each witness set is large
compared with its own effective blocked intersection. Then all
modular residues are attainable by the surviving reserve. -/
theorem pruned_frequency_target (p:ℕ) [NeZero p] (J R:Finset ℕ)
    (w:ℕ→ZMod p) (W:ZMod p→Finset ℕ) (c E:ℝ)
    (hW:∀ t≠0,W t⊆J)
    (hWenergy:∀ t≠0,∀ j∈W t,c≤(((t*w j).valMinAbs:ℝ)/p)^2)
    (hc:0≤c) (hbudget:∀ t≠0,E≤((W t\R).card:ℝ)*c)
    (hgap:(p-1:ℕ)*((2:ℝ)^(J\R).card*Real.exp (-2*E))<(2:ℝ)^(J\R).card):
    ∀ r:ZMod p,∃ S⊆J\R,∑ j∈S,w j=r := by
  intro r
  by_contra! hn
  obtain ⟨t,ht,hbad⟩:=missing_target_low_energy p (J\R) w r E hn hgap
  have hgood:=pruned_frequency_energy J R (W t) (fun j=>((t*w j).valMinAbs:ℝ)/p) c E
    (hW t ht) (hWenergy t ht) hc (hbudget t ht)
  exact (not_lt_of_ge hgood) hbad
#print axioms pruned_frequency_energy
#print axioms pruned_frequency_target
end Erdos287

