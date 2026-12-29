import CompactExpandedBandRepair
open scoped BigOperators
namespace Erdos287.FreeLayerLift.Expanded
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def bandMass (S:Finset ℕ) : ℚ := ∑ d∈S, (1:ℚ)/d

theorem bandMass_nonneg (S:Finset ℕ):0≤bandMass S := by
  unfold bandMass
  exact Finset.sum_nonneg (fun d hd=>by positivity)

theorem bandMass_le_card (S:Finset ℕ) (A:ℕ) (hA:0<A) (hS:∀ d∈S,A≤d):
    bandMass S≤(S.card:ℚ)/A := by
  unfold bandMass
  calc
    (∑ d∈S,(1:ℚ)/d)≤∑ _d∈S,(1:ℚ)/A := by
      apply Finset.sum_le_sum
      intro d hd
      have ha:(0:ℚ)<A:=by exact_mod_cast hA
      have hb:(A:ℚ)≤d:=by exact_mod_cast hS d hd
      exact one_div_le_one_div_of_le ha hb
    _ = (S.card:ℚ)/A := by simp [div_eq_mul_inv]

theorem bandMass_mono {S T:Finset ℕ} (h:S⊆T):bandMass S≤bandMass T := by
  unfold bandMass
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun d hd hnd=>by positivity)

theorem bounded_repair_mass (B:ℕ) (e:ℕ→ℕ) (S T:Finset ℕ)
    (hT:T⊆boundedPool e) (hlo:∀ p∈evenBasePrimes,90*p^(e p+1)<100*B)
    (hhi:∀ p∈evenBasePrimes,B<p^(e p+1)) (hB:1000≤B):
    |bandMass ((S\boundedPool e)∪T)-bandMass S|≤
        ((∑ p∈evenBasePrimes,10*e p:ℕ):ℚ)/((B+4)/5:ℕ) := by
  let P:=boundedPool e
  let A:ℕ:=(B+4)/5
  have hA:0<A:=by dsimp [A];omega
  have hP:∀ d∈P,A≤d:=fun d hd=>(bounded_pool_geometry B e hlo hhi hB d hd).1.le
  have hc:=bounded_pool_card e
  have hbound:bandMass P≤((∑ p∈evenBasePrimes,10*e p:ℕ):ℚ)/A := by
    apply (bandMass_le_card P A hA hP).trans
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  have hdis:Disjoint (S\P) T:=Finset.disjoint_left.mpr (fun d hd ht=>(Finset.mem_sdiff.mp hd).2 (hT ht))
  have h1:bandMass ((S\P)∪T)=bandMass (S\P)+bandMass T := by unfold bandMass; rw [Finset.sum_union hdis]
  have h2:bandMass S=bandMass (S\P)+bandMass (S∩P) := by
    unfold bandMass
    have hh:=Finset.sum_sdiff (f:=fun d:ℕ=>(1:ℚ)/d) (Finset.inter_subset_left:S∩P⊆S)
    have he:S\(S∩P)=S\P:=by ext d;simp
    rw [he] at hh
    exact hh.symm
  have ht:=bandMass_mono hT
  have hs:=bandMass_mono (Finset.inter_subset_right:S∩P⊆P)
  have ht0:=bandMass_nonneg T
  have hs0:=bandMass_nonneg (S∩P)
  change |bandMass ((S\P)∪T)-bandMass S|≤_
  rw [h1,h2,abs_le]
  constructor <;> linarith

#print axioms bounded_repair_mass
end Erdos287.FreeLayerLift.Expanded
