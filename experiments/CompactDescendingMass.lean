import CompactDescendingRepair
import CompactBoundedMass
open scoped BigOperators
namespace Erdos287.FreeLayerLift.DescendingTopFamily
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem bounded_repair_mass (F:DescendingTopFamily) (B:ℕ) (e:ℕ→ℕ) (S T:Finset ℕ)
    (hT:T⊆F.boundedPool e) (hlo:∀ p∈F.primes,90*p^(e p+1)<100*B)
    (hhi:∀ p∈F.primes,B<p^(e p+1)) (hB:1000≤B):
    |bandMass ((S\F.boundedPool e)∪T)-bandMass S|≤
        ((∑ p∈F.primes,F.cap*e p:ℕ):ℚ)/((B+4)/5:ℕ) := by
  let P:=F.boundedPool e
  let A:ℕ:=(B+4)/5
  have hA:0<A:=by dsimp [A];omega
  have hP:∀ d∈P,A≤d:=fun d hd=>(F.bounded_pool_geometry B e hlo hhi hB d hd).1.le
  have hc:=F.bounded_pool_card e
  have hbound:bandMass P≤((∑ p∈F.primes,F.cap*e p:ℕ):ℚ)/A := by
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
end Erdos287.FreeLayerLift.DescendingTopFamily
