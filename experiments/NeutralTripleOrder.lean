import MixedBlockArithmetic
import TriplePositiveObstruction
open scoped BigOperators
namespace Erdos287
/-- An exact triple exchange has its two larger sites on opposite
sides of twice the smallest site. -/
theorem exact_triple_twice (x y z:ℕ) (hx:0<x) (hxy:x<y) (hyz:y<z)
    (h:(1:ℚ)/x=1/y+1/z):y<2*x∧2*x<z:=by
  have hxq:(0:ℚ)<x:=by exact_mod_cast hx
  have hyq:(0:ℚ)<y:=by exact_mod_cast (hx.trans hxy)
  have hzq:(0:ℚ)<z:=by exact_mod_cast (hx.trans (hxy.trans hyz))
  have hlt:(1:ℚ)/z<1/y:=(div_lt_div_iff_of_pos_left (by norm_num) hzq hyq).mpr (by exact_mod_cast hyz)
  have h1:(1:ℚ)/x<2/y:=by rw [show (2:ℚ)/y=1/y+1/y by ring];linarith
  have h2:(2:ℚ)/z<1/x:=by rw [show (2:ℚ)/z=1/z+1/z by ring];linarith
  have h3:(y:ℚ)<2*x:=by
    simpa using (div_lt_div_iff₀ hxq hyq).mp h1
  have h4:2*(x:ℚ)<z:=by
    simpa using (div_lt_div_iff₀ hzq hxq).mp h2
  exact ⟨by exact_mod_cast h3,by exact_mod_cast h4⟩

/-- Every dependency between two uniformly oriented disjoint
neutral blocks decreases the smallest deleted site. -/
theorem oriented_singleton_edge_decreases {I:Type*} [DecidableEq I]
    (A B:Finset ℕ) (label:ℕ→I) (rank:I→ℕ)
    (hdel:∀ t∈A\B,t=rank (label t))
    (hadd:∀ r∈B\A,rank (label r)<r)
    (hinj:Function.Injective rank)
    (u v:I) (hne:u≠v) (he:blockEdge A B label u v):
    rank v<rank u:=by
  obtain ⟨t,ht,r,hr,had,htu,hrv⟩:=he
  have h1:=hdel t ht
  have h2:=hadd r hr
  rw [htu] at h1
  rw [hrv] at h2
  have h3:rank v≠rank u:=fun h=>hne (hinj h).symm
  unfold adjacentSites at had
  rcases had with h|h <;> omega

/-- Thresholds in increasing smallest-site order are implication
closed. Adding each threshold's block can preserve exact mass
and geometry rather than changing all neutral blocks at once. -/
theorem oriented_neutral_threshold {I:Type*} [DecidableEq I]
    (A B:Finset ℕ) (a M:ℕ) (label:ℕ→I) (rank:I→ℕ)
    (J:Finset I) (t:ℕ)
    (hA:gapSafe A a M) (hB:gapSafe B a M)
    (hAI:A⊆Finset.Icc a M) (hBI:B⊆Finset.Icc a M)
    (hdel:∀ n∈A\B,n=rank (label n))
    (hadd:∀ n∈B\A,rank (label n)<n)
    (hinj:Function.Injective rank)
    (hJ:∀ n∈((A\B)∪(B\A)),label n∈J)
    (hz:∀ i∈J,signedDelta A B (fun n=>(1:ℚ)/n) (mixedBlockSites A B label {i})=0):
    let C:=J.filter (fun i=>rank i≤t)
    gapSafe (mixedMask A B (mixedBlockSites A B label C)) a M∧
      gridMass (mixedMask A B (mixedBlockSites A B label C))=gridMass A:=by
  dsimp only
  let C:=J.filter (fun i=>rank i≤t)
  have hc:EdgeClosed (blockEdge A B label) C:=by
    intro u v hu he
    have hru:rank u≤t:=(Finset.mem_filter.mp hu).2
    by_cases h:u=v
    · rwa [←h]
    · have hrv:=oriented_singleton_edge_decreases A B label rank hdel hadd hinj u v h he
      obtain ⟨n,hn,r,hr,_,_,hrv'⟩:=he
      exact Finset.mem_filter.mpr ⟨hrv' ▸ hJ r (Finset.mem_union_right _ hr),hrv.le.trans hru⟩
  exact mixed_closed_blocks_pass A B a M label C (fun n=>(1:ℚ)/n) (gridMass A)
    hA hB hAI hBI rfl (fun i hi=>hz i (Finset.mem_filter.mp hi).1) hc

#print axioms exact_triple_twice
#print axioms oriented_singleton_edge_decreases
#print axioms oriented_neutral_threshold
end Erdos287
