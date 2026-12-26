import GreedyResidueExpansion
import AnchoredSumset
open scoped BigOperators Pointwise
namespace Erdos287

/-- Two disjoint greedily expanded majority menus provide all residues
using at most 2k sites in total. Unlike a linear group cover, the
input pool need not have p−1 distinct residues. -/
theorem compact_residue_cover (p:ℕ) [NeZero p] (hp:p.Prime) (T:Finset (ZMod p))
    (hz:0∉T) (n k:ℕ) (hn:0<n)
    (hsize:2*k<T.card) (hcap:p≤1+n*(T.card-2*k))
    (hpow:p*(2*n)^k<2*(2*n+1)^k) :
    ∃ R⊆T,R.card≤2*k ∧ ∀ r:ZMod p,r∈subsetSums R := by
  have hcap1:p≤1+n*(T.card-k) := by
    have h := Nat.mul_le_mul_left n (show T.card-2*k≤T.card-k by omega)
    omega
  obtain ⟨A,hA,hac,ha⟩ := greedy_majority hp T hz n k hn (by omega) hcap1 hpow
  let U:=T\A
  have hU:U.card=T.card-A.card:=Finset.card_sdiff_of_subset hA
  have hcap2:p≤1+n*(U.card-k) := by
    have h := Nat.mul_le_mul_left n (show T.card-2*k≤U.card-k by omega)
    omega
  obtain ⟨B,hB,hbc,hb⟩ := greedy_majority hp U (fun h=>hz (Finset.mem_sdiff.mp h).1) n k hn (by omega) hcap2 hpow
  have hd:Disjoint A B:=Finset.disjoint_left.mpr (fun i hi hj=>(Finset.mem_sdiff.mp (hB hj)).2 hi)
  refine ⟨A∪B,Finset.union_subset hA (hB.trans Finset.sdiff_subset),?_,?_⟩
  · rw [Finset.card_union_of_disjoint hd]
    omega
  · intro r
    have hsz:Fintype.card (ZMod p)<(subsetSums A).card+(subsetSums B).card := by
      rw [ZMod.card]
      omega
    obtain ⟨x,hx,y,hy,he⟩:=anchored_sumset_witness (subsetSums A) (subsetSums B) r hsz
    obtain ⟨S,hs,hsum⟩:=Finset.mem_image.mp hx
    obtain ⟨V,hv,hvsum⟩:=Finset.mem_image.mp hy
    have hsA:=Finset.mem_powerset.mp hs
    have hvB:=Finset.mem_powerset.mp hv
    refine Finset.mem_image.mpr ⟨S∪V,Finset.mem_powerset.mpr (Finset.union_subset (hsA.trans Finset.subset_union_left) (hvB.trans Finset.subset_union_right)),?_⟩
    rwa [Finset.sum_union (hd.mono hsA hvB),hsum,hvsum]
#print axioms compact_residue_cover
end Erdos287
