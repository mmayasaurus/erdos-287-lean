import RankBlockResidueFold
import Rank1262Menus
open scoped BigOperators
namespace Erdos287
open GreedyPrefixPack
set_option maxHeartbeats 0
set_option maxRecDepth 100000
/-- Reuse exact residue convolution instead of explicitly examining
tuples from the three-rank certificate. -/
def rank1262TripleWeights:List (Finset ℤ):=
  ([3,4,5]:List (Fin 15)).map (fun i=>(rank1262Menu15 i).toFinset.image rank1262Weight)
def rank1262TripleTarget:ℤ:=rank1262Target-
    ∑ j∈Finset.univ\({3,4,5}:Finset (Fin 15)),rank1262Weight (rank1262Ref15 j)
theorem rank1262_triple_residue_missing:
    rank1262TripleTarget%13450469579117∉rankResidueFold 13450469579117 rank1262TripleWeights:=by decide +kernel
theorem rank1262_triple_dp_exclude (x:Fin 15→ℕ) (hx:pack rank1262U 15 x)
    (hm:∑ j,rank1262Weight (x j)=rank1262Target):False:=by
  have hmenu:=rank1262_actual_menus15 x hx hm.ge
  let A:Finset (Fin 15):={3,4,5}
  have hg:∀ j:Fin 15,j∉A→∀ d∈rank1262Menu15 j,
    (13450469579117:ℤ)∣rank1262Weight d-rank1262Weight (rank1262Ref15 j):=by decide +kernel
  have hd:=complement_block_lattice A x rank1262Ref15 rank1262Weight 13450469579117 rank1262Target hm
    (fun j hj=>hg j hj (x j) (hmenu j))
  have he:(∑ j∈A,rank1262Weight (x j))=rank1262Weight (x 3)+rank1262Weight (x 4)+rank1262Weight (x 5):=by simp [A,Finset.sum_insert,add_assoc]
  rw [he] at hd
  have hD:(13450469579117:ℤ)∣rank1262TripleTarget-(rank1262Weight (x 3)+rank1262Weight (x 4)+rank1262Weight (x 5)):=by
    unfold rank1262TripleTarget
    change (13450469579117:ℤ)∣rank1262Target-(∑ j∈Finset.univ\A,rank1262Weight (rank1262Ref15 j))-
      (rank1262Weight (x 3)+rank1262Weight (x 4)+rank1262Weight (x 5))
    convert hd using 1 <;> ring
  let v:List ℤ:=[rank1262Weight (x 3),rank1262Weight (x 4),rank1262Weight (x 5)]
  have hv:rankWeightChoices rank1262TripleWeights v:=by
    simp only [rank1262TripleWeights,v,List.map_cons,List.map_nil,rankWeightChoices]
    exact ⟨Finset.mem_image.mpr ⟨x 3,List.mem_toFinset.mpr (hmenu 3),rfl⟩,
      Finset.mem_image.mpr ⟨x 4,List.mem_toFinset.mpr (hmenu 4),rfl⟩,
      Finset.mem_image.mpr ⟨x 5,List.mem_toFinset.mpr (hmenu 5),rfl⟩,trivial⟩
  have hh:=rank_residue_fold_complete 13450469579117 rank1262TripleWeights v hv
  have hmod:rank1262TripleTarget%(13450469579117:ℤ)=v.sum%13450469579117:=by
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    convert hD using 1
    simp [v]
    ring
  exact rank1262_triple_residue_missing (hmod.symm ▸ hh)
#print axioms rank1262_triple_residue_missing
#print axioms rank1262_triple_dp_exclude
end Erdos287

