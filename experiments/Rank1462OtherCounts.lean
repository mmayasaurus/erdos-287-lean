import Rank1462Quartet
import RankBlockResidueFold
open scoped BigOperators
namespace Erdos287
open GreedyPrefixPack
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rank1462Menus9:List (List ℕ):=[[15, 16], [17, 18, 19], [19, 20, 21], [21, 22, 23, 24], [23, 24, 25, 26, 27], [25, 26, 27, 28, 29, 30, 31], [27, 28, 29, 30, 31, 32, 33, 34, 35], [29, 30, 31, 32, 33, 34, 35, 39, 45, 49, 50], [31, 32, 33, 34, 35, 39, 45, 49, 50, 51, 55, 56, 57]]
theorem rank1462_bad9 :
    ∀ r:Fin 9,∀ d∈rank1462U,
      d∉rank1462Menus9[r.val]'(by simp [rank1462Menus9]) →
      (∑ j:Fin 9,rank1462Weight (rank1462Lo r.val d j.val))<rank1462Target ∨ d < rank1462Lo r.val d r.val ∨
      ∃ j:Fin 9,62<rank1462Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1462_actual_menus9 (x:Fin 9→ℕ) (hx:pack rank1462U 9 x)
    (hm:rank1462Target≤∑ j,rank1462Weight (x j)) :
    ∀ r:Fin 9,x r∈rank1462Menus9[r.val]'(by simp [rank1462Menus9]) := by
  intro r
  by_contra hn
  have hdom:=rank1462_lo_bound 9 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1462_bad9 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 9 x (fun j=>rank1462Lo r.val (x r) j.val)
      rank1462Weight rank1462Weight_antitone hdom rank1462Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1462U,d≤62:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
def rank1462Menu9 (j:Fin 9):List ℕ:=rank1462Menus9[j.val]'(by simp [rank1462Menus9])
def rank1462Ref9 (j:Fin 9):ℕ:=(rank1462Menu9 j).headD 1
def rank1462Block9:Finset (Fin 9):={3,4}
def rank1462Weights9:List (Finset ℤ):=
  ([3, 4]:List (Fin 9)).map (fun i=>(rank1462Menu9 i).toFinset.image rank1462Weight)
def rank1462Residual9:ℤ:=rank1462Target-∑ j∈Finset.univ\rank1462Block9,rank1462Weight (rank1462Ref9 j)
theorem rank1462_missing9:
    rank1462Residual9%13450469579117∉rankResidueFold 13450469579117 rank1462Weights9:=by decide +kernel
theorem rank1462_exclude9 (x:Fin 9→ℕ) (hx:pack rank1462U 9 x)
    (hm:∑ j,rank1462Weight (x j)=rank1462Target):False:=by
  have hmenu:=rank1462_actual_menus9 x hx hm.ge
  let A:=rank1462Block9
  have hg:∀ j:Fin 9,j∉A→∀ d∈rank1462Menu9 j,
    (13450469579117:ℤ)∣rank1462Weight d-rank1462Weight (rank1462Ref9 j):=by decide +kernel
  have hd:=complement_block_lattice A x rank1462Ref9 rank1462Weight 13450469579117 rank1462Target hm
    (fun j hj=>hg j hj (x j) (hmenu j))
  let v:List ℤ:=[rank1462Weight (x 3),rank1462Weight (x 4)]
  have he:(∑ j∈A,rank1462Weight (x j))=v.sum:=by simp [A,rank1462Block9,v,Finset.sum_insert,add_assoc]
  rw [he] at hd
  have hD:(13450469579117:ℤ)∣rank1462Residual9-v.sum:=by
    unfold rank1462Residual9
    change (13450469579117:ℤ)∣rank1462Target-(∑ j∈Finset.univ\A,rank1462Weight (rank1462Ref9 j))-v.sum
    convert hd using 1 <;> ring
  have hv:rankWeightChoices rank1462Weights9 v:=by
    simp only [rank1462Weights9,v,List.map_cons,List.map_nil,rankWeightChoices]
    exact ⟨Finset.mem_image.mpr ⟨x 3,List.mem_toFinset.mpr (hmenu 3),rfl⟩,Finset.mem_image.mpr ⟨x 4,List.mem_toFinset.mpr (hmenu 4),rfl⟩,trivial⟩
  have hh:=rank_residue_fold_complete 13450469579117 rank1462Weights9 v hv
  have hmod:rank1462Residual9%(13450469579117:ℤ)=v.sum%13450469579117:=by
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hD)
  exact rank1462_missing9 (hmod.symm ▸ hh)
#print axioms rank1462_actual_menus9
#print axioms rank1462_exclude9

def rank1462Menus10:List (List ℕ):=[[15, 16, 17, 18], [17, 18, 19, 20, 21], [19, 20, 21, 22, 23], [21, 22, 23, 24, 25, 26, 27], [23, 24, 25, 26, 27, 28, 29, 30, 31], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [27, 28, 29, 30, 31, 32, 33, 34, 35, 39, 45, 49], [29, 30, 31, 32, 33, 34, 35, 39, 45, 49, 50, 51], [31, 32, 33, 34, 35, 39, 45, 49, 50, 51, 55], [33, 34, 35, 39, 45, 49, 50, 51, 55, 56, 57]]
theorem rank1462_bad10 :
    ∀ r:Fin 10,∀ d∈rank1462U,
      d∉rank1462Menus10[r.val]'(by simp [rank1462Menus10]) →
      (∑ j:Fin 10,rank1462Weight (rank1462Lo r.val d j.val))<rank1462Target ∨ d < rank1462Lo r.val d r.val ∨
      ∃ j:Fin 10,62<rank1462Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1462_actual_menus10 (x:Fin 10→ℕ) (hx:pack rank1462U 10 x)
    (hm:rank1462Target≤∑ j,rank1462Weight (x j)) :
    ∀ r:Fin 10,x r∈rank1462Menus10[r.val]'(by simp [rank1462Menus10]) := by
  intro r
  by_contra hn
  have hdom:=rank1462_lo_bound 10 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1462_bad10 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 10 x (fun j=>rank1462Lo r.val (x r) j.val)
      rank1462Weight rank1462Weight_antitone hdom rank1462Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1462U,d≤62:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
def rank1462Menu10 (j:Fin 10):List ℕ:=rank1462Menus10[j.val]'(by simp [rank1462Menus10])
def rank1462Ref10 (j:Fin 10):ℕ:=(rank1462Menu10 j).headD 1
def rank1462Block10:Finset (Fin 10):={1,2,9}
def rank1462Weights10:List (Finset ℤ):=
  ([1, 2, 9]:List (Fin 10)).map (fun i=>(rank1462Menu10 i).toFinset.image rank1462Weight)
def rank1462Residual10:ℤ:=rank1462Target-∑ j∈Finset.univ\rank1462Block10,rank1462Weight (rank1462Ref10 j)
theorem rank1462_missing10:
    rank1462Residual10%11111257478401∉rankResidueFold 11111257478401 rank1462Weights10:=by decide +kernel
theorem rank1462_exclude10 (x:Fin 10→ℕ) (hx:pack rank1462U 10 x)
    (hm:∑ j,rank1462Weight (x j)=rank1462Target):False:=by
  have hmenu:=rank1462_actual_menus10 x hx hm.ge
  let A:=rank1462Block10
  have hg:∀ j:Fin 10,j∉A→∀ d∈rank1462Menu10 j,
    (11111257478401:ℤ)∣rank1462Weight d-rank1462Weight (rank1462Ref10 j):=by decide +kernel
  have hd:=complement_block_lattice A x rank1462Ref10 rank1462Weight 11111257478401 rank1462Target hm
    (fun j hj=>hg j hj (x j) (hmenu j))
  let v:List ℤ:=[rank1462Weight (x 1),rank1462Weight (x 2),rank1462Weight (x 9)]
  have he:(∑ j∈A,rank1462Weight (x j))=v.sum:=by simp [A,rank1462Block10,v,Finset.sum_insert,add_assoc]
  rw [he] at hd
  have hD:(11111257478401:ℤ)∣rank1462Residual10-v.sum:=by
    unfold rank1462Residual10
    change (11111257478401:ℤ)∣rank1462Target-(∑ j∈Finset.univ\A,rank1462Weight (rank1462Ref10 j))-v.sum
    convert hd using 1 <;> ring
  have hv:rankWeightChoices rank1462Weights10 v:=by
    simp only [rank1462Weights10,v,List.map_cons,List.map_nil,rankWeightChoices]
    exact ⟨Finset.mem_image.mpr ⟨x 1,List.mem_toFinset.mpr (hmenu 1),rfl⟩,Finset.mem_image.mpr ⟨x 2,List.mem_toFinset.mpr (hmenu 2),rfl⟩,Finset.mem_image.mpr ⟨x 9,List.mem_toFinset.mpr (hmenu 9),rfl⟩,trivial⟩
  have hh:=rank_residue_fold_complete 11111257478401 rank1462Weights10 v hv
  have hmod:rank1462Residual10%(11111257478401:ℤ)=v.sum%11111257478401:=by
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hD)
  exact rank1462_missing10 (hmod.symm ▸ hh)
#print axioms rank1462_actual_menus10
#print axioms rank1462_exclude10

def rank1462Menus11:List (List ℕ):=[[15, 16, 17, 18, 19], [17, 18, 19, 20, 21, 22], [19, 20, 21, 22, 23, 24, 25], [21, 22, 23, 24, 25, 26, 27, 28, 29], [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 39], [27, 28, 29, 30, 31, 32, 33, 34, 35, 39, 45], [29, 30, 31, 32, 33, 34, 35, 39, 45, 49], [31, 32, 33, 34, 35, 39, 45, 49, 50, 51], [33, 34, 35, 39, 45, 49, 50, 51, 55], [35, 39, 45, 49, 50, 51, 55, 56, 57]]
theorem rank1462_bad11 :
    ∀ r:Fin 11,∀ d∈rank1462U,
      d∉rank1462Menus11[r.val]'(by simp [rank1462Menus11]) →
      (∑ j:Fin 11,rank1462Weight (rank1462Lo r.val d j.val))<rank1462Target ∨ d < rank1462Lo r.val d r.val ∨
      ∃ j:Fin 11,62<rank1462Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1462_actual_menus11 (x:Fin 11→ℕ) (hx:pack rank1462U 11 x)
    (hm:rank1462Target≤∑ j,rank1462Weight (x j)) :
    ∀ r:Fin 11,x r∈rank1462Menus11[r.val]'(by simp [rank1462Menus11]) := by
  intro r
  by_contra hn
  have hdom:=rank1462_lo_bound 11 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1462_bad11 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 11 x (fun j=>rank1462Lo r.val (x r) j.val)
      rank1462Weight rank1462Weight_antitone hdom rank1462Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1462U,d≤62:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
def rank1462Menu11 (j:Fin 11):List ℕ:=rank1462Menus11[j.val]'(by simp [rank1462Menus11])
def rank1462Ref11 (j:Fin 11):ℕ:=(rank1462Menu11 j).headD 1
def rank1462Block11:Finset (Fin 11):={2,3,4}
def rank1462Weights11:List (Finset ℤ):=
  ([2, 3, 4]:List (Fin 11)).map (fun i=>(rank1462Menu11 i).toFinset.image rank1462Weight)
def rank1462Residual11:ℤ:=rank1462Target-∑ j∈Finset.univ\rank1462Block11,rank1462Weight (rank1462Ref11 j)
theorem rank1462_missing11:
    rank1462Residual11%13450469579117∉rankResidueFold 13450469579117 rank1462Weights11:=by decide +kernel
theorem rank1462_exclude11 (x:Fin 11→ℕ) (hx:pack rank1462U 11 x)
    (hm:∑ j,rank1462Weight (x j)=rank1462Target):False:=by
  have hmenu:=rank1462_actual_menus11 x hx hm.ge
  let A:=rank1462Block11
  have hg:∀ j:Fin 11,j∉A→∀ d∈rank1462Menu11 j,
    (13450469579117:ℤ)∣rank1462Weight d-rank1462Weight (rank1462Ref11 j):=by decide +kernel
  have hd:=complement_block_lattice A x rank1462Ref11 rank1462Weight 13450469579117 rank1462Target hm
    (fun j hj=>hg j hj (x j) (hmenu j))
  let v:List ℤ:=[rank1462Weight (x 2),rank1462Weight (x 3),rank1462Weight (x 4)]
  have he:(∑ j∈A,rank1462Weight (x j))=v.sum:=by simp [A,rank1462Block11,v,Finset.sum_insert,add_assoc]
  rw [he] at hd
  have hD:(13450469579117:ℤ)∣rank1462Residual11-v.sum:=by
    unfold rank1462Residual11
    change (13450469579117:ℤ)∣rank1462Target-(∑ j∈Finset.univ\A,rank1462Weight (rank1462Ref11 j))-v.sum
    convert hd using 1 <;> ring
  have hv:rankWeightChoices rank1462Weights11 v:=by
    simp only [rank1462Weights11,v,List.map_cons,List.map_nil,rankWeightChoices]
    exact ⟨Finset.mem_image.mpr ⟨x 2,List.mem_toFinset.mpr (hmenu 2),rfl⟩,Finset.mem_image.mpr ⟨x 3,List.mem_toFinset.mpr (hmenu 3),rfl⟩,Finset.mem_image.mpr ⟨x 4,List.mem_toFinset.mpr (hmenu 4),rfl⟩,trivial⟩
  have hh:=rank_residue_fold_complete 13450469579117 rank1462Weights11 v hv
  have hmod:rank1462Residual11%(13450469579117:ℤ)=v.sum%13450469579117:=by
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hD)
  exact rank1462_missing11 (hmod.symm ▸ hh)
#print axioms rank1462_actual_menus11
#print axioms rank1462_exclude11

def rank1462Menus13:List (List ℕ):=[[15, 16, 17, 18, 19, 20, 21], [17, 18, 19, 20, 21, 22, 23, 24, 25], [19, 20, 21, 22, 23, 24, 25, 26, 27], [21, 22, 23, 24, 25, 26, 27, 28, 29], [23, 24, 25, 26, 27, 28, 29, 30, 31], [25, 26, 27, 28, 29, 30, 31, 32, 33], [27, 28, 29, 30, 31, 32, 33, 34, 35], [29, 30, 31, 32, 33, 34, 35, 39], [31, 32, 33, 34, 35, 39, 45], [33, 34, 35, 39, 45, 49], [35, 39, 45, 49, 50, 51], [39, 45, 49, 50, 51, 55], [45, 49, 50, 51, 55, 56, 57]]
theorem rank1462_bad13 :
    ∀ r:Fin 13,∀ d∈rank1462U,
      d∉rank1462Menus13[r.val]'(by simp [rank1462Menus13]) →
      (∑ j:Fin 13,rank1462Weight (rank1462Lo r.val d j.val))<rank1462Target ∨ d < rank1462Lo r.val d r.val ∨
      ∃ j:Fin 13,62<rank1462Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1462_actual_menus13 (x:Fin 13→ℕ) (hx:pack rank1462U 13 x)
    (hm:rank1462Target≤∑ j,rank1462Weight (x j)) :
    ∀ r:Fin 13,x r∈rank1462Menus13[r.val]'(by simp [rank1462Menus13]) := by
  intro r
  by_contra hn
  have hdom:=rank1462_lo_bound 13 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1462_bad13 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 13 x (fun j=>rank1462Lo r.val (x r) j.val)
      rank1462Weight rank1462Weight_antitone hdom rank1462Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1462U,d≤62:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
def rank1462Menu13 (j:Fin 13):List ℕ:=rank1462Menus13[j.val]'(by simp [rank1462Menus13])
def rank1462Ref13 (j:Fin 13):ℕ:=(rank1462Menu13 j).headD 1
def rank1462Block13:Finset (Fin 13):={0,1,2,12}
def rank1462Weights13:List (Finset ℤ):=
  ([0, 1, 2, 12]:List (Fin 13)).map (fun i=>(rank1462Menu13 i).toFinset.image rank1462Weight)
def rank1462Residual13:ℤ:=rank1462Target-∑ j∈Finset.univ\rank1462Block13,rank1462Weight (rank1462Ref13 j)
theorem rank1462_missing13:
    rank1462Residual13%11111257478401∉rankResidueFold 11111257478401 rank1462Weights13:=by decide +kernel
theorem rank1462_exclude13 (x:Fin 13→ℕ) (hx:pack rank1462U 13 x)
    (hm:∑ j,rank1462Weight (x j)=rank1462Target):False:=by
  have hmenu:=rank1462_actual_menus13 x hx hm.ge
  let A:=rank1462Block13
  have hg:∀ j:Fin 13,j∉A→∀ d∈rank1462Menu13 j,
    (11111257478401:ℤ)∣rank1462Weight d-rank1462Weight (rank1462Ref13 j):=by decide +kernel
  have hd:=complement_block_lattice A x rank1462Ref13 rank1462Weight 11111257478401 rank1462Target hm
    (fun j hj=>hg j hj (x j) (hmenu j))
  let v:List ℤ:=[rank1462Weight (x 0),rank1462Weight (x 1),rank1462Weight (x 2),rank1462Weight (x 12)]
  have he:(∑ j∈A,rank1462Weight (x j))=v.sum:=by simp [A,rank1462Block13,v,Finset.sum_insert,add_assoc]
  rw [he] at hd
  have hD:(11111257478401:ℤ)∣rank1462Residual13-v.sum:=by
    unfold rank1462Residual13
    change (11111257478401:ℤ)∣rank1462Target-(∑ j∈Finset.univ\A,rank1462Weight (rank1462Ref13 j))-v.sum
    convert hd using 1 <;> ring
  have hv:rankWeightChoices rank1462Weights13 v:=by
    simp only [rank1462Weights13,v,List.map_cons,List.map_nil,rankWeightChoices]
    exact ⟨Finset.mem_image.mpr ⟨x 0,List.mem_toFinset.mpr (hmenu 0),rfl⟩,Finset.mem_image.mpr ⟨x 1,List.mem_toFinset.mpr (hmenu 1),rfl⟩,Finset.mem_image.mpr ⟨x 2,List.mem_toFinset.mpr (hmenu 2),rfl⟩,Finset.mem_image.mpr ⟨x 12,List.mem_toFinset.mpr (hmenu 12),rfl⟩,trivial⟩
  have hh:=rank_residue_fold_complete 11111257478401 rank1462Weights13 v hv
  have hmod:rank1462Residual13%(11111257478401:ℤ)=v.sum%11111257478401:=by
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hD)
  exact rank1462_missing13 (hmod.symm ▸ hh)
#print axioms rank1462_actual_menus13
#print axioms rank1462_exclude13
end Erdos287
