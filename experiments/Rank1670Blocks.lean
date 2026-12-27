import Rank1670Menus
import RankBlockResidueFold
open scoped BigOperators
namespace Erdos287
open GreedyPrefixPack
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rank1670Menus9:List (List ℕ):=[[17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25, 26], [25, 26, 27, 28, 29], [27, 28, 29, 30, 31], [29, 30, 31, 32, 33, 34, 35], [31, 32, 33, 34, 35, 39, 45, 49, 50, 51], [33, 34, 35, 39, 45, 49, 50, 51, 55, 56, 57, 63, 64, 65, 69]]
theorem rank1670_bad9 :
    ∀ r:Fin 9,∀ d∈rank1670U,
      d∉rank1670Menus9[r.val]'(by simp [rank1670Menus9]) →
      (∑ j:Fin 9,rank1670Weight (rank1670Lo r.val d j.val))<rank1670Target ∨ d < rank1670Lo r.val d r.val ∨
      ∃ j:Fin 9,70<rank1670Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1670_actual_menus9 (x:Fin 9→ℕ) (hx:pack rank1670U 9 x)
    (hm:rank1670Target≤∑ j,rank1670Weight (x j)) :
    ∀ r:Fin 9,x r∈rank1670Menus9[r.val]'(by simp [rank1670Menus9]) := by
  intro r
  by_contra hn
  have hdom:=rank1670_lo_bound 9 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1670_bad9 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 9 x (fun j=>rank1670Lo r.val (x r) j.val)
      rank1670Weight rank1670Weight_antitone hdom rank1670Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1670U,d≤70:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
def rank1670Menu9 (j:Fin 9):List ℕ:=rank1670Menus9[j.val]'(by simp [rank1670Menus9])
def rank1670Ref9 (j:Fin 9):ℕ:=(rank1670Menu9 j).headD 1

theorem rank1670_exclude9 (x:Fin 9→ℕ) (hx:pack rank1670U 9 x)
    (hm:∑ j,rank1670Weight (x j)=rank1670Target):False:=by
  have hmenu:=rank1670_actual_menus9 x hx hm.ge
  have hg:∀ j:Fin 9,j≠8→∀ d∈rank1670Menu9 j,
      (78363605373986:ℤ)∣rank1670Weight d-rank1670Weight (rank1670Ref9 j):=by decide +kernel
  have hd:=complementary_rank_filter x rank1670Ref9 rank1670Weight 8 78363605373986 rank1670Target hm
    (fun j hj=>hg j hj (x j) (hmenu j))
  have hc:∀ d∈rank1670Menu9 8,(78363605373986:ℤ)∣rank1670Target-rank1670Weight d-
      ∑ j∈Finset.univ.erase (8:Fin 9),rank1670Weight (rank1670Ref9 j)→d=64:=by decide +kernel
  have h8:=hc (x 8) (hmenu 8) hd
  let ref:Fin 9→ℕ:=fun j=>if j=8 then 64 else rank1670Ref9 j
  have hg':∀ j:Fin 9,j≠1→∀ d∈rank1670Menu9 j,j=8→d=64→
      (1488908502105734:ℤ)∣rank1670Weight d-rank1670Weight (ref j):=by
    intro j hj d hd he hh
    subst j
    simp [ref,hh]
  have hg2:∀ j:Fin 9,j≠1→j≠8→∀ d∈rank1670Menu9 j,
      (1488908502105734:ℤ)∣rank1670Weight d-rank1670Weight (ref j):=by decide +kernel
  have hd2:=complementary_rank_filter x ref rank1670Weight 1 1488908502105734 rank1670Target hm
    (fun j hj=>by
      by_cases he:j=8
      · exact hg' j hj (x j) (hmenu j) he (by simpa [he] using h8)
      · exact hg2 j hj he (x j) (hmenu j))
  have hbad:∀ d∈rank1670Menu9 1,¬(1488908502105734:ℤ)∣rank1670Target-rank1670Weight d-
      ∑ j∈Finset.univ.erase (1:Fin 9),rank1670Weight (ref j):=by decide +kernel
  exact hbad (x 1) (hmenu 1) hd2
#print axioms rank1670_exclude9
def rank1670Menus10:List (List ℕ):=[[17, 18, 19, 20], [19, 20, 21, 22, 23], [21, 22, 23, 24, 25], [23, 24, 25, 26, 27, 28, 29], [25, 26, 27, 28, 29, 30, 31], [27, 28, 29, 30, 31, 32, 33, 34, 35], [29, 30, 31, 32, 33, 34, 35, 39, 45, 49], [31, 32, 33, 34, 35, 39, 45, 49, 50, 51, 55, 56, 57, 63], [33, 34, 35, 39, 45, 49, 50, 51, 55, 56, 57, 63, 64, 65], [35, 39, 45, 49, 50, 51, 55, 56, 57, 63, 64, 65, 69]]
theorem rank1670_bad10 :
    ∀ r:Fin 10,∀ d∈rank1670U,
      d∉rank1670Menus10[r.val]'(by simp [rank1670Menus10]) →
      (∑ j:Fin 10,rank1670Weight (rank1670Lo r.val d j.val))<rank1670Target ∨ d < rank1670Lo r.val d r.val ∨
      ∃ j:Fin 10,70<rank1670Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1670_actual_menus10 (x:Fin 10→ℕ) (hx:pack rank1670U 10 x)
    (hm:rank1670Target≤∑ j,rank1670Weight (x j)) :
    ∀ r:Fin 10,x r∈rank1670Menus10[r.val]'(by simp [rank1670Menus10]) := by
  intro r
  by_contra hn
  have hdom:=rank1670_lo_bound 10 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1670_bad10 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 10 x (fun j=>rank1670Lo r.val (x r) j.val)
      rank1670Weight rank1670Weight_antitone hdom rank1670Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1670U,d≤70:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
def rank1670Menu10 (j:Fin 10):List ℕ:=rank1670Menus10[j.val]'(by simp [rank1670Menus10])
def rank1670Ref10 (j:Fin 10):ℕ:=(rank1670Menu10 j).headD 1
def rank1670Block10:Finset (Fin 10):={1,2,3,9}
def rank1670Weights10:List (Finset ℤ):=
  ([1, 2, 3, 9]:List (Fin 10)).map (fun i=>(rank1670Menu10 i).toFinset.image rank1670Weight)
def rank1670Residual10:ℤ:=rank1670Target-∑ j∈Finset.univ\rank1670Block10,rank1670Weight (rank1670Ref10 j)
theorem rank1670_missing10:
    rank1670Residual10%901181461800839∉rankResidueFold 901181461800839 rank1670Weights10:=by decide +kernel
theorem rank1670_exclude10 (x:Fin 10→ℕ) (hx:pack rank1670U 10 x)
    (hm:∑ j,rank1670Weight (x j)=rank1670Target):False:=by
  have hmenu:=rank1670_actual_menus10 x hx hm.ge
  let A:=rank1670Block10
  have hg:∀ j:Fin 10,j∉A→∀ d∈rank1670Menu10 j,
    (901181461800839:ℤ)∣rank1670Weight d-rank1670Weight (rank1670Ref10 j):=by decide +kernel
  have hd:=complement_block_lattice A x rank1670Ref10 rank1670Weight 901181461800839 rank1670Target hm
    (fun j hj=>hg j hj (x j) (hmenu j))
  let v:List ℤ:=[rank1670Weight (x 1),rank1670Weight (x 2),rank1670Weight (x 3),rank1670Weight (x 9)]
  have he:(∑ j∈A,rank1670Weight (x j))=v.sum:=by simp [A,rank1670Block10,v,Finset.sum_insert,add_assoc]
  rw [he] at hd
  have hD:(901181461800839:ℤ)∣rank1670Residual10-v.sum:=by
    unfold rank1670Residual10
    change (901181461800839:ℤ)∣rank1670Target-(∑ j∈Finset.univ\A,rank1670Weight (rank1670Ref10 j))-v.sum
    convert hd using 1 <;> ring
  have hv:rankWeightChoices rank1670Weights10 v:=by
    simp only [rank1670Weights10,v,List.map_cons,List.map_nil,rankWeightChoices]
    exact ⟨Finset.mem_image.mpr ⟨x 1,List.mem_toFinset.mpr (hmenu 1),rfl⟩,Finset.mem_image.mpr ⟨x 2,List.mem_toFinset.mpr (hmenu 2),rfl⟩,Finset.mem_image.mpr ⟨x 3,List.mem_toFinset.mpr (hmenu 3),rfl⟩,Finset.mem_image.mpr ⟨x 9,List.mem_toFinset.mpr (hmenu 9),rfl⟩,trivial⟩
  have hh:=rank_residue_fold_complete 901181461800839 rank1670Weights10 v hv
  have hmod:rank1670Residual10%(901181461800839:ℤ)=v.sum%901181461800839:=by
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hD)
  exact rank1670_missing10 (hmod.symm ▸ hh)
#print axioms rank1670_actual_menus10
#print axioms rank1670_exclude10

def rank1670Menus11:List (List ℕ):=[[17, 18, 19, 20, 21], [19, 20, 21, 22, 23, 24], [21, 22, 23, 24, 25, 26, 27], [23, 24, 25, 26, 27, 28, 29, 30, 31], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [27, 28, 29, 30, 31, 32, 33, 34, 35, 39, 45], [29, 30, 31, 32, 33, 34, 35, 39, 45, 49, 50, 51, 55], [31, 32, 33, 34, 35, 39, 45, 49, 50, 51, 55, 56, 57], [33, 34, 35, 39, 45, 49, 50, 51, 55, 56, 57, 63], [35, 39, 45, 49, 50, 51, 55, 56, 57, 63, 64, 65], [39, 45, 49, 50, 51, 55, 56, 57, 63, 64, 65, 69]]
theorem rank1670_bad11 :
    ∀ r:Fin 11,∀ d∈rank1670U,
      d∉rank1670Menus11[r.val]'(by simp [rank1670Menus11]) →
      (∑ j:Fin 11,rank1670Weight (rank1670Lo r.val d j.val))<rank1670Target ∨ d < rank1670Lo r.val d r.val ∨
      ∃ j:Fin 11,70<rank1670Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1670_actual_menus11 (x:Fin 11→ℕ) (hx:pack rank1670U 11 x)
    (hm:rank1670Target≤∑ j,rank1670Weight (x j)) :
    ∀ r:Fin 11,x r∈rank1670Menus11[r.val]'(by simp [rank1670Menus11]) := by
  intro r
  by_contra hn
  have hdom:=rank1670_lo_bound 11 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1670_bad11 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 11 x (fun j=>rank1670Lo r.val (x r) j.val)
      rank1670Weight rank1670Weight_antitone hdom rank1670Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1670U,d≤70:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
def rank1670Menu11 (j:Fin 11):List ℕ:=rank1670Menus11[j.val]'(by simp [rank1670Menus11])
def rank1670Ref11 (j:Fin 11):ℕ:=(rank1670Menu11 j).headD 1
def rank1670Block11:Finset (Fin 11):={1,2,3,10}
def rank1670Weights11:List (Finset ℤ):=
  ([1, 2, 3, 10]:List (Fin 11)).map (fun i=>(rank1670Menu11 i).toFinset.image rank1670Weight)
def rank1670Residual11:ℤ:=rank1670Target-∑ j∈Finset.univ\rank1670Block11,rank1670Weight (rank1670Ref11 j)
theorem rank1670_missing11:
    rank1670Residual11%901181461800839∉rankResidueFold 901181461800839 rank1670Weights11:=by decide +kernel
theorem rank1670_exclude11 (x:Fin 11→ℕ) (hx:pack rank1670U 11 x)
    (hm:∑ j,rank1670Weight (x j)=rank1670Target):False:=by
  have hmenu:=rank1670_actual_menus11 x hx hm.ge
  let A:=rank1670Block11
  have hg:∀ j:Fin 11,j∉A→∀ d∈rank1670Menu11 j,
    (901181461800839:ℤ)∣rank1670Weight d-rank1670Weight (rank1670Ref11 j):=by decide +kernel
  have hd:=complement_block_lattice A x rank1670Ref11 rank1670Weight 901181461800839 rank1670Target hm
    (fun j hj=>hg j hj (x j) (hmenu j))
  let v:List ℤ:=[rank1670Weight (x 1),rank1670Weight (x 2),rank1670Weight (x 3),rank1670Weight (x 10)]
  have he:(∑ j∈A,rank1670Weight (x j))=v.sum:=by simp [A,rank1670Block11,v,Finset.sum_insert,add_assoc]
  rw [he] at hd
  have hD:(901181461800839:ℤ)∣rank1670Residual11-v.sum:=by
    unfold rank1670Residual11
    change (901181461800839:ℤ)∣rank1670Target-(∑ j∈Finset.univ\A,rank1670Weight (rank1670Ref11 j))-v.sum
    convert hd using 1 <;> ring
  have hv:rankWeightChoices rank1670Weights11 v:=by
    simp only [rank1670Weights11,v,List.map_cons,List.map_nil,rankWeightChoices]
    exact ⟨Finset.mem_image.mpr ⟨x 1,List.mem_toFinset.mpr (hmenu 1),rfl⟩,Finset.mem_image.mpr ⟨x 2,List.mem_toFinset.mpr (hmenu 2),rfl⟩,Finset.mem_image.mpr ⟨x 3,List.mem_toFinset.mpr (hmenu 3),rfl⟩,Finset.mem_image.mpr ⟨x 10,List.mem_toFinset.mpr (hmenu 10),rfl⟩,trivial⟩
  have hh:=rank_residue_fold_complete 901181461800839 rank1670Weights11 v hv
  have hmod:rank1670Residual11%(901181461800839:ℤ)=v.sum%901181461800839:=by
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hD)
  exact rank1670_missing11 (hmod.symm ▸ hh)
#print axioms rank1670_actual_menus11
#print axioms rank1670_exclude11

def rank1670Menus12:List (List ℕ):=[[17, 18, 19, 20, 21, 22, 23], [19, 20, 21, 22, 23, 24, 25], [21, 22, 23, 24, 25, 26, 27, 28, 29], [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 39], [27, 28, 29, 30, 31, 32, 33, 34, 35, 39, 45, 49], [29, 30, 31, 32, 33, 34, 35, 39, 45, 49, 50, 51], [31, 32, 33, 34, 35, 39, 45, 49, 50, 51, 55], [33, 34, 35, 39, 45, 49, 50, 51, 55, 56, 57], [35, 39, 45, 49, 50, 51, 55, 56, 57, 63], [39, 45, 49, 50, 51, 55, 56, 57, 63, 64, 65], [45, 49, 50, 51, 55, 56, 57, 63, 64, 65, 69]]
theorem rank1670_bad12 :
    ∀ r:Fin 12,∀ d∈rank1670U,
      d∉rank1670Menus12[r.val]'(by simp [rank1670Menus12]) →
      (∑ j:Fin 12,rank1670Weight (rank1670Lo r.val d j.val))<rank1670Target ∨ d < rank1670Lo r.val d r.val ∨
      ∃ j:Fin 12,70<rank1670Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1670_actual_menus12 (x:Fin 12→ℕ) (hx:pack rank1670U 12 x)
    (hm:rank1670Target≤∑ j,rank1670Weight (x j)) :
    ∀ r:Fin 12,x r∈rank1670Menus12[r.val]'(by simp [rank1670Menus12]) := by
  intro r
  by_contra hn
  have hdom:=rank1670_lo_bound 12 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1670_bad12 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 12 x (fun j=>rank1670Lo r.val (x r) j.val)
      rank1670Weight rank1670Weight_antitone hdom rank1670Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1670U,d≤70:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
def rank1670Menu12 (j:Fin 12):List ℕ:=rank1670Menus12[j.val]'(by simp [rank1670Menus12])
def rank1670Ref12 (j:Fin 12):ℕ:=(rank1670Menu12 j).headD 1
def rank1670Block12:Finset (Fin 12):={0,1,2,3,11}
def rank1670Weights12:List (Finset ℤ):=
  ([0, 1, 2, 3, 11]:List (Fin 12)).map (fun i=>(rank1670Menu12 i).toFinset.image rank1670Weight)
def rank1670Residual12:ℤ:=rank1670Target-∑ j∈Finset.univ\rank1670Block12,rank1670Weight (rank1670Ref12 j)
theorem rank1670_missing12:
    rank1670Residual12%901181461800839∉rankResidueFold 901181461800839 rank1670Weights12:=by decide +kernel
theorem rank1670_exclude12 (x:Fin 12→ℕ) (hx:pack rank1670U 12 x)
    (hm:∑ j,rank1670Weight (x j)=rank1670Target):False:=by
  have hmenu:=rank1670_actual_menus12 x hx hm.ge
  let A:=rank1670Block12
  have hg:∀ j:Fin 12,j∉A→∀ d∈rank1670Menu12 j,
    (901181461800839:ℤ)∣rank1670Weight d-rank1670Weight (rank1670Ref12 j):=by decide +kernel
  have hd:=complement_block_lattice A x rank1670Ref12 rank1670Weight 901181461800839 rank1670Target hm
    (fun j hj=>hg j hj (x j) (hmenu j))
  let v:List ℤ:=[rank1670Weight (x 0),rank1670Weight (x 1),rank1670Weight (x 2),rank1670Weight (x 3),rank1670Weight (x 11)]
  have he:(∑ j∈A,rank1670Weight (x j))=v.sum:=by simp [A,rank1670Block12,v,Finset.sum_insert,add_assoc]
  rw [he] at hd
  have hD:(901181461800839:ℤ)∣rank1670Residual12-v.sum:=by
    unfold rank1670Residual12
    change (901181461800839:ℤ)∣rank1670Target-(∑ j∈Finset.univ\A,rank1670Weight (rank1670Ref12 j))-v.sum
    convert hd using 1 <;> ring
  have hv:rankWeightChoices rank1670Weights12 v:=by
    simp only [rank1670Weights12,v,List.map_cons,List.map_nil,rankWeightChoices]
    exact ⟨Finset.mem_image.mpr ⟨x 0,List.mem_toFinset.mpr (hmenu 0),rfl⟩,Finset.mem_image.mpr ⟨x 1,List.mem_toFinset.mpr (hmenu 1),rfl⟩,Finset.mem_image.mpr ⟨x 2,List.mem_toFinset.mpr (hmenu 2),rfl⟩,Finset.mem_image.mpr ⟨x 3,List.mem_toFinset.mpr (hmenu 3),rfl⟩,Finset.mem_image.mpr ⟨x 11,List.mem_toFinset.mpr (hmenu 11),rfl⟩,trivial⟩
  have hh:=rank_residue_fold_complete 901181461800839 rank1670Weights12 v hv
  have hmod:rank1670Residual12%(901181461800839:ℤ)=v.sum%901181461800839:=by
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hD)
  exact rank1670_missing12 (hmod.symm ▸ hh)
#print axioms rank1670_actual_menus12
#print axioms rank1670_exclude12

def rank1670Menus13:List (List ℕ):=[[17, 18, 19, 20, 21, 22, 23], [19, 20, 21, 22, 23, 24, 25, 26, 27], [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 39], [27, 28, 29, 30, 31, 32, 33, 34, 35, 39, 45], [29, 30, 31, 32, 33, 34, 35, 39, 45, 49], [31, 32, 33, 34, 35, 39, 45, 49, 50, 51], [33, 34, 35, 39, 45, 49, 50, 51, 55], [35, 39, 45, 49, 50, 51, 55, 56, 57], [39, 45, 49, 50, 51, 55, 56, 57, 63], [45, 49, 50, 51, 55, 56, 57, 63, 64, 65], [49, 50, 51, 55, 56, 57, 63, 64, 65, 69]]
theorem rank1670_bad13 :
    ∀ r:Fin 13,∀ d∈rank1670U,
      d∉rank1670Menus13[r.val]'(by simp [rank1670Menus13]) →
      (∑ j:Fin 13,rank1670Weight (rank1670Lo r.val d j.val))<rank1670Target ∨ d < rank1670Lo r.val d r.val ∨
      ∃ j:Fin 13,70<rank1670Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1670_actual_menus13 (x:Fin 13→ℕ) (hx:pack rank1670U 13 x)
    (hm:rank1670Target≤∑ j,rank1670Weight (x j)) :
    ∀ r:Fin 13,x r∈rank1670Menus13[r.val]'(by simp [rank1670Menus13]) := by
  intro r
  by_contra hn
  have hdom:=rank1670_lo_bound 13 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1670_bad13 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 13 x (fun j=>rank1670Lo r.val (x r) j.val)
      rank1670Weight rank1670Weight_antitone hdom rank1670Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1670U,d≤70:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
def rank1670Menu13 (j:Fin 13):List ℕ:=rank1670Menus13[j.val]'(by simp [rank1670Menus13])
def rank1670Ref13 (j:Fin 13):ℕ:=(rank1670Menu13 j).headD 1
def rank1670Block13:Finset (Fin 13):={0,1,2,3,12}
def rank1670Weights13:List (Finset ℤ):=
  ([0, 1, 2, 3, 12]:List (Fin 13)).map (fun i=>(rank1670Menu13 i).toFinset.image rank1670Weight)
def rank1670Residual13:ℤ:=rank1670Target-∑ j∈Finset.univ\rank1670Block13,rank1670Weight (rank1670Ref13 j)
theorem rank1670_missing13:
    rank1670Residual13%901181461800839∉rankResidueFold 901181461800839 rank1670Weights13:=by decide +kernel
theorem rank1670_exclude13 (x:Fin 13→ℕ) (hx:pack rank1670U 13 x)
    (hm:∑ j,rank1670Weight (x j)=rank1670Target):False:=by
  have hmenu:=rank1670_actual_menus13 x hx hm.ge
  let A:=rank1670Block13
  have hg:∀ j:Fin 13,j∉A→∀ d∈rank1670Menu13 j,
    (901181461800839:ℤ)∣rank1670Weight d-rank1670Weight (rank1670Ref13 j):=by decide +kernel
  have hd:=complement_block_lattice A x rank1670Ref13 rank1670Weight 901181461800839 rank1670Target hm
    (fun j hj=>hg j hj (x j) (hmenu j))
  let v:List ℤ:=[rank1670Weight (x 0),rank1670Weight (x 1),rank1670Weight (x 2),rank1670Weight (x 3),rank1670Weight (x 12)]
  have he:(∑ j∈A,rank1670Weight (x j))=v.sum:=by simp [A,rank1670Block13,v,Finset.sum_insert,add_assoc]
  rw [he] at hd
  have hD:(901181461800839:ℤ)∣rank1670Residual13-v.sum:=by
    unfold rank1670Residual13
    change (901181461800839:ℤ)∣rank1670Target-(∑ j∈Finset.univ\A,rank1670Weight (rank1670Ref13 j))-v.sum
    convert hd using 1 <;> ring
  have hv:rankWeightChoices rank1670Weights13 v:=by
    simp only [rank1670Weights13,v,List.map_cons,List.map_nil,rankWeightChoices]
    exact ⟨Finset.mem_image.mpr ⟨x 0,List.mem_toFinset.mpr (hmenu 0),rfl⟩,Finset.mem_image.mpr ⟨x 1,List.mem_toFinset.mpr (hmenu 1),rfl⟩,Finset.mem_image.mpr ⟨x 2,List.mem_toFinset.mpr (hmenu 2),rfl⟩,Finset.mem_image.mpr ⟨x 3,List.mem_toFinset.mpr (hmenu 3),rfl⟩,Finset.mem_image.mpr ⟨x 12,List.mem_toFinset.mpr (hmenu 12),rfl⟩,trivial⟩
  have hh:=rank_residue_fold_complete 901181461800839 rank1670Weights13 v hv
  have hmod:rank1670Residual13%(901181461800839:ℤ)=v.sum%901181461800839:=by
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hD)
  exact rank1670_missing13 (hmod.symm ▸ hh)
#print axioms rank1670_actual_menus13
#print axioms rank1670_exclude13

def rank1670Menus14:List (List ℕ):=[[17, 18, 19, 20, 21, 22, 23, 24, 25], [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29], [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [27, 28, 29, 30, 31, 32, 33, 34, 35, 39], [29, 30, 31, 32, 33, 34, 35, 39, 45], [31, 32, 33, 34, 35, 39, 45, 49], [33, 34, 35, 39, 45, 49, 50, 51], [35, 39, 45, 49, 50, 51, 55], [39, 45, 49, 50, 51, 55, 56, 57], [45, 49, 50, 51, 55, 56, 57, 63], [49, 50, 51, 55, 56, 57, 63, 64, 65], [51, 55, 56, 57, 63, 64, 65, 69]]
theorem rank1670_bad14 :
    ∀ r:Fin 14,∀ d∈rank1670U,
      d∉rank1670Menus14[r.val]'(by simp [rank1670Menus14]) →
      (∑ j:Fin 14,rank1670Weight (rank1670Lo r.val d j.val))<rank1670Target ∨ d < rank1670Lo r.val d r.val ∨
      ∃ j:Fin 14,70<rank1670Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1670_actual_menus14 (x:Fin 14→ℕ) (hx:pack rank1670U 14 x)
    (hm:rank1670Target≤∑ j,rank1670Weight (x j)) :
    ∀ r:Fin 14,x r∈rank1670Menus14[r.val]'(by simp [rank1670Menus14]) := by
  intro r
  by_contra hn
  have hdom:=rank1670_lo_bound 14 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1670_bad14 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 14 x (fun j=>rank1670Lo r.val (x r) j.val)
      rank1670Weight rank1670Weight_antitone hdom rank1670Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1670U,d≤70:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
def rank1670Menu14 (j:Fin 14):List ℕ:=rank1670Menus14[j.val]'(by simp [rank1670Menus14])
def rank1670Ref14 (j:Fin 14):ℕ:=(rank1670Menu14 j).headD 1
def rank1670Block14:Finset (Fin 14):={0,1,2,3,13}
def rank1670Weights14:List (Finset ℤ):=
  ([0, 1, 2, 3, 13]:List (Fin 14)).map (fun i=>(rank1670Menu14 i).toFinset.image rank1670Weight)
def rank1670Residual14:ℤ:=rank1670Target-∑ j∈Finset.univ\rank1670Block14,rank1670Weight (rank1670Ref14 j)
theorem rank1670_missing14:
    rank1670Residual14%901181461800839∉rankResidueFold 901181461800839 rank1670Weights14:=by decide +kernel
theorem rank1670_exclude14 (x:Fin 14→ℕ) (hx:pack rank1670U 14 x)
    (hm:∑ j,rank1670Weight (x j)=rank1670Target):False:=by
  have hmenu:=rank1670_actual_menus14 x hx hm.ge
  let A:=rank1670Block14
  have hg:∀ j:Fin 14,j∉A→∀ d∈rank1670Menu14 j,
    (901181461800839:ℤ)∣rank1670Weight d-rank1670Weight (rank1670Ref14 j):=by decide +kernel
  have hd:=complement_block_lattice A x rank1670Ref14 rank1670Weight 901181461800839 rank1670Target hm
    (fun j hj=>hg j hj (x j) (hmenu j))
  let v:List ℤ:=[rank1670Weight (x 0),rank1670Weight (x 1),rank1670Weight (x 2),rank1670Weight (x 3),rank1670Weight (x 13)]
  have he:(∑ j∈A,rank1670Weight (x j))=v.sum:=by simp [A,rank1670Block14,v,Finset.sum_insert,add_assoc]
  rw [he] at hd
  have hD:(901181461800839:ℤ)∣rank1670Residual14-v.sum:=by
    unfold rank1670Residual14
    change (901181461800839:ℤ)∣rank1670Target-(∑ j∈Finset.univ\A,rank1670Weight (rank1670Ref14 j))-v.sum
    convert hd using 1 <;> ring
  have hv:rankWeightChoices rank1670Weights14 v:=by
    simp only [rank1670Weights14,v,List.map_cons,List.map_nil,rankWeightChoices]
    exact ⟨Finset.mem_image.mpr ⟨x 0,List.mem_toFinset.mpr (hmenu 0),rfl⟩,Finset.mem_image.mpr ⟨x 1,List.mem_toFinset.mpr (hmenu 1),rfl⟩,Finset.mem_image.mpr ⟨x 2,List.mem_toFinset.mpr (hmenu 2),rfl⟩,Finset.mem_image.mpr ⟨x 3,List.mem_toFinset.mpr (hmenu 3),rfl⟩,Finset.mem_image.mpr ⟨x 13,List.mem_toFinset.mpr (hmenu 13),rfl⟩,trivial⟩
  have hh:=rank_residue_fold_complete 901181461800839 rank1670Weights14 v hv
  have hmod:rank1670Residual14%(901181461800839:ℤ)=v.sum%901181461800839:=by
    exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hD)
  exact rank1670_missing14 (hmod.symm ▸ hh)
#print axioms rank1670_actual_menus14
#print axioms rank1670_exclude14

end Erdos287
