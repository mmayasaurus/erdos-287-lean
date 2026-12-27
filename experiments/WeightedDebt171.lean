import WeightedContactDual
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

def weightedDebt171Edges : Finset ℕ := Finset.Ico 26 171
def weightedDebt171Weight (n:ℕ):ℚ := match n with
  | 27 => 28358
  | 28 => 7356
  | 30 => 33333
  | 33 => 25685
  | 35 => 27778
  | 38 => 12453
  | 39 => 1669
  | 40 => 23331
  | 41 => 1059
  | 42 => 22751
  | 43 => 505
  | 44 => 22222
  | 47 => 20833
  | 49 => 20000
  | 51 => 940
  | 52 => 18290
  | 53 => 578
  | 54 => 17941
  | 55 => 241
  | 56 => 17616
  | 57 => 20447
  | 58 => 16949
  | 62 => 15873
  | 64 => 15385
  | 66 => 14925
  | 68 => 26837
  | 69 => 14286
  | 71 => 13704
  | 72 => 185
  | 73 => 13514
  | 75 => 13333
  | 76 => 12825
  | 77 => 162
  | 78 => 12658
  | 81 => 12195
  | 83 => 11905
  | 86 => 11628
  | 87 => 11364
  | 89 => 11111
  | 91 => 10989
  | 93 => 10638
  | 95 => 10210
  | 96 => 206
  | 97 => 10103
  | 98 => 101
  | 99 => 10000
  | 101 => 9901
  | 102 => 270
  | 103 => 9439
  | 104 => 176
  | 105 => 9347
  | 106 => 87
  | 107 => 9259
  | 110 => 80
  | 111 => 8929
  | 113 => 8850
  | 115 => 33961
  | 116 => 8547
  | 118 => 8475
  | 119 => 8333
  | 123 => 8130
  | 124 => 8000
  | 126 => 7874
  | 128 => 7752
  | 130 => 7634
  | 135 => 7407
  | 136 => 6481
  | 138 => 7144
  | 139 => 51
  | 140 => 7092
  | 143 => 6944
  | 145 => 136
  | 146 => 6713
  | 147 => 89
  | 148 => 6667
  | 149 => 44
  | 150 => 6623
  | 155 => 6331
  | 156 => 80
  | 157 => 6290
  | 158 => 39
  | 159 => 6250
  | 161 => 2668
  | 162 => 3505
  | 163 => 2630
  | 164 => 3467
  | 165 => 2593
  | 166 => 3431
  | 167 => 2557
  | 168 => 3395
  | 169 => 2522
  | _ => 0
def weightedDebt171Site (n:ℕ):ℚ := weightedDebt171Weight n+weightedDebt171Weight (n-1)
def weightedDebt171Cost (n:ℕ):ℚ := 1000000/n-weightedDebt171Site n
def weightedDebt171Required : Finset ℕ := {26,32,37,61,80,109,121,132,134,142,154,171}
def weightedDebt171Universe : Finset ℕ := Finset.Icc 26 171
def weightedDebt171Core : Finset ℕ := debt171Core weightedDebt171Universe
def weightedDebt171CoreMin (n:ℕ):ℚ := if n∈weightedDebt171Required then weightedDebt171Cost n else min 0 (weightedDebt171Cost n)
def weightedDebt171RowMin (p:ℕ):ℚ := match p with
  | 17 => (-105944/21)
  | 19 => (-455519/63)
  | 23 => (-2/21)
  | 29 => (0)
  | 31 => (0)
  | _ => 0

theorem weightedDebt171_site_eq : ∀ n∈weightedDebt171Universe,
    weightedSiteCharge weightedDebt171Edges weightedDebt171Weight n=weightedDebt171Site n:=by decide +kernel

theorem weightedDebt171_weights_nonneg : ∀ n∈weightedDebt171Edges,0≤weightedDebt171Weight n:=by decide +kernel

theorem weightedDebt171_local (p:ℕ) (hp:p∈debt171Rows) (A:Finset ℕ)
    (hA:A∈debt171Menu p) (hend:p=19→9∈A):
    weightedDebt171RowMin p≤∑ j∈A,weightedDebt171Cost (p*j):=by
  have hp':p=17∨p=19∨p=23∨p=29∨p=31:=by simpa [debt171Rows] using hp
  rcases hp' with rfl|rfl|rfl|rfl|rfl

  · exact (show ∀ T∈debt171Menu 17, (17=19→9∈T)→weightedDebt171RowMin 17≤∑ j∈T,weightedDebt171Cost (17*j) from by decide +kernel) A hA hend
  · exact (show ∀ T∈debt171Menu 19, (19=19→9∈T)→weightedDebt171RowMin 19≤∑ j∈T,weightedDebt171Cost (19*j) from by decide +kernel) A hA hend
  · exact (show ∀ T∈debt171Menu 23, (23=19→9∈T)→weightedDebt171RowMin 23≤∑ j∈T,weightedDebt171Cost (23*j) from by decide +kernel) A hA hend
  · exact (show ∀ T∈debt171Menu 29, (29=19→9∈T)→weightedDebt171RowMin 29≤∑ j∈T,weightedDebt171Cost (29*j) from by decide +kernel) A hA hend
  · exact (show ∀ T∈debt171Menu 31, (31=19→9∈T)→weightedDebt171RowMin 31≤∑ j∈T,weightedDebt171Cost (31*j) from by decide +kernel) A hA hend

theorem weightedDebt171_core_bound (S:Finset ℕ) (hS:S⊆weightedDebt171Universe)
    (hR:weightedDebt171Required⊆S):
    (∑ n∈weightedDebt171Core,weightedDebt171CoreMin n)≤
      ∑ n∈debt171Core S,weightedDebt171Cost n:=by
  classical
  have he : debt171Core S=weightedDebt171Core.filter (fun n=>n∈S):=by
    ext n
    simp only [debt171Core,weightedDebt171Core,Finset.mem_filter]
    constructor
    · exact fun h=>⟨⟨hS h.1,h.2⟩,h.1⟩
    · exact fun h=>⟨h.2,h.1.2⟩
  rw [he,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro n hn
  unfold weightedDebt171CoreMin
  by_cases hr:n∈weightedDebt171Required
  · rw [if_pos hr,if_pos (hR hr)]
  · rw [if_neg hr]
    split
    · exact min_le_right _ _
    · exact min_le_left _ _

theorem weightedDebt171_total_bound :
    1000000 < (∑ p∈debt171Rows,weightedDebt171RowMin p)+
      (∑ n∈weightedDebt171Core,weightedDebt171CoreMin n)+
      (∑ i∈weightedDebt171Edges,weightedDebt171Weight i):=by decide +kernel

theorem weightedDebt171_exclusion (S:Finset ℕ) (hS:S⊆Finset.Icc 26 171)
    (hR:weightedDebt171Required⊆S) (hg:gapSafe S 26 171) (hs:gridMass S=1):False:=by
  classical
  let R:=fun p:ℕ=>S.filter (fun n=>p∣n)
  let U:=debt171Rows.biUnion R
  have hd:(debt171Rows : Set ℕ).PairwiseDisjoint R:=by
    intro p hp q hq hne
    apply Finset.disjoint_left.mpr
    intro n hn1 hn2
    have h1:=Finset.mem_filter.mp hn1
    have h2:=Finset.mem_filter.mp hn2
    exact hne (debt171_unique_owner n p q (hS h1.1) hp hq h1.2 h2.2)
  have hU:U⊆S:=by
    intro n hn
    obtain ⟨p,hp,hpn⟩:=Finset.mem_biUnion.mp hn
    exact (Finset.mem_filter.mp hpn).1
  have he:S\U=debt171Core S:=by
    ext n
    simp only [U,debt171Core,Finset.mem_sdiff,Finset.mem_biUnion,R,Finset.mem_filter]
    constructor
    · rintro ⟨hn,hnot⟩
      exact ⟨hn,fun p hp hd=>hnot ⟨p,hp,hn,hd⟩⟩
    · rintro ⟨hn,hall⟩
      refine ⟨hn,?_⟩
      rintro ⟨p,hp,_,hd⟩
      exact hall p hp hd
  have hl:∀ p∈debt171Rows,weightedDebt171RowMin p≤∑ n∈R p,weightedDebt171Cost n:=by
    intro p hp
    have hp0:0<p:=by
      have hp':p=17∨p=19∨p=23∨p=29∨p=31:=by simpa [debt171Rows] using hp
      omega
    have hh:=weightedDebt171_local p hp (debt171ActualRow S p) (debt171_actual_menu S p hp hS hs) (by
      intro hp
      subst p
      apply Finset.mem_filter.mpr
      refine ⟨by decide,?_⟩
      exact hg.2.1)
    change _≤∑ n∈S.filter (fun n=>p∣n),_
    rw [←debt171_row_image S p hp hS,Finset.sum_image (fun _ _ _ _ hab=>Nat.eq_of_mul_eq_mul_left hp0 hab)]
    exact hh
  have hrows:=Finset.sum_le_sum hl
  rw [←Finset.sum_biUnion hd] at hrows
  have hcore:=weightedDebt171_core_bound S hS hR
  have hsplit:=Finset.sum_sdiff (f:=weightedDebt171Cost) hU
  rw [he] at hsplit
  have hgap:=weighted_gap_site_charge S weightedDebt171Edges 26 171 hg (by exact subset_rfl) weightedDebt171Weight weightedDebt171_weights_nonneg
  have hsite:(∑ n∈S,weightedSiteCharge weightedDebt171Edges weightedDebt171Weight n)=∑ n∈S,weightedDebt171Site n:=
    Finset.sum_congr rfl (fun n hn=>weightedDebt171_site_eq n (hS hn))
  rw [hsite] at hgap
  have hcost:(∑ n∈S,weightedDebt171Cost n)=1000000-∑ n∈S,weightedDebt171Site n:=by
    unfold weightedDebt171Cost
    rw [Finset.sum_sub_distrib]
    have hmass : (∑ n∈S,(1000000:ℚ)/n)=1000000:=by
      simp_rw [div_eq_mul_inv]
      rw [←Finset.mul_sum]
      have he : (∑ n∈S,(↑n:ℚ)⁻¹)=gridMass S:=by simp [gridMass,one_div]
      rw [he]
      rw [hs,mul_one]
    rw [hmass]
  have htotal:=weightedDebt171_total_bound
  linarith
def weightedDebt171GapWitness : Finset ℕ := {26,28,30,32,34,36,37,39,41,43,45,47,49,51,53,55,57,59,61,63,65,67,68,70,72,74,76,78,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,109,111,113,115,117,119,121,123,125,127,129,131,132,134,136,138,140,142,144,146,148,150,152,154,156,158,160,162,164,166,168,170,171}
theorem weightedDebt171_gap_witness :
    weightedDebt171Required⊆weightedDebt171GapWitness ∧
    weightedDebt171GapWitness⊆weightedDebt171Universe ∧
    gapSafe weightedDebt171GapWitness 26 171 ∧
    gridMass weightedDebt171GapWitness<1 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  refine ⟨by decide,by decide,?_⟩
  intro i hi hj
  have hm : i ∈ Finset.Ico 26 171 := Finset.mem_Ico.mpr ⟨hi,hj⟩
  exact (show ∀ i∈Finset.Ico 26 171,i∈weightedDebt171GapWitness∨i+1∈weightedDebt171GapWitness from by decide +kernel) i hm

#print axioms weightedDebt171_gap_witness
#print axioms weightedDebt171_exclusion
end Erdos287

