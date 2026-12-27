import WeightedDebt171
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000

def compositeDebt171Edges : Finset ℕ := Finset.Ico 26 171
def compositeDebt171Weight (n:ℕ):ℚ := match n with
  | 27 => 12653
  | 28 => 23061
  | 30 => 33333
  | 31 => 31250
  | 33 => 19987
  | 35 => 19971
  | 36 => 7806
  | 37 => 19221
  | 38 => 25641
  | 41 => 23281
  | 42 => 529
  | 43 => 22727
  | 45 => 22222
  | 47 => 20833
  | 49 => 20000
  | 51 => 363
  | 52 => 18868
  | 57 => 36012
  | 58 => 16949
  | 60 => 16393
  | 62 => 15406
  | 63 => 467
  | 64 => 15158
  | 65 => 226
  | 66 => 14925
  | 68 => 32467
  | 69 => 14286
  | 71 => 13889
  | 73 => 13514
  | 78 => 12658
  | 81 => 12052
  | 82 => 143
  | 83 => 11905
  | 86 => 11628
  | 87 => 11364
  | 91 => 10989
  | 93 => 5607
  | 94 => 5031
  | 95 => 107
  | 96 => 10309
  | 99 => 10000
  | 101 => 9901
  | 102 => 9362
  | 103 => 347
  | 104 => 9269
  | 105 => 255
  | 106 => 9179
  | 107 => 167
  | 108 => 9092
  | 109 => 82
  | 110 => 9009
  | 113 => 8850
  | 115 => 8393
  | 116 => 8547
  | 118 => 8475
  | 119 => 8266
  | 120 => 68
  | 121 => 8197
  | 123 => 8130
  | 126 => 7874
  | 128 => 7752
  | 130 => 7634
  | 132 => 7576
  | 133 => 1593
  | 134 => 5870
  | 135 => 1537
  | 136 => 7299
  | 138 => 7094
  | 139 => 100
  | 140 => 7043
  | 141 => 49
  | 142 => 6993
  | 144 => 6944
  | 145 => 3054
  | 146 => 3795
  | 147 => 3008
  | 148 => 3749
  | 149 => 2962
  | 150 => 3704
  | 151 => 2918
  | 153 => 505
  | 154 => 5989
  | 155 => 6331
  | 156 => 80
  | 157 => 6290
  | 158 => 39
  | 159 => 6250
  | 161 => 6063
  | 162 => 110
  | 163 => 6025
  | 164 => 72
  | 165 => 5988
  | 166 => 36
  | 167 => 5952
  | 169 => 5917
  | _ => 0
def compositeDebt171Site (n:ℕ):ℚ := compositeDebt171Weight n+compositeDebt171Weight (n-1)
def compositeDebt171Cost (n:ℕ):ℚ := 1000000/n-compositeDebt171Site n
def compositeDebt171Required : Finset ℕ := {26,40,54,56,75,77,80,90,98,112,125,171}
def compositeDebt171Universe : Finset ℕ := Finset.Icc 26 171
def compositeDebt171Core : Finset ℕ := debt171Core compositeDebt171Universe
def compositeDebt171CoreMin (n:ℕ):ℚ := if n∈compositeDebt171Required then compositeDebt171Cost n else min 0 (compositeDebt171Cost n)
def compositeDebt171RowMin (p:ℕ):ℚ := match p with
  | 17 => (-58606/7)
  | 19 => (-903953/63)
  | 23 => (0)
  | 29 => (0)
  | 31 => (0)
  | _ => 0

theorem compositeDebt171_site_eq : ∀ n∈compositeDebt171Universe,
    weightedSiteCharge compositeDebt171Edges compositeDebt171Weight n=compositeDebt171Site n:=by decide +kernel

theorem compositeDebt171_weights_nonneg : ∀ n∈compositeDebt171Edges,0≤compositeDebt171Weight n:=by decide +kernel

theorem compositeDebt171_local (p:ℕ) (hp:p∈debt171Rows) (A:Finset ℕ)
    (hA:A∈debt171Menu p) (hend:p=19→9∈A):
    compositeDebt171RowMin p≤∑ j∈A,compositeDebt171Cost (p*j):=by
  have hp':p=17∨p=19∨p=23∨p=29∨p=31:=by simpa [debt171Rows] using hp
  rcases hp' with rfl|rfl|rfl|rfl|rfl

  · exact (show ∀ T∈debt171Menu 17, (17=19→9∈T)→compositeDebt171RowMin 17≤∑ j∈T,compositeDebt171Cost (17*j) from by decide +kernel) A hA hend
  · exact (show ∀ T∈debt171Menu 19, (19=19→9∈T)→compositeDebt171RowMin 19≤∑ j∈T,compositeDebt171Cost (19*j) from by decide +kernel) A hA hend
  · exact (show ∀ T∈debt171Menu 23, (23=19→9∈T)→compositeDebt171RowMin 23≤∑ j∈T,compositeDebt171Cost (23*j) from by decide +kernel) A hA hend
  · exact (show ∀ T∈debt171Menu 29, (29=19→9∈T)→compositeDebt171RowMin 29≤∑ j∈T,compositeDebt171Cost (29*j) from by decide +kernel) A hA hend
  · exact (show ∀ T∈debt171Menu 31, (31=19→9∈T)→compositeDebt171RowMin 31≤∑ j∈T,compositeDebt171Cost (31*j) from by decide +kernel) A hA hend

theorem compositeDebt171_core_bound (S:Finset ℕ) (hS:S⊆compositeDebt171Universe)
    (hR:compositeDebt171Required⊆S):
    (∑ n∈compositeDebt171Core,compositeDebt171CoreMin n)≤
      ∑ n∈debt171Core S,compositeDebt171Cost n:=by
  classical
  have he : debt171Core S=compositeDebt171Core.filter (fun n=>n∈S):=by
    ext n
    simp only [debt171Core,compositeDebt171Core,Finset.mem_filter]
    constructor
    · exact fun h=>⟨⟨hS h.1,h.2⟩,h.1⟩
    · exact fun h=>⟨h.2,h.1.2⟩
  rw [he,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro n hn
  unfold compositeDebt171CoreMin
  by_cases hr:n∈compositeDebt171Required
  · rw [if_pos hr,if_pos (hR hr)]
  · rw [if_neg hr]
    split
    · exact min_le_right _ _
    · exact min_le_left _ _

theorem compositeDebt171_total_bound :
    1000000 < (∑ p∈debt171Rows,compositeDebt171RowMin p)+
      (∑ n∈compositeDebt171Core,compositeDebt171CoreMin n)+
      (∑ i∈compositeDebt171Edges,compositeDebt171Weight i):=by decide +kernel

theorem compositeDebt171_exclusion (S:Finset ℕ) (hS:S⊆Finset.Icc 26 171)
    (hR:compositeDebt171Required⊆S) (hg:gapSafe S 26 171) (hs:gridMass S=1):False:=by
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
  have hl:∀ p∈debt171Rows,compositeDebt171RowMin p≤∑ n∈R p,compositeDebt171Cost n:=by
    intro p hp
    have hp0:0<p:=by
      have hp':p=17∨p=19∨p=23∨p=29∨p=31:=by simpa [debt171Rows] using hp
      omega
    have hh:=compositeDebt171_local p hp (debt171ActualRow S p) (debt171_actual_menu S p hp hS hs) (by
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
  have hcore:=compositeDebt171_core_bound S hS hR
  have hsplit:=Finset.sum_sdiff (f:=compositeDebt171Cost) hU
  rw [he] at hsplit
  have hgap:=weighted_gap_site_charge S compositeDebt171Edges 26 171 hg (by exact subset_rfl) compositeDebt171Weight compositeDebt171_weights_nonneg
  have hsite:(∑ n∈S,weightedSiteCharge compositeDebt171Edges compositeDebt171Weight n)=∑ n∈S,compositeDebt171Site n:=
    Finset.sum_congr rfl (fun n hn=>compositeDebt171_site_eq n (hS hn))
  rw [hsite] at hgap
  have hcost:(∑ n∈S,compositeDebt171Cost n)=1000000-∑ n∈S,compositeDebt171Site n:=by
    unfold compositeDebt171Cost
    rw [Finset.sum_sub_distrib]
    have hmass : (∑ n∈S,(1000000:ℚ)/n)=1000000:=by
      simp_rw [div_eq_mul_inv]
      rw [←Finset.mul_sum]
      have he : (∑ n∈S,(↑n:ℚ)⁻¹)=gridMass S:=by simp [gridMass,one_div]
      rw [he]
      rw [hs,mul_one]
    rw [hmass]
  have htotal:=compositeDebt171_total_bound
  linarith
def compositeDebt171GapWitness : Finset ℕ := {26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,57,59,61,63,65,67,68,70,72,74,75,77,79,80,82,84,86,88,90,92,94,96,98,100,102,104,106,108,110,112,114,116,118,120,122,123,125,127,129,131,133,135,137,139,141,143,145,147,149,151,153,155,157,159,161,163,165,167,169,171}
theorem compositeDebt171_gap_witness :
    compositeDebt171Required⊆compositeDebt171GapWitness ∧
    compositeDebt171GapWitness⊆compositeDebt171Universe ∧
    gapSafe compositeDebt171GapWitness 26 171 ∧
    gridMass compositeDebt171GapWitness<1 := by
  refine ⟨by decide +kernel,by decide +kernel,?_,by decide +kernel⟩
  refine ⟨by decide,by decide,?_⟩
  intro i hi hj
  have hm : i ∈ Finset.Ico 26 171 := Finset.mem_Ico.mpr ⟨hi,hj⟩
  exact (show ∀ i∈Finset.Ico 26 171,i∈compositeDebt171GapWitness∨i+1∈compositeDebt171GapWitness from by decide +kernel) i hm

#print axioms compositeDebt171_gap_witness
#print axioms compositeDebt171_exclusion
end Erdos287

