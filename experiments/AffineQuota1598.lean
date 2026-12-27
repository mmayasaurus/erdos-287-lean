import CarrierPairCertificate
import ActualSparseRows
import AffineStrict1169
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def c1598D:ℕ:=69720375229712477164533808935312303556800
def c1598W (n:ℕ):ℤ:=(c1598D/n:ℕ)
def c1598Num (S:Finset ℕ):ℤ:=∑ n∈S,c1598W n
def c1598A:Finset ℕ:={15,52,54,58,60,62,66,68,70,72,74,78,80,82,84,88,90,96,98}
def c1598P:Finset ℕ:={16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50}
def c1598Holes:Finset ℕ:={53,59,61,67,71,73,79,83,89,97}
def c1598Step:ℤ:=7499125954702993654
def c1598B:ℤ:=68836594018390554400621547713142202260937
def c1598Slack:ℤ:=883781211321922763912261222170101295863
def c1598PairChoice (S:Finset ℕ) (n:ℕ):ℕ:=if n+1∈S then n+1 else n
def c1598Seg (i:Fin 7):ℕ×ℕ:=![(54,58),(62,66),(68,70),(74,78),(80,82),(84,88),(90,96)] i
def c1598SegBase (i:Fin 7):ℤ:=![1245006700530579949366675159559148277800,1089380862964257455695840764614254743075,0,917373358285690489007023801780425046800,0,810702037554796246099230336457119808800,1499536285005379365472165640838123087600] i
def c1598Interior (i:Fin 7):Finset ℕ:=Finset.Ioo (c1598Seg i).1 (c1598Seg i).2
def c1598Local (i:Fin 7) (S:Finset ℕ):Finset ℕ:=S∩c1598Interior i
def c1598Menu (i:Fin 7):Finset (Finset ℕ):=(c1598Interior i).powerset.filter
  (fun T=>∀ n∈Finset.Ico ((c1598Seg i).1+1) ((c1598Seg i).2-1),n∈T∨n+1∈T)
theorem c1598_local_menu (S:Finset ℕ) (hg:gapSafe S 15 98) (i:Fin 7):c1598Local i S∈c1598Menu i:=by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,?_⟩
  intro n hn
  have hb:∀ i:Fin 7,15≤(c1598Seg i).1∧(c1598Seg i).2≤98:=by decide
  have hi:=Finset.mem_Ico.mp hn
  have hh:=hb i
  rcases hg.2.2 n (by omega) (by omega) with h|h
  · exact Or.inl (Finset.mem_inter.mpr ⟨h,Finset.mem_Ioo.mpr (by omega)⟩)
  · exact Or.inr (Finset.mem_inter.mpr ⟨h,Finset.mem_Ioo.mpr (by omega)⟩)
theorem c1598_local_bounds:∀ i:Fin 7,∀ T∈c1598Menu i,
    c1598SegBase i≤c1598Num T ∧
    (c1598Num T≤c1598SegBase i+c1598Slack→c1598Step∣c1598Num T-c1598SegBase i):=by decide +kernel
theorem c1598_pair_range (S:Finset ℕ) (n:ℕ):
    c1598PairChoice S n=n∨c1598PairChoice S n=n+1:=by
  unfold c1598PairChoice;split_ifs <;> simp
theorem c1598_pair_mem (S:Finset ℕ) (hg:gapSafe S 15 98):∀ n∈c1598P,c1598PairChoice S n∈S:=by
  intro n hn
  have h:∀ n∈c1598P,15≤n∧n<98:=by decide
  unfold c1598PairChoice
  split_ifs with hp
  · exact hp
  · exact (hg.2.2 n (h n hn).1 (h n hn).2).resolve_right hp
theorem c1598_pair_weights:∀ n∈c1598P,c1598W (n+1)≤c1598W n ∧ c1598Step∣c1598W n-c1598W (n+1):=by decide +kernel
theorem c1598_pair_floor (S:Finset ℕ): (∑ n∈c1598P,c1598W (n+1))≤∑ n∈c1598P,c1598W (c1598PairChoice S n):=by
  apply Finset.sum_le_sum
  intro n hn
  rcases c1598_pair_range S n with h|h
  · rw [h];exact (c1598_pair_weights n hn).1
  · rw [h]
def c1598T (S:Finset ℕ):Finset ℕ:=
  c1598A∪(c1598P.image (c1598PairChoice S))∪Finset.univ.biUnion (fun i:Fin 7=>c1598Local i S)
theorem c1598T_sub (S:Finset ℕ) (hg:gapSafe S 15 98) (hA:c1598A⊆S):c1598T S⊆S:=by
  apply Finset.union_subset
  · apply Finset.union_subset hA
    intro n hn
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hn
    exact c1598_pair_mem S hg i hi
  · intro n hn
    obtain ⟨i,hi,hm⟩:=Finset.mem_biUnion.mp hn
    exact (Finset.mem_inter.mp hm).1
theorem c1598T_decomposition (S:Finset ℕ):
    c1598Num (c1598T S)=c1598Num c1598A+
      (∑ i∈c1598P,c1598W (c1598PairChoice S i))+
      ∑ i:Fin 7,c1598Num (c1598Local i S):=by
  classical
  have hpairInj:Set.InjOn (c1598PairChoice S) ↑c1598P:=by
    intro i hi j hj he
    have hn:∀ i∈c1598P,∀ j∈c1598P,i≠j→i+1 < j ∨ j+1 < i :=by decide +kernel
    by_contra hne
    rcases hn i hi j hj hne with h|h <;>
      rcases c1598_pair_range S i with hi'|hi' <;>
      rcases c1598_pair_range S j with hj'|hj' <;> omega
  have hlocal:∀ i:Fin 7,∀ j:Fin 7,i≠j→Disjoint (c1598Local i S) (c1598Local j S):=by
    intro i j hne
    apply Finset.disjoint_left.mpr
    intro n hi hj
    have hh:∀ i:Fin 7,∀ j:Fin 7,i≠j→Disjoint (c1598Interior i) (c1598Interior j):=by decide +kernel
    exact (Finset.disjoint_left.mp (hh i j hne)) (Finset.mem_inter.mp hi).2 (Finset.mem_inter.mp hj).2
  have hAP:Disjoint c1598A (c1598P.image (c1598PairChoice S)):=by
    apply Finset.disjoint_left.mpr
    intro n hn hp
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
    have hh:∀ i∈c1598P,i∉c1598A∧i+1∉c1598A:=by decide +kernel
    rcases c1598_pair_range S i with h|h
    · exact (hh i hi).1 (h ▸ hn)
    · exact (hh i hi).2 (h ▸ hn)
  have hAR:Disjoint (c1598A∪c1598P.image (c1598PairChoice S)) (Finset.univ.biUnion (fun i:Fin 7=>c1598Local i S)):=by
    apply Finset.disjoint_left.mpr
    intro n hn hr
    obtain ⟨i,hi,hni⟩:=Finset.mem_biUnion.mp hr
    have hmem: n∈c1598Interior i:=(Finset.mem_inter.mp hni).2
    rcases Finset.mem_union.mp hn with ha|hp
    · have hh:∀ i:Fin 7,Disjoint c1598A (c1598Interior i):=by decide
      exact (Finset.disjoint_left.mp (hh i)) ha hmem
    · obtain ⟨j,hj,hjn⟩:=Finset.mem_image.mp hp
      have hh:∀ i:Fin 7,∀ j∈c1598P,j∉c1598Interior i∧j+1∉c1598Interior i:=by decide +kernel
      rcases c1598_pair_range S j with he|he
      · rw [←hjn,he] at hmem;exact (hh i j hj).1 hmem
      · rw [←hjn,he] at hmem;exact (hh i j hj).2 hmem
  unfold c1598T c1598Num
  rw [Finset.sum_union hAR,Finset.sum_union hAP,Finset.sum_image hpairInj,Finset.sum_biUnion]
  intro i hi j hj hne
  exact hlocal i j hne
theorem c1598_baseline:
    c1598Num c1598A+(∑ i∈c1598P,c1598W (i+1))+(∑ i:Fin 7,c1598SegBase i)=c1598B:=by decide +kernel

theorem c1598_quota_exclusion (S:Finset ℕ) (hS:S⊆Finset.Icc 15 98)
    (hg:gapSafe S 15 98) (hA:c1598A⊆S) (hH:Disjoint S c1598Holes)
    (hs:c1598Num S=c1598D):False:=by
  let T:=c1598T S
  have hT:T⊆S:=c1598T_sub S hg hA
  have hnum:c1598Num T≤c1598Num S:=by
    unfold c1598Num
    exact Finset.sum_le_sum_of_subset_of_nonneg hT (fun _ _ _=>by unfold c1598W;positivity)
  have hdec:=c1598T_decomposition S
  have hp:=c1598_pair_floor S
  have hloc (i:Fin 7):c1598SegBase i≤c1598Num (c1598Local i S):=
    (c1598_local_bounds i _ (c1598_local_menu S hg i)).1
  have hr:=Finset.sum_le_sum (fun i (_:i∈(Finset.univ:Finset (Fin 7)))=>hloc i)
  have hlo:c1598B≤c1598Num T:=by change c1598B≤c1598Num (c1598T S);linarith [c1598_baseline,hdec]
  have hbudget (i:Fin 7):c1598Num (c1598Local i S)≤c1598SegBase i+c1598Slack:=by
    have hrest:=Finset.sum_le_sum (fun j (_:j∈Finset.univ.erase i)=>hloc j)
    have h1:=Finset.add_sum_erase Finset.univ c1598SegBase (Finset.mem_univ i)
    have h2:=Finset.add_sum_erase Finset.univ (fun i=>c1598Num (c1598Local i S)) (Finset.mem_univ i)
    change c1598Num T=c1598Num c1598A+_+_ at hdec
    norm_num [c1598D,c1598B,c1598Slack] at hs hlo ⊢
    have hbase := c1598_baseline
    norm_num [c1598B] at hbase
    linarith [hbase]
  have heq:T=S:=by
    apply Finset.Subset.antisymm hT
    intro n hn
    by_contra hnot
    have hclass:∀ n∈Finset.Icc 15 98,n∈c1598A∨n∈c1598Holes∨n∈Finset.Icc 16 51∨∃ i:Fin 7,n∈c1598Interior i:=by decide +kernel
    rcases hclass n (hS hn) with ha|hh|hp'|⟨i,hi⟩
    · exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _ ha))
    · exact (Finset.disjoint_left.mp hH) hn hh
    · have hm:c1598Num (insert n T)≤c1598Num S:=by
        unfold c1598Num
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset_iff.mpr ⟨hn,hT⟩) (fun _ _ _=>by unfold c1598W;positivity)
      have hsum:c1598Num (insert n T)=c1598W n+c1598Num T:=by unfold c1598Num;rw [Finset.sum_insert hnot]
      have hmin:∀ n∈Finset.Icc 16 51,c1598Slack<c1598W n:=by decide +kernel
      have h:=hmin n hp'
      norm_num [c1598D,c1598B,c1598Slack] at hs hlo h
      linarith
    · exact hnot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,Finset.mem_inter.mpr ⟨hn,hi⟩⟩))
  have hps:c1598Step∣∑ i∈c1598P,(c1598W (c1598PairChoice S i)-c1598W (i+1)):=by
    apply Finset.dvd_sum
    intro i hi
    rcases c1598_pair_range S i with h|h
    · rw [h];exact (c1598_pair_weights i hi).2
    · rw [h,sub_self];exact dvd_zero _
  have hrs:c1598Step∣∑ i:Fin 7,(c1598Num (c1598Local i S)-c1598SegBase i):=by
    apply Finset.dvd_sum
    intro i hi
    exact (c1598_local_bounds i _ (c1598_local_menu S hg i)).2 (hbudget i)
  have hsum:=dvd_add hps hrs
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib] at hsum
  have he:((∑ i∈c1598P,c1598W (c1598PairChoice S i))-(∑ i∈c1598P,c1598W (i+1)))+
       ((∑ i:Fin 7,c1598Num (c1598Local i S))-(∑ i:Fin 7,c1598SegBase i))=(c1598D:ℤ)-c1598B:=by
    change c1598Num T=_ at hdec
    rw [heq,hs] at hdec
    linarith [c1598_baseline]
  rw [he] at hsum
  norm_num [c1598D,c1598B,c1598Step] at hsum
theorem c1598_actual_exclusion (S:Finset ℕ) (hS:S⊆Finset.Icc 15 98)
    (hg:gapSafe S 15 98) (hm:gridMass S=1):False:=by
  have hA:∀ n∈S,0<n∧n≤98:=by
    intro n hn;have :=Finset.mem_Icc.mp (hS hn);omega
  have hden:(gridMass S).den∣1:=by rw [hm];decide
  have hO:∀ p∈c1598Holes,p∉S:=by
    intro p hp h
    have hh:∀ p∈c1598Holes,p.Prime∧50≤p:=by decide +kernel
    obtain ⟨hprime,hp50⟩:=hh p hp
    have hocc:=actual_positive_occupancy_lower S 98 p 1 1 1 hprime (by decide) hA
      (by simp;omega) hden (by decide) (by simp;omega) ⟨p,h,by simp⟩
    have hsub:maxPowerCofactors S p 1⊆({1}:Finset ℕ):=by
      intro j hj
      have he:=hA _ ((max_power_cofactor_carrier S p 1 j hprime).mp hj)
      simp only [pow_one] at he
      simp
      by_contra hne
      have hj2:2≤j:=by
        by_contra! hlt
        have :j=0:=by omega
        simp [this] at he
      nlinarith [Nat.mul_le_mul_left p hj2]
    have hcard:=Finset.card_le_card hsub
    simp at hcard
    omega
  have hAnchor:c1598A⊆S:=by
    intro n hn
    have hclass:∀ n∈c1598A,n=15∨n=98∨
      (n+1∈c1598Holes)∨(n-1∈c1598Holes):=by decide +kernel
    have hbounds:∀ n∈c1598A,15≤n∧n≤98:=by decide
    have hb:=hbounds n hn
    rcases hclass n hn with rfl|rfl|h|h
    · exact hg.1
    · exact hg.2.1
    · have hnd:n+1∉S:=hO _ h
      have hlt:n<98:=by
        have hx:∀ p∈c1598Holes,p<98:=by decide
        have :=hx _ h;omega
      exact (hg.2.2 n hb.1 hlt).resolve_right hnd
    · have hnd:n-1∉S:=hO _ h
      have hlt:15<n:=by
        have hx:∀ p∈c1598Holes,15<p:=by decide
        have :=hx _ h;omega
      have hc:=hg.2.2 (n-1) (by omega) (by omega)
      rw [show n-1+1=n by omega] at hc
      exact hc.resolve_left hnd
  have hclear:(∑ n∈S,c1598D/n)=c1598D:=by
    have he:(∑ n∈S,((c1598D/n:ℕ):ℚ))=(c1598D:ℚ)*gridMass S:=by
      unfold gridMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hd:n∣c1598D:=by
        have hd':∀ n∈Finset.Icc 15 98,n∣c1598D:=by decide +kernel
        exact hd' n (hS hn)
      have hmul:((c1598D/n:ℕ):ℚ)*n=c1598D:=by exact_mod_cast Nat.div_mul_cancel hd
      have hn0:(n:ℚ)≠0:=by exact_mod_cast (hA n hn).1.ne'
      field_simp
      linarith
    rw [hm,mul_one,←Nat.cast_sum] at he
    exact_mod_cast he
  exact c1598_quota_exclusion S hS hg hAnchor (Finset.disjoint_left.mpr (fun n hn hhole=>hO n hhole hn)) (by unfold c1598Num c1598W;rw [←Nat.cast_sum,hclear])
#print axioms c1598_quota_exclusion
#print axioms c1598_actual_exclusion
end Erdos287
