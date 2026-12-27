import CarrierPairCertificate
import ActualSparseRows
import AffineMenuAdd
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def c1169D:ℕ:=79211881234889091923261227200
def c1169W (n:ℕ):ℤ:=(c1169D/n:ℕ)
def c1169Num (S:Finset ℕ):ℤ:=∑ n∈S,c1169W n
def c1169A:Finset ℕ:={11,36,38,40,42,44,46,48,52,54,58,60,62,66,68,69}
def c1169B:Finset ℕ:={11,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,69}
def c1169P:Finset ℕ:={12,14,16,18,20,22,24,26,28,30,32,34}
def c1169Ref:Finset ℕ:={11,12,14,16,18,20,22,24,26,28,30,32,34,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,69}
def c1169Low:Finset ℕ:={11,13,15,17,19,21,23,25,27,29,31,33,35,36,38,40,42,44,46,48,50,52,54,56,58,60,62,64,66,68,69}
def c1169Upper:Finset ℕ:={11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,38,39,40,42,44,45,46,48,49,50,51,52,54,55,56,57,58,60,62,63,64,65,66,68,69}
def c1169Holes:Finset ℕ:={37,41,43,47,53,59,61,67}
def c1169Good (S:Finset ℕ):Prop:=
  S⊆Finset.Icc 11 69 ∧ 11∈S∧69∈S ∧ Disjoint S c1169Holes∧
    ∀ n∈Finset.Ico 11 69,n∈S∨n+1∈S
instance (S:Finset ℕ):Decidable (c1169Good S):=by unfold c1169Good;infer_instance
def c1169Step:ℤ:=548545237617902
def c1169AggStep:ℤ:=39181802686993
-- Exact aggregate lattice: all optional cleared weights differ from the
-- fixed reference by multiples of the weaker stride.
theorem c1169_aggregate_weight:
    ∀ n∈Finset.Icc 11 69, n∉c1169Holes→n∉c1169A→
      c1169AggStep∣c1169W n:=by decide +kernel
theorem c1169_aggregate_pass:
    c1169Good c1169Ref∧c1169Good c1169Low∧c1169Good c1169Upper∧
    c1169Num c1169Low≤c1169D∧(c1169D:ℤ)≤c1169Num c1169Upper∧
    c1169AggStep∣(c1169D:ℤ)-c1169Num c1169Ref:=by decide +kernel

-- In every pair select its smaller mass endpoint unless only
-- the left endpoint is available; an extra selection is charged.
def c1169PairChoice (S:Finset ℕ) (n:ℕ):ℕ:=if n+1∈S then n+1 else n

theorem c1169_pair_choice_mass (S:Finset ℕ)
    (hg:gapSafe S 11 69) (hA:c1169A⊆S):
    ∀ n∈c1169P,c1169PairChoice S n∈S:=by
  intro n hn
  have h:11≤n∧n<69:=by
    have ht:∀ n∈c1169P,11≤n∧n<69:=by decide +kernel
    exact ht n hn
  unfold c1169PairChoice
  split_ifs with hp
  · exact hp
  · exact (hg.2.2 n h.1 h.2).resolve_right hp

-- The three short free runs each require at least their midpoint,
-- or both outer sites. The midpoint's exact mass is the minimum.
def c1169R:Finset ℕ:={50,56,64}
def c1169ShortChoice (S:Finset ℕ) (n:ℕ):Finset ℕ:=
    if n∈S then {n} else {n-1,n+1}
theorem c1169_short_subset (S:Finset ℕ) (hg:gapSafe S 11 69):
    ∀ n∈c1169R,c1169ShortChoice S n⊆S:=by
  intro n hn
  have hh:12≤n∧n+1<69:=by
    have ht:∀ n∈c1169R,12≤n∧n+1<69:=by decide
    exact ht n hn
  unfold c1169ShortChoice
  split_ifs with h
  · exact Finset.singleton_subset_iff.mpr h
  · have h1:=hg.2.2 (n-1) (by omega) (by omega)
    rw [show n-1+1=n by omega] at h1
    have h2:=hg.2.2 n (by omega) (by omega)
    intro j hj
    simp at hj
    rcases hj with rfl|rfl
    · exact h1.resolve_right h
    · exact h2.resolve_left h
theorem c1169_short_penalty (n:ℕ) (hn:n∈c1169R):
    c1169W (n-1)+c1169W (n+1)≥c1169W n+512892343010407139172861994:=by
  have h:∀ n∈c1169R,c1169W (n-1)+c1169W (n+1)≥c1169W n+512892343010407139172861994:=by decide +kernel
  exact h n hn
def c1169T (S:Finset ℕ):Finset ℕ:=
    c1169A∪(c1169P.image (c1169PairChoice S))∪
      (c1169R.biUnion (c1169ShortChoice S))
theorem c1169T_subset (S:Finset ℕ) (hg:gapSafe S 11 69) (hA:c1169A⊆S):
    c1169T S⊆S:=by
  apply Finset.union_subset
  · apply Finset.union_subset hA
    intro n hn
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hn
    exact c1169_pair_choice_mass S hg hA i hi
  · intro n hn
    obtain ⟨i,hi,hn⟩:=Finset.mem_biUnion.mp hn
    exact c1169_short_subset S hg i hi hn

theorem c1169_pair_choice_range (S:Finset ℕ) (n:ℕ):
    c1169PairChoice S n=n∨c1169PairChoice S n=n+1:=by
  unfold c1169PairChoice;split_ifs <;> simp
theorem c1169_short_choice_range (S:Finset ℕ) (n j:ℕ)
    (hj:j∈c1169ShortChoice S n):j=n-1∨j=n∨j=n+1:=by
  unfold c1169ShortChoice at hj
  split_ifs at hj <;> simp at hj <;> omega

theorem c1169T_decomposition (S:Finset ℕ):
    c1169Num (c1169T S)=c1169Num c1169A+
      (∑ i∈c1169P,c1169W (c1169PairChoice S i))+
      ∑ i∈c1169R,c1169Num (c1169ShortChoice S i):=by
  classical
  have hpairInj:Set.InjOn (c1169PairChoice S) ↑c1169P:=by
    intro i hi j hj he
    have hn:∀ i∈c1169P,∀ j∈c1169P,i≠j→i+1 < j ∨ j+1 < i :=by decide +kernel
    by_contra hne
    rcases hn i hi j hj hne with h|h <;>
      rcases c1169_pair_choice_range S i with hi'|hi' <;>
      rcases c1169_pair_choice_range S j with hj'|hj' <;> omega
  have hshortDis:∀ i∈c1169R,∀ j∈c1169R,i≠j→Disjoint (c1169ShortChoice S i) (c1169ShortChoice S j):=by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro n h1 h2
    have hh:∀ i∈c1169R,∀ j∈c1169R,i≠j→i+2 < j ∨ j+2 < i :=by decide +kernel
    have h:=hh i hi j hj hne
    have h1':=c1169_short_choice_range S i n h1
    have h2':=c1169_short_choice_range S j n h2
    omega
  have hAP:Disjoint c1169A (c1169P.image (c1169PairChoice S)):=by
    apply Finset.disjoint_left.mpr
    intro n hn hp
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
    have hh:∀ i∈c1169P,i∉c1169A∧i+1∉c1169A:=by decide +kernel
    rcases c1169_pair_choice_range S i with h|h
    · exact (hh i hi).1 (h ▸ hn)
    · exact (hh i hi).2 (h ▸ hn)
  have hAR:Disjoint (c1169A∪c1169P.image (c1169PairChoice S)) (c1169R.biUnion (c1169ShortChoice S)):=by
    apply Finset.disjoint_left.mpr
    intro n hn hr
    obtain ⟨i,hi,hni⟩:=Finset.mem_biUnion.mp hr
    have h:=c1169_short_choice_range S i n hni
    rcases Finset.mem_union.mp hn with ha|hp
    · have hh:∀ i∈c1169R,i-1∉c1169A∧i∉c1169A∧i+1∉c1169A:=by decide +kernel
      have hh':=hh i hi
      rcases h with h|h|h
      · exact hh'.1 (h ▸ ha)
      · exact hh'.2.1 (h ▸ ha)
      · exact hh'.2.2 (h ▸ ha)
    · obtain ⟨j,hj,hjn⟩:=Finset.mem_image.mp hp
      have hh:∀ i∈c1169R,∀ j∈c1169P,j+1 < i-1 :=by decide +kernel
      have h1:=hh i hi j hj
      have h2:=c1169_pair_choice_range S j
      omega
  unfold c1169T c1169Num
  rw [Finset.sum_union hAR,Finset.sum_union hAP,Finset.sum_image hpairInj]
  rw [Finset.sum_biUnion]
  exact hshortDis

-- The minimum numerator baseline is a sum of one right endpoint
-- from each main pair, the fixed anchors, and the three midpoints.
theorem c1169_baseline : c1169Num c1169A+(∑ i∈c1169P,c1169W (i+1))+
    (∑ i∈c1169R,c1169W i)=78698988891878684784088365207:=by decide +kernel
theorem c1169_pair_weights:∀ i∈c1169P,
    c1169W (i+1)≤c1169W i ∧ c1169Step∣c1169W i-c1169W (i+1):=by decide +kernel

theorem c1169_pair_floor (S:Finset ℕ):
    (∑ i∈c1169P,c1169W (i+1))≤∑ i∈c1169P,c1169W (c1169PairChoice S i):=by
  apply Finset.sum_le_sum
  intro i hi
  rcases c1169_pair_choice_range S i with h|h
  · rw [h];exact (c1169_pair_weights i hi).1
  · rw [h]

theorem c1169_short_floor (S:Finset ℕ) (i:ℕ) (hi:i∈c1169R):
    c1169W i≤c1169Num (c1169ShortChoice S i):=by
  unfold c1169ShortChoice
  split_ifs
  · simp [c1169Num]
  · have h:∀ i∈c1169R,i-1≠i+1:=by decide
    unfold c1169Num
    rw [Finset.sum_insert (by simpa using h i hi),Finset.sum_singleton]
    linarith [c1169_short_penalty i hi]

theorem c1169_exclusion (S:Finset ℕ) (hS:S⊆Finset.Icc 11 69)
    (hg:gapSafe S 11 69) (hA:c1169A⊆S) (hs:c1169Num S=c1169D):False:=by
  let T:=c1169T S
  have hT:T⊆S:=c1169T_subset S hg hA
  have hnum:c1169Num T≤c1169Num S:=by
    unfold c1169Num
    apply Finset.sum_le_sum_of_subset_of_nonneg hT
    intro n hn hh
    unfold c1169W;positivity
  have hdec:=c1169T_decomposition S
  have hp:=c1169_pair_floor S
  have hr:=Finset.sum_le_sum (fun i hi=>c1169_short_floor S i hi)
  have hlo:78698988891878684784088365207≤c1169Num T:=by
    dsimp [T];linarith [c1169_baseline,hdec]
  have hMid:∀ i∈c1169R,i∈S:=by
    intro i hi
    by_contra hn
    have hlocal:c1169Num (c1169ShortChoice S i)≥c1169W i+512892343010407139172861994:=by
      unfold c1169ShortChoice
      rw [if_neg hn]
      have h:∀ i∈c1169R,i-1≠i+1:=by decide
      unfold c1169Num
      rw [Finset.sum_insert (by simpa using h i hi),Finset.sum_singleton]
      exact c1169_short_penalty i hi
    have hrest:=Finset.sum_le_sum (fun j hj=>c1169_short_floor S j (Finset.mem_of_mem_erase hj) :
      ∀ j∈c1169R.erase i,c1169W j≤c1169Num (c1169ShortChoice S j))
    have hsum1:=Finset.add_sum_erase c1169R c1169W hi
    have hsum2:=Finset.add_sum_erase c1169R (fun i=>c1169Num (c1169ShortChoice S i)) hi
    change c1169Num T=c1169Num c1169A+_+_ at hdec
    norm_num [c1169D] at hs
    linarith [c1169_baseline,hdec]
  have hEq:T=S:=by
    apply Finset.Subset.antisymm hT
    intro n hn
    by_contra hnot
    have hsub:insert n T⊆S:=Finset.insert_subset_iff.mpr ⟨hn,hT⟩
    have hmass:c1169Num (insert n T)≤c1169Num S:=by
      unfold c1169Num
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by unfold c1169W;positivity)
    have hsum:c1169Num (insert n T)=c1169W n+c1169Num T:=by
      unfold c1169Num;rw [Finset.sum_insert hnot]
    have hmin:∀ n∈Finset.Icc 11 69,512892343010407139172861994≤c1169W n:=by decide +kernel
    have hh:=hmin n (hS hn)
    norm_num [c1169D] at hs
    linarith
  have hshort:∑ i∈c1169R,c1169Num (c1169ShortChoice S i)=∑ i∈c1169R,c1169W i:=by
    apply Finset.sum_congr rfl
    intro i hi
    simp [c1169ShortChoice,hMid i hi,c1169Num]
  rw [hshort] at hdec
  have hstep:c1169Step∣∑ i∈c1169P,(c1169W (c1169PairChoice S i)-c1169W (i+1)):=by
    apply Finset.dvd_sum
    intro i hi
    rcases c1169_pair_choice_range S i with h|h
    · rw [h];exact (c1169_pair_weights i hi).2
    · rw [h,sub_self];exact dvd_zero _
  rw [Finset.sum_sub_distrib] at hstep
  change c1169Num T=c1169Num c1169A+_+_ at hdec
  have heq:(∑ i∈c1169P,c1169W (c1169PairChoice S i))-
      (∑ i∈c1169P,c1169W (i+1))=(c1169D:ℤ)-78698988891878684784088365207:=by
    rw [hEq,hs] at hdec
    linarith [c1169_baseline]
  rw [heq] at hstep
  norm_num [c1169D,c1169Step] at hstep

theorem c1169_actual_exclusion (S:Finset ℕ) (hS:S⊆Finset.Icc 11 69)
    (hg:gapSafe S 11 69) (hm:gridMass S=1):False:=by
  have hA:∀ n∈S,0<n∧n≤69:=by
    intro n hn;have :=Finset.mem_Icc.mp (hS hn);omega
  have hden:(gridMass S).den∣1:=by rw [hm];decide
  have hO:∀ p∈c1169Holes,p∉S:=by
    intro p hp h
    have hh:∀ p∈c1169Holes,p.Prime∧35≤p:=by decide +kernel
    obtain ⟨hprime,hp35⟩:=hh p hp
    have hocc:=actual_positive_occupancy_lower S 69 p 1 1 1 hprime (by decide) hA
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
  have hAnchor:c1169A⊆S:=by
    intro n hn
    have hclass:∀ n∈c1169A,n=11∨n=69∨
      (n+1∈c1169Holes)∨(n-1∈c1169Holes):=by decide +kernel
    have hbounds:∀ n∈c1169A,11≤n∧n≤69:=by decide
    have hb:=hbounds n hn
    rcases hclass n hn with rfl|rfl|h|h
    · exact hg.1
    · exact hg.2.1
    · have hnd:n+1∉S:=hO _ h
      have hlt:n<69:=by
        have hx:∀ p∈c1169Holes,p<69:=by decide
        have :=hx _ h;omega
      exact (hg.2.2 n hb.1 hlt).resolve_right hnd
    · have hnd:n-1∉S:=hO _ h
      have hlt:11<n:=by
        have hx:∀ p∈c1169Holes,11<p:=by decide
        have :=hx _ h;omega
      have hc:=hg.2.2 (n-1) (by omega) (by omega)
      rw [show n-1+1=n by omega] at hc
      exact hc.resolve_left hnd
  have hclear:(∑ n∈S,c1169D/n)=c1169D:=by
    have he:(∑ n∈S,((c1169D/n:ℕ):ℚ))=(c1169D:ℚ)*gridMass S:=by
      unfold gridMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hd:n∣c1169D:=by
        have hd':∀ n∈Finset.Icc 11 69,n∣c1169D:=by decide +kernel
        exact hd' n (hS hn)
      have hmul:((c1169D/n:ℕ):ℚ)*n=c1169D:=by exact_mod_cast Nat.div_mul_cancel hd
      have hn0:(n:ℚ)≠0:=by exact_mod_cast (hA n hn).1.ne'
      field_simp
      linarith
    rw [hm,mul_one,←Nat.cast_sum] at he
    exact_mod_cast he
  exact c1169_exclusion S hS hg hAnchor (by unfold c1169Num c1169W;rw [←Nat.cast_sum,hclear])
#print axioms c1169_aggregate_pass
#print axioms c1169_actual_exclusion
end Erdos287
