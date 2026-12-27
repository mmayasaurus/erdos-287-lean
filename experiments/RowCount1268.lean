import AffineQuota1598
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def c1268D:ℕ:=79211881234889091923261227200
def c1268W (n:ℕ):ℤ:=(c1268D/n:ℕ)
def c1268Num (S:Finset ℕ):ℤ:=∑ n∈S,c1268W n
def c1268H:Finset ℕ:={37,41,43,47,53,59,61,67}
def c1268Row:Finset ℕ:={13,26,39,52,65}
def c1268Row3:Finset ℕ:={26,39,52}
def c1268Row4:Finset ℕ:={13,26,52,65}
def c1268A3:Finset ℕ:={12,14,26,36,38,39,40,42,44,46,48,52,54,58,60,62,64,66,68}
def c1268F3:Finset ℕ:={15,16,17,18,19,20,21,22,23,24,25,27,28,29,30,31,32,33,34,35,45,49,50,51,55,56,57,63}
def c1268A4:Finset ℕ:={12,13,26,36,38,40,42,44,46,48,52,54,58,60,62,65,66,68}
def c1268P:Finset ℕ:={14,16,18,20,22,24,27,29,31,33,49,55,63}
def c1268Fix:Finset ℕ:={27,29,31,33,49,55}
def c1268Free:Finset ℕ:={14,16,18,20,22,24,63}
def c1268B:ℤ:=78606683869072681618950865757
def c1268Slack:ℤ:=605197365816410304310361443
def c1268G:ℤ:=9616272288060631011
def c1268G3:ℤ:=1018726869861818
def c1268Choice (S:Finset ℕ) (n:ℕ):ℕ:=if n+1∈S then n+1 else n
def c1268T (S:Finset ℕ):Finset ℕ:=c1268A4∪c1268P.image (c1268Choice S)

theorem c1268_phase3 (S:Finset ℕ) (hA:c1268A3⊆S)
    (hcover:S⊆c1268A3∪c1268F3) (hs:c1268Num S=c1268D):False:=by
  have hd:Disjoint c1268A3 (S\c1268A3):=Finset.disjoint_sdiff
  have he:c1268A3∪(S\c1268A3)=S:=Finset.union_sdiff_of_subset hA
  have hh:∀ n∈c1268F3,c1268G3∣c1268W n:=by decide +kernel
  have hsum:c1268G3∣∑ n∈S\c1268A3,c1268W n:=by
    apply Finset.dvd_sum
    intro n hn
    have hm:=Finset.mem_sdiff.mp hn
    exact hh n ((Finset.mem_union.mp (hcover hm.1)).resolve_left hm.2)
  have hnum:c1268Num S=c1268Num c1268A3+∑ n∈S\c1268A3,c1268W n:=by
    conv_lhs => rw [←he]
    unfold c1268Num
    rw [Finset.sum_union hd]
  have heq:(∑ n∈S\c1268A3,c1268W n)=(c1268D:ℤ)-c1268Num c1268A3:=by linarith
  rw [heq] at hsum
  have hfail:¬c1268G3∣(c1268D:ℤ)-c1268Num c1268A3:=by decide +kernel
  exact hfail hsum

theorem c1268_choice_range (S:Finset ℕ) (n:ℕ):c1268Choice S n=n∨c1268Choice S n=n+1:=by
  unfold c1268Choice;split_ifs <;> simp
theorem c1268_choice_mem (S:Finset ℕ) (hg:gapSafe S 12 68):∀ n∈c1268P,c1268Choice S n∈S:=by
  intro n hn
  have h:∀ n∈c1268P,12≤n∧n<68:=by decide
  unfold c1268Choice
  split_ifs with hh
  · exact hh
  · exact (hg.2.2 n (h n hn).1 (h n hn).2).resolve_right hh
theorem c1268T_sub (S:Finset ℕ) (hg:gapSafe S 12 68) (hA:c1268A4⊆S):c1268T S⊆S:=by
  apply Finset.union_subset hA
  intro n hn
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hn
  exact c1268_choice_mem S hg i hi
theorem c1268_decomp (S:Finset ℕ):c1268Num (c1268T S)=c1268Num c1268A4+∑ i∈c1268P,c1268W (c1268Choice S i):=by
  classical
  have hi:Set.InjOn (c1268Choice S) ↑c1268P:=by
    intro i hi j hj he
    have h:∀ i∈c1268P,∀ j∈c1268P,i≠j→i+1 < j∨j+1 < i:=by decide +kernel
    by_contra hne
    rcases h i hi j hj hne with h|h <;> rcases c1268_choice_range S i with h1|h1 <;> rcases c1268_choice_range S j with h2|h2 <;> omega
  have hd:Disjoint c1268A4 (c1268P.image (c1268Choice S)):=by
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hm
    have h:∀ i∈c1268P,i∉c1268A4∧i+1∉c1268A4:=by decide +kernel
    rcases c1268_choice_range S i with he|he
    · exact (h i hi).1 (he ▸ hn)
    · exact (h i hi).2 (he ▸ hn)
  unfold c1268T c1268Num
  rw [Finset.sum_union hd,Finset.sum_image hi]
theorem c1268_floor (S:Finset ℕ):(∑ n∈c1268P,c1268W (n+1))≤∑ n∈c1268P,c1268W (c1268Choice S n):=by
  apply Finset.sum_le_sum
  intro n hn
  have h:∀ n∈c1268P,c1268W (n+1)≤c1268W n:=by decide +kernel
  rcases c1268_choice_range S n with hh|hh
  · rw [hh];exact h n hn
  · rw [hh]
theorem c1268_baseline:c1268Num c1268A4+(∑ n∈c1268P,c1268W (n+1))=c1268B:=by decide +kernel

theorem c1268_phase4 (S:Finset ℕ) (hS:S⊆Finset.Icc 12 68) (hg:gapSafe S 12 68)
    (hA:c1268A4⊆S) (hs:c1268Num S=c1268D):False:=by
  let T:=c1268T S
  have hT:T⊆S:=c1268T_sub S hg hA
  have hdec:=c1268_decomp S
  change c1268Num T=_ at hdec
  have hlo:c1268B≤c1268Num T:=by linarith [c1268_floor S,c1268_baseline]
  have heq:T=S:=by
    apply Finset.Subset.antisymm hT
    intro n hn
    by_contra hnot
    have hm:c1268Num (insert n T)≤c1268Num S:=by
      unfold c1268Num
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.insert_subset_iff.mpr ⟨hn,hT⟩) (fun _ _ _=>by unfold c1268W;positivity)
    have he:c1268Num (insert n T)=c1268W n+c1268Num T:=by unfold c1268Num;rw [Finset.sum_insert hnot]
    have h:∀ n∈Finset.Icc 12 68,c1268Slack<c1268W n:=by decide +kernel
    have hh:=h n (hS hn)
    norm_num [c1268D,c1268B,c1268Slack] at hs hlo hh
    linarith
  have hocc(n:ℕ)(hn:n∈S):n∈c1268A4∨∃ i∈c1268P,c1268Choice S i=n:=by
    have hm:n∈T:=heq.symm ▸ hn
    rcases Finset.mem_union.mp hm with h|h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_image.mp h)
  -- Uncharged sites are omitted, so the right endpoint of each
  -- pair in the even-width sections is forced, working backward.
  have hnot(n:ℕ)(hn:n∉c1268A4)(hp:∀ i∈c1268P,n≠i∧n≠i+1):n∉S:=by
    intro hh
    rcases hocc n hh with h|⟨i,hi,hh'⟩
    · exact hn h
    · rcases c1268_choice_range S i with h|h
      · exact (hp i hi).1 (hh'.symm.trans h)
      · exact (hp i hi).2 (hh'.symm.trans h)
  have h35:35∉S:=hnot 35 (by decide) (by decide +kernel)
  have h51:51∉S:=hnot 51 (by decide) (by decide +kernel)
  have h57:57∉S:=hnot 57 (by decide) (by decide +kernel)
  have h34:34∈S:=(hg.2.2 34 (by decide) (by decide)).resolve_right h35
  have h50:50∈S:=(hg.2.2 50 (by decide) (by decide)).resolve_right h51
  have h56:56∈S:=(hg.2.2 56 (by decide) (by decide)).resolve_right h57
  have hleft(n:ℕ)(hn:n∈c1268P)(hr:n+1∈S):n∉S:=by
    intro hh
    rcases hocc n hh with h|⟨i,hi,he⟩
    · have hf:∀ i∈c1268P,i∉c1268A4:=by decide
      exact hf n hn h
    · by_cases hij:i=n
      · subst i; simp [c1268Choice,hr] at he
      · have h:∀ i∈c1268P,∀ j∈c1268P,i≠j→i+1 < j∨j+1 < i:=by decide +kernel
        rcases h i hi n hn hij with h|h <;> rcases c1268_choice_range S i with h1|h1 <;> omega
  have h33:33∉S:=hleft 33 (by decide) h34
  have h32:32∈S:=(hg.2.2 32 (by decide) (by decide)).resolve_right h33
  have h31:31∉S:=hleft 31 (by decide) h32
  have h30:30∈S:=(hg.2.2 30 (by decide) (by decide)).resolve_right h31
  have h29:29∉S:=hleft 29 (by decide) h30
  have h28:28∈S:=(hg.2.2 28 (by decide) (by decide)).resolve_right h29
  have hfix:∀ n∈c1268Fix,c1268Choice S n=n+1:=by
    intro n hn
    simp [c1268Fix] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [c1268Choice,h28,h30,h32,h34,h50,h56]
  have hr:c1268G∣∑ n∈c1268P,(c1268W (c1268Choice S n)-c1268W (n+1)):=by
    apply Finset.dvd_sum
    intro n hn
    by_cases hf:n∈c1268Fix
    · rw [hfix n hf,sub_self];exact dvd_zero _
    · have h:∀ n∈c1268P,n∉c1268Fix→c1268G∣c1268W n-c1268W (n+1):=by decide +kernel
      rcases c1268_choice_range S n with h1|h1
      · rw [h1];exact h n hn hf
      · rw [h1,sub_self];exact dvd_zero _
  rw [Finset.sum_sub_distrib] at hr
  have hfinal:(∑ n∈c1268P,c1268W (c1268Choice S n))-(∑ n∈c1268P,c1268W (n+1))=(c1268D:ℤ)-c1268B:=by
    rw [heq,hs] at hdec
    linarith [c1268_baseline]
  rw [hfinal] at hr
  norm_num [c1268D,c1268B,c1268G] at hr

theorem c1268_residue_menu (S:Finset ℕ) (hS:S⊆Finset.Icc 12 68)
    (hs:c1268Num S=c1268D):
    S∩c1268Row=∅∨S∩c1268Row=c1268Row3∨S∩c1268Row=c1268Row4:=by
  let R:=S∩c1268Row
  have hR:R⊆c1268Row:=Finset.inter_subset_right
  have hother:∀ n∈Finset.Icc 12 68,n∉c1268Row→(13:ℤ)∣c1268W n:=by decide +kernel
  have hd:Disjoint R (S\R):=Finset.disjoint_sdiff
  have hRS:R⊆S:=Finset.inter_subset_left
  have hsum:c1268Num S=c1268Num R+∑ n∈S\R,c1268W n:=by
    conv_lhs=>rw [←Finset.union_sdiff_of_subset hRS]
    unfold c1268Num;rw [Finset.sum_union hd]
  have hdiv:(13:ℤ)∣∑ n∈S\R,c1268W n:=by
    apply Finset.dvd_sum
    intro n hn
    have hh:=Finset.mem_sdiff.mp hn
    exact hother n (hS hh.1) (fun h=>hh.2 (Finset.mem_inter.mpr ⟨hh.1,h⟩))
  have hD:(13:ℤ)∣(c1268D:ℤ):=by decide
  have hr:(13:ℤ)∣c1268Num R:=by
    have h:=dvd_sub hD hdiv
    have he:c1268Num R=(c1268D:ℤ)-∑ n∈S\R,c1268W n:=by linarith
    rwa [←he] at h
  have hmenu:∀ T∈c1268Row.powerset,(13:ℤ)∣c1268Num T→T=∅∨T=c1268Row3∨T=c1268Row4:=by decide +kernel
  exact hmenu R (Finset.mem_powerset.mpr hR) hr
theorem c1268_phase_anchors (S R A:Finset ℕ) (hg:gapSafe S 12 68)
    (hH:∀ n∈c1268H,n∉S) (hr:S∩c1268Row=R)
    (hclass:∀ n∈A,n=12∨n=68∨n∈R∨(n+1∈c1268H∨n+1∈c1268Row\R)∨
       (n-1∈c1268H∨n-1∈c1268Row\R))
    (hb:∀ n∈A,12≤n∧n≤68):A⊆S:=by
  have hO(n:ℕ)(hn:n∈c1268H∨n∈c1268Row\R):n∉S:=by
    intro hh
    rcases hn with h|h
    · exact hH _ h hh
    · have hi:=Finset.mem_sdiff.mp h
      have hr':n∈S∩c1268Row:=Finset.mem_inter.mpr ⟨hh,hi.1⟩
      rw [hr] at hr';exact hi.2 hr'
  intro n hn
  have hh:=hb n hn
  rcases hclass n hn with rfl|rfl|h|h|h
  · exact hg.1
  · exact hg.2.1
  · rw [←hr] at h;exact (Finset.mem_inter.mp h).1
  · have hlt:n<68:=by
      rcases h with h|h
      · have hx:∀ p∈c1268H,p<68:=by decide
        have :=hx _ h;omega
      · have hx:∀ p∈c1268Row,p<68:=by decide
        have :=hx _ (Finset.mem_sdiff.mp h).1;omega
    exact (hg.2.2 n hh.1 hlt).resolve_right (hO _ h)
  · have hlt:12<n:=by
      rcases h with h|h
      · have hx:∀ p∈c1268H,12<p:=by decide
        have :=hx _ h;omega
      · have hx:∀ p∈c1268Row,12<p:=by decide
        have :=hx _ (Finset.mem_sdiff.mp h).1;omega
    have he:=hg.2.2 (n-1) (by omega) (by omega)
    rw [show n-1+1=n by omega] at he
    exact he.resolve_left (hO _ h)

theorem c1268_exclusion (S:Finset ℕ) (hS:S⊆Finset.Icc 12 68)
    (hg:gapSafe S 12 68) (hH:∀ n∈c1268H,n∉S) (hs:c1268Num S=c1268D):False:=by
  have h52:52∈S:=(hg.2.2 52 (by decide) (by decide)).resolve_right (hH 53 (by decide))
  rcases c1268_residue_menu S hS hs with h|h|h
  · have hh:52∈S∩c1268Row:=Finset.mem_inter.mpr ⟨h52,by decide⟩
    rw [h] at hh;simp at hh
  · have ha:=c1268_phase_anchors S c1268Row3 c1268A3 hg hH h (by decide +kernel) (by decide)
    apply c1268_phase3 S ha _ hs
    intro n hn
    have hclass:∀ n∈Finset.Icc 12 68,n∈c1268A3∪c1268F3∨n∈c1268H∨n∈c1268Row\c1268Row3:=by decide +kernel
    rcases hclass n (hS hn) with hm|hm|hm
    · exact hm
    · exact False.elim (hH _ hm hn)
    · have hr':n∈S∩c1268Row:=Finset.mem_inter.mpr ⟨hn,(Finset.mem_sdiff.mp hm).1⟩
      rw [h] at hr';exact False.elim ((Finset.mem_sdiff.mp hm).2 hr')
  · exact c1268_phase4 S hS hg (c1268_phase_anchors S c1268Row4 c1268A4 hg hH h (by decide +kernel) (by decide)) hs
theorem c1268_actual_exclusion (S:Finset ℕ) (hS:S⊆Finset.Icc 12 68)
    (hg:gapSafe S 12 68) (hm:gridMass S=1):False:=by
  have hA:∀ n∈S,0<n∧n≤68:=by
    intro n hn;have :=Finset.mem_Icc.mp (hS hn);omega
  have hden:(gridMass S).den∣1:=by rw [hm];decide
  have hO:∀ p∈c1268H,p∉S:=by
    intro p hp h
    have hh:∀ p∈c1268H,p.Prime∧35≤p:=by decide +kernel
    obtain ⟨hprime,hp35⟩:=hh p hp
    have hocc:=actual_positive_occupancy_lower S 68 p 1 1 1 hprime (by decide) hA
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
  have hclear:(∑ n∈S,c1268D/n)=c1268D:=by
    have he:(∑ n∈S,((c1268D/n:ℕ):ℚ))=(c1268D:ℚ)*gridMass S:=by
      unfold gridMass
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hd:n∣c1268D:=by
        have hd':∀ n∈Finset.Icc 12 68,n∣c1268D:=by decide +kernel
        exact hd' n (hS hn)
      have hmul:((c1268D/n:ℕ):ℚ)*n=c1268D:=by exact_mod_cast Nat.div_mul_cancel hd
      have hn0:(n:ℚ)≠0:=by exact_mod_cast (hA n hn).1.ne'
      field_simp
      linarith
    rw [hm,mul_one,←Nat.cast_sum] at he
    exact_mod_cast he
  exact c1268_exclusion S hS hg hO (by unfold c1268Num c1268W;rw [←Nat.cast_sum,hclear])
#print axioms c1268_actual_exclusion
#print axioms c1268_exclusion
end Erdos287
