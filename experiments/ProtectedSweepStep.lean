import ProtectedSweepState
import JointSievedIntegerBudget
open scoped BigOperators
namespace Erdos287

/-- One actual step of the maximal physical-power induction.
All hypotheses here are explicit and hold for the chosen scale
cutoff of the joint theorem. -/
theorem protected_sweep_step (P I F R:Finset ℕ) (h k:ℕ→ℕ) (a M:ℕ) (Pool:ℕ→ℕ→ℕ→Finset ℕ)
    (hI:I=Finset.Icc a M) (ha:0<a) (hwide:2*a<M)
    (hP:∀ p∈P,p.Prime ∧ 1≤h p ∧ h p≤Nat.log p M)
    (hFR:Disjoint F R)
    (hpool:∀ p∈P,∀ (j:ℕ), (0 < j) → (j < h p) →∀ (r:ℕ), (0 < r) → (r < p) →
        2*(∑ p∈P,(h p-1))<(Pool p j r).card ∧
        ∀ n∈Pool p j r,a<n ∧ n<M ∧ n∈R ∧ n-1∉F ∧ n+1∉F ∧
          (∀ q∈P,q≠p→¬q∣n) ∧ ∃ c:ℕ,n=p^j*c ∧ c%p=r)
    (hstate:protectedSweepState P I F R h a M k)
    (p:ℕ) (hpP:p∈P) (hk0:0<k p)
    (hmax:∀ q∈P,0<k q→q^k q≤p^k p) :
    protectedSweepState P I F R h a M (Function.update k p (k p-1)) := by
  classical
  obtain ⟨hk,hord,G,f,hGI,hGR,hFG,hsep,haFG,hMFG,hGf,hinj,hpass⟩:=hstate
  let k':=Function.update k p (k p-1)
  let D:=Nat.lcmUpto M
  let N:ℤ:=((∑ n∈I\(F∪G),D/n:ℕ):ℤ)
  have hp:Nat.Prime p:=(hP p hpP).1
  have hpJ:k p≤Nat.log p M:=(hk p hpP).le.trans (hP p hpP).2.2
  have hGcard:G.card≤∑ p∈P,(h p-1):=by
    have hsub:G.image f⊆processedLayerSet P h k:=by
      intro n hn
      obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hn
      exact (hGf m hm).1
    have hc:=Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj,processed_layer_card_eq] at hc
    apply hc.trans
    apply Finset.sum_le_sum
    intro q hq
    rw [Nat.card_Ioo]
    omega
  have hpool':∀ (r:ℕ), (0 < r) → (r < p) →2*G.card<(Pool p (k p) r).card ∧
      ∀ n∈Pool p (k p) r,0<n ∧ n≤M ∧ n∈R ∧ n-1∉F ∧ n+1∉F ∧
        ∃ c:ℕ,n=p^k p*c ∧ c%p=r := by
    intro r hr0 hrp
    obtain ⟨hc,hs⟩:=hpool p hpP (k p) hk0 (hk p hpP) r hr0 hrp
    exact ⟨(Nat.mul_le_mul_left 2 hGcard).trans_lt hc,fun n hn=>by
      obtain ⟨hl,hu,hnR,hnF1,hnF2,_,hres⟩:=hs n hn
      exact ⟨by omega,hu.le,hnR,hnF1,hnF2,hres⟩⟩
  have hN:(p:ℤ)^(Nat.log p M-k p)∣N:=by
    dsimp [N]
    exact_mod_cast hpass p hpP
  obtain ⟨hk',hord'⟩:=processed_layer_order_step P h k (fun q hq=>(hP q hq).1) hk hord p hpP hk0 hmax
  refine ⟨hk',hord',?_⟩
  rcases protected_prime_digit_step M p (k p) hp hk0 hpJ F G R (Pool p (k p)) N hpool' hN with hdone|hnew
  · refine ⟨G,f,hGI,hGR,hFG,hsep,haFG,hMFG,?_,hinj,?_⟩
    · intro n hn
      obtain ⟨hm,hval⟩:=hGf n hn
      obtain ⟨hq,hl,hu⟩:= (processed_layer_mem P h k (f n).1 (f n).2).mp hm
      have hkle:k' (f n).1≤k (f n).1:=by
        by_cases he:(f n).1=p
        · simp [k',he]
        · simp [k',Function.update_of_ne he]
      exact ⟨(processed_layer_mem P h k' _ _).mpr ⟨hq,hkle.trans_lt hl,hu⟩,hval⟩
    · intro q hq
      change q^(Nat.log q M-k' q)∣∑ n∈I\(F∪G),Nat.lcmUpto M/n
      by_cases he:q=p
      · subst q
        have he:k' p=k p-1:=Function.update_self _ _ _
        rw [he,show Nat.log p M-(k p-1)=Nat.log p M-k p+1 by omega]
        dsimp [N] at hdone
        exact_mod_cast hdone
      · have he':k' q=k q:=Function.update_of_ne he _ _
        rw [he']
        exact hpass q hq
  · obtain ⟨n,hnR,hn0,hnM0,hval,hnPrev,hnu,hclear,z,hz0,hzlt,hnPool⟩:=hnew
    obtain ⟨hnl,hnM,_,_,_,hnOther,_⟩:=(hpool p hpP (k p) hk0 (hk p hpP) z hz0 hzlt).2 n hnPool
    have hwatch:exactWatchedLayer P n p (k p):=by
      exact ⟨hpP,hk0,hval,hnOther⟩
    have hnF:n∉F:=fun hn=>Finset.disjoint_left.mp hFR hn hnR
    have hnG:n∉G:=by
      intro hn
      obtain ⟨hm,hv⟩:=hGf n hn
      obtain ⟨hq,hlo,hhi⟩:=(processed_layer_mem P h k (f n).1 (f n).2).mp hm
      obtain ⟨he,hj⟩:=exact_layer_unique P n p (k p) (f n).1 (f n).2 (fun q hq=>(hP q hq).1) hn0 hwatch hv
      rw [←he,←hj] at hlo
      omega
    let G':=insert n G
    let f':=Function.update f n (p,k p)
    have hnI:n∈I:=by rw [hI];exact Finset.mem_Icc.mpr ⟨hnl.le,hnM.le⟩
    have hG'I:G'⊆I:=Finset.insert_subset_iff.mpr ⟨hnI,hGI⟩
    have hFG':Disjoint F G':=by
      apply Finset.disjoint_left.mpr
      intro m hm hmG
      rcases Finset.mem_insert.mp hmG with rfl|hmG
      · exact hnF hm
      · exact Finset.disjoint_left.mp hFG hm hmG
    have heq:F∪G'=insert n (F∪G):=by ext m;simp [G'] <;> tauto
    have hsep':separatedHoles (F∪G'):=by
      rw [heq]
      intro m hm hm'
      rcases Finset.mem_insert.mp hm with rfl|hm
      · rcases Finset.mem_insert.mp hm' with he|he
        · omega
        · exact hnu he
      · rcases Finset.mem_insert.mp hm' with he|he
        · have hh:m=n-1:=by omega
          exact hnPrev (hh ▸ hm)
        · exact hsep m hm he
    have haFG':a∉F∪G':=by rw [heq];simp [haFG,show a≠n by omega]
    have hMFG':M∉F∪G':=by rw [heq];simp [hMFG,show M≠n by omega]
    have hmnew:(p,k p)∈processedLayerSet P h k':=by
      apply (processed_layer_mem P h k' _ _).mpr
      refine ⟨hpP,?_,hk p hpP⟩
      have he:k' p=k p-1:=Function.update_self _ _ _
      omega
    have hf'old:∀ m∈G,f' m=f m:=fun m hm=>Function.update_of_ne (show m≠n from fun he=>hnG (he ▸ hm)) _ _
    have hnewmap:∀ m∈G',f' m∈processedLayerSet P h k' ∧ exactWatchedLayer P m (f' m).1 (f' m).2:=by
      intro m hm
      rcases Finset.mem_insert.mp hm with rfl|hm
      · have he:f' m=(p,k p):=Function.update_self _ _ _
        rw [he]
        exact ⟨hmnew,hwatch⟩
      · rw [hf'old m hm]
        obtain ⟨hm0,hm1⟩:=hGf m hm
        obtain ⟨hq,hl,hu⟩:=(processed_layer_mem P h k _ _).mp hm0
        have hkle:k' (f m).1≤k (f m).1:=by
          by_cases he:(f m).1=p
          · simp [k',he]
          · simp [k',Function.update_of_ne he]
        exact ⟨(processed_layer_mem P h k' _ _).mpr ⟨hq,hkle.trans_lt hl,hu⟩,hm1⟩
    have hinj':Set.InjOn f' G':=by
      intro m hm l hl he
      change m∈insert n G at hm
      change l∈insert n G at hl
      have hfnew:f' n=(p,k p):=Function.update_self _ _ _
      rcases Finset.mem_insert.mp hm with hmn|hm
      · rcases Finset.mem_insert.mp hl with hln|hl
        · exact hmn.trans hln.symm
        · rw [hmn,hfnew,hf'old l hl] at he
          have ⟨hq,hlo,hhi⟩:=(processed_layer_mem P h k _ _).mp (hGf l hl).1
          rw [←he] at hlo
          exact False.elim ((Nat.lt_irrefl _) hlo)
      · rcases Finset.mem_insert.mp hl with hln|hl
        · rw [hln,hfnew,hf'old m hm] at he
          have ⟨hq,hlo,hhi⟩:=(processed_layer_mem P h k _ _).mp (hGf m hm).1
          rw [he] at hlo
          exact False.elim ((Nat.lt_irrefl _) hlo)
        · rw [hf'old m hm,hf'old l hl] at he
          exact hinj hm hl he
    refine ⟨G',f',hG'I,Finset.insert_subset_iff.mpr ⟨hnR,hGR⟩,hFG',hsep',haFG',hMFG',hnewmap,hinj',?_⟩
    have hnOld:n∈I\(F∪G):=Finset.mem_sdiff.mpr ⟨hnI,by simp [hnF,hnG]⟩
    have hmask:I\(F∪G')=(I\(F∪G)).erase n:=by rw [heq];ext m;simp;tauto
    have hsum:((∑ m∈I\(F∪G'),D/m:ℕ):ℤ)=N-((D/n:ℕ):ℤ):=by
      rw [hmask]
      have hs:=Finset.sum_erase_add (I\(F∪G)) (fun m=>D/m) hnOld
      have hs':=((congrArg (fun n:ℕ=>(n:ℤ)) hs))
      rw [Nat.cast_add] at hs'
      change ((∑ m∈(I\(F∪G)).erase n,D/m:ℕ):ℤ)=((∑ m∈I\(F∪G),D/m:ℕ):ℤ)-((D/n:ℕ):ℤ)
      linarith
    intro q hq
    change q^(Nat.log q M-k' q)∣∑ n∈I\(F∪G'),Nat.lcmUpto M/n
    by_cases he:q=p
    · subst q
      have he':k' p=k p-1:=Function.update_self _ _ _
      rw [he',show Nat.log p M-(k p-1)=Nat.log p M-k p+1 by omega]
      have hh:(p:ℤ)^(Nat.log p M-k p+1)∣((∑ m∈I\(F∪G'),D/m:ℕ):ℤ):=by
        rw [hsum]
        exact hclear
      exact_mod_cast hh
    · have he':k' q=k q:=Function.update_of_ne he _ _
      rw [he']
      have hqc:n.Coprime q:=((hP q hq).1.coprime_iff_not_dvd.mpr (hnOther q hq he)).symm
      have hw:=coprime_weight_full_precision M q n (hP q hq).1 ⟨hn0,hnM.le⟩ hqc
      have hw':q^(Nat.log q M-k q)∣D/n:=dvd_trans (pow_dvd_pow q (by omega)) hw
      have hh:(q:ℤ)^(Nat.log q M-k q)∣((∑ m∈I\(F∪G'),D/m:ℕ):ℤ):=by
        rw [hsum]
        apply dvd_sub
        dsimp [N]
        exact_mod_cast hpass q hq
        exact_mod_cast hw'
      exact_mod_cast hh
#print axioms protected_sweep_step
end Erdos287
