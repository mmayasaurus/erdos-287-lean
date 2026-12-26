import JointSweepState
import JointSievedIntegerBudget
open scoped BigOperators
namespace Erdos287

/-- One actual step of the maximal physical-power induction.
All hypotheses here are explicit and hold for the chosen scale
cutoff of the joint theorem. -/
theorem joint_sieved_sweep_step (P I F:Finset ℕ) (h k:ℕ→ℕ) (a M K A:ℕ)
    (hI:I=Finset.Icc a M) (ha:0<a) (hwide:2*a<M)
    (hP:∀ p∈P,p.Prime ∧ 1≤h p ∧ h p≤Nat.log p M ∧ M≤K*p^h p ∧
      ∀ j<h p,K*p^j<M)
    (hA:∀ p∈P,4*p*P.card≤A)
    (hK:(64*A*P.card)^2≤K) (hKexp:16*A*2^P.card≤K)
    (hMK:16*P.card*K*A≤M)
    (hF:F⊆highCarrierSupport I P (fun p=>p^h p))
    (hstate:jointSweepState P I F h a M k)
    (p:ℕ) (hpP:p∈P) (hk0:0<k p)
    (hmax:∀ q∈P,0<k q→q^k q≤p^k p) :
    jointSweepState P I F h a M (Function.update k p (k p-1)) := by
  classical
  obtain ⟨hk,hord,G,f,hGI,hFG,hsep,haFG,hMFG,hGf,hinj,hpass⟩:=hstate
  let k':=Function.update k p (k p-1)
  let d:=p^k p
  let C:=∏ q∈P.erase p,q
  let C0:=∏ q∈P,q
  let D:=Nat.lcmUpto M
  let N:ℤ:=((∑ n∈I\(F∪G),D/n:ℕ):ℤ)
  let Q:=fun q=>q^h q
  have hp:Nat.Prime p:=(hP p hpP).1
  have hpJ:k p≤Nat.log p M:=(hk p hpP).le.trans (hP p hpP).2.2.1
  have hd:0<d:=pow_pos hp.pos _
  have hdM:d≤M:=(Nat.pow_le_pow_right hp.pos hpJ).trans (Nat.pow_log_le_self p (show M≠0 by omega))
  have hKp:K*d<M:=(hP p hpP).2.2.2.2 (k p) (hk p hpP)
  have hPne:0<P.card:=Finset.card_pos.mpr ⟨p,hpP⟩
  have hC0:0<C0:=Finset.prod_pos (fun q hq=>(hP q hq).1.pos)
  obtain ⟨hC,hpc,hCs,hCdiv⟩:=watched_product_split P p hpP (fun q hq=>(hP q hq).1)
  change 0<C at hC
  change p.Coprime C at hpc
  change p*C=C0 at hCs
  have hlog:Real.logb 2 ((M:ℝ)/d)≤Real.sqrt ((M:ℝ)/d):=by
    apply logb_two_le_sqrt_large
    have h16:16≤K:=by
      have hA0:0<A:=by have hh:=hA p hpP; nlinarith [hp.pos]
      have hh:64≤64*A*P.card:=by nlinarith
      have h16:16≤(64*A*P.card)^2:=by nlinarith
      exact h16.trans hK
    apply (le_div_iff₀ (by positivity : (0:ℝ)<d)).mpr
    exact_mod_cast (Nat.mul_le_mul_right d h16).trans hKp.le
  have hxK:(K:ℝ)<(M:ℝ)/d:=(lt_div_iff₀ (by positivity : (0:ℝ)<d)).mpr (by exact_mod_cast hKp)
  have hgcount:G.card≤P.card*(Nat.log 2 (M/d)+1):=by
    apply assigned_processed_budget G P h k f M d hd (fun q hq=>(hP q hq).1.one_lt)
    · intro q hq j hj hhi
      refine ⟨(hord q hq j hj hhi p hpP (k p) hk0 le_rfl).le,?_⟩
      exact (Nat.pow_le_pow_right (hP q hq).1.pos (hhi.le.trans (hP q hq).2.2.1)).trans
        (Nat.pow_log_le_self q (show M≠0 by omega))
    · exact fun n hn=>(hGf n hn).1
    · exact hinj
  have hgcount':(G.card:ℝ)≤(P.card:ℝ)*(1+Real.logb 2 ((M:ℝ)/d)):=by
    have h1:(G.card:ℝ)≤P.card*((Nat.log 2 (M/d):ℝ)+1):=by exact_mod_cast hgcount
    have h2:=nat_log_height_le_real M d hd hdM
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hA0:0<A:=by have hh:=hA p hpP; nlinarith [hp.pos]
  have hcarderase:(P.erase p).card+1≤P.card:=by rw [Finset.card_erase_of_mem hpP];omega
  obtain ⟨B,X,hB,hBwide,hBcard,hBbudget⟩:=joint_sieved_integer_budget M a d A P.card K p hd hA0 hPne hwide hp.pos (hA p hpP) hK hKexp hMK hxK hlog
    (P.erase p) Q hcarderase (fun q hq=>⟨pow_pos (hP q (Finset.mem_erase.mp hq).2).1.pos _,(hP q (Finset.mem_erase.mp hq).2).2.2.2.1⟩)
    G.card hgcount'
  have hQ:∀ q∈P.erase p,0<Q q ∧ d.Coprime (Q q):=by
    intro q hq
    obtain ⟨hne,hqP⟩:=Finset.mem_erase.mp hq
    refine ⟨pow_pos (hP q hqP).1.pos _,?_⟩
    exact (((Nat.coprime_primes hp (hP q hqP).1).mpr hne.symm).pow_left _).pow_right _
  have hF':∀ n∈F,d∣n ∨ ∃ q∈P.erase p,Q q∣n:=by
    intro n hn
    obtain ⟨q,hq,hnq⟩:=Finset.mem_biUnion.mp (hF hn)
    have hdiv:Q q∣n:=(Finset.mem_filter.mp hnq).2
    by_cases he:q=p
    · subst q
      exact Or.inl (dvd_trans (pow_dvd_pow p (hk p hpP).le) hdiv)
    · exact Or.inr ⟨q,Finset.mem_erase.mpr ⟨he,hq⟩,hdiv⟩
  have hN:(p:ℤ)^(Nat.log p M-k p)∣N:=by
    dsimp [N]
    exact_mod_cast hpass p hpP
  have hwide':a+p^k p*p*X<M:=hBwide
  obtain ⟨hk',hord'⟩:=processed_layer_order_step P h k (fun q hq=>(hP q hq).1) hk hord p hpP hk0 hmax
  refine ⟨hk',hord',?_⟩
  rcases joint_actual_sieved_digit_step a M p (k p) C B X hp hk0 hpJ hC hpc hwide' hB F G (P.erase p) Q (fun q hq=>⟨(hP q (Finset.mem_erase.mp hq).2).1,(Finset.mem_erase.mp hq).1⟩) rfl hBbudget hQ hF' hBcard N hN with hdone|hnew
  · refine ⟨G,f,hGI,hFG,hsep,haFG,hMFG,?_,hinj,?_⟩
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
  · obtain ⟨n,hnl,hnM,hnd,hval,hnC,hnPrev,hnu,hclear⟩:=hnew
    have hn0:0<n:=by omega
    have hwatch:exactWatchedLayer P n p (k p):=by
      refine ⟨hpP,hk0,hval,?_⟩
      intro q hq hne hdiv
      have hqc:n.Coprime q:=hnC.coprime_dvd_right (hCdiv q hq hne)
      exact ((hP q hq).1.coprime_iff_not_dvd.mp hqc.symm) hdiv
    have hnF:n∉F:=fun hn=>exact_layer_not_high P h I n p (k p)
      (fun q hq=>⟨(hP q hq).1,(hP q hq).2.1⟩) hn0 hwatch (hk p hpP) (hF hn)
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
    refine ⟨G',f',hG'I,hFG',hsep',haFG',hMFG',hnewmap,hinj',?_⟩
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
      have hqc:n.Coprime q:=hnC.coprime_dvd_right (hCdiv q hq he)
      have hw:=coprime_weight_full_precision M q n (hP q hq).1 ⟨hn0,hnM.le⟩ hqc
      have hw':q^(Nat.log q M-k q)∣D/n:=dvd_trans (pow_dvd_pow q (by omega)) hw
      have hh:(q:ℤ)^(Nat.log q M-k q)∣((∑ m∈I\(F∪G'),D/m:ℕ):ℤ):=by
        rw [hsum]
        apply dvd_sub
        dsimp [N]
        exact_mod_cast hpass q hq
        exact_mod_cast hw'
      exact_mod_cast hh
#print axioms joint_sieved_sweep_step
end Erdos287
