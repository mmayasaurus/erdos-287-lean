import HighRowCertificateAssembly
open Filter
open scoped BigOperators
namespace Erdos287

/-- All active rows fit the partition budget, including proper
power carriers, without assuming a preexisting block classification. -/
theorem uniform_high_path (Q:ℕ) (hQ:0<Q) :
    ∃ B0:ℕ,∀ M B:ℕ,0<M→B=Nat.log 2 M→B0≤B→
      ∀ (A A':Finset ℕ) (a:ℕ) (R T S P:Finset ℕ) (e k:ℕ→ℕ) (z:ℚ),
      R=T∪S∪P→
      (∀ p∈R,p.Prime ∧ 0<k p ∧ k p≤e p ∧
        (Nat.lcmUpto M).factorization p=e p ∧ M<(p^(e p-k p+1))*(p^(e p-k p+1)))→
      (∀ p∈T,p.Prime ∧ p≤M ∧ M<p*p ∧ 2^(B/(48*Q+2))≤M/p ∧ k p=1)→
      (∀ p∈S,p.Prime ∧ p≤M ∧ M<p*p ∧ M/p<2^(B/(48*Q+2)) ∧ k p=1)→
      (∀ p∈P,2≤e p-k p+1 ∧ p^(e p-k p+1)≤M ∧ M^11<(p^(e p-k p+1))^20)→
      gapSafe A a M→gapSafe A' a M→A⊆Finset.Icc a M→A'⊆Finset.Icc a M→0<a→
      (∀ p∈R,(∑ n∈A',Nat.lcmUpto M/n)≡(∑ n∈A,Nat.lcmUpto M/n) [MOD p^(k p)])→
      (∑ n∈A,(1:ℚ)/n)≤z→z≤(∑ n∈A',(1:ℚ)/n)→
      ∃ V⊆Finset.Icc a M,gapSafe V a M ∧
        (∀ p∈R,(∑ n∈V,Nat.lcmUpto M/n)≡(∑ n∈A,Nat.lcmUpto M/n) [MOD p^(k p)]) ∧
        |(∑ n∈V,(1:ℚ)/n)-z|≤((4*M+Q:ℕ):ℚ)/(Q*a) := by
  classical
  let t:=48*Q+2
  have ht:0<t:=by dsimp [t]; omega
  obtain ⟨B1,hB1⟩ := actual_peeled_sparsity Q hQ
  obtain ⟨K0,hK0⟩ := eventually_atTop.mp (eventual_actual_row_class_budget t Q ht)
  refine ⟨max B1 (t*K0),?_⟩
  intro M B hM hB hB0 A A' a R T S P e k z hRsplit hR hT hS hP hA hA' hAI hA'I ha hpass hlo hhi
  let carrier:=fun p=>p^(e p-k p+1)
  let C:=P.image carrier
  have hTR:T⊆R:=by rw [hRsplit]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hSR:S⊆R:=by rw [hRsplit]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hPR:P⊆R:=by rw [hRsplit]; exact Finset.subset_union_right
  have hAP : ∀ n∈A,0<n ∧ n≤M := fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp (hAI hn)).1,(Finset.mem_Icc.mp (hAI hn)).2⟩
  have hBP : ∀ n∈A',0<n ∧ n≤M := fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp (hA'I hn)).1,(Finset.mem_Icc.mp (hA'I hn)).2⟩
  have hC : ∀ d∈C,∃ p e:ℕ,2≤p ∧ 2≤e ∧ d=p^e ∧ d≤M := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    exact ⟨p,e p-k p+1,(hR p (hPR hp)).1.two_le,(hP p hp).1,rfl,(hP p hp).2.1⟩
  have hCpow : ∀ d∈C,M^11<d^20 := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    exact (hP p hp).2.2
  obtain ⟨J,N,hJN,hbudget⟩ := hB1 M B hM hB ((le_max_left _ _).trans hB0)
    T S C (fun p=>ordinaryRowCofactors (A'\A) p) (fun p=>ordinaryRowCofactors (A\A') p)
    (fun p hp=>⟨(hT p hp).1,(hT p hp).2.1,(hT p hp).2.2.1,(hT p hp).2.2.2.1⟩)
    (fun p hp=>⟨(hS p hp).1,(hS p hp).2.1,(hS p hp).2.2.2.1⟩)
    hC hCpow
    (fun p hp=>ordinary_row_cofactor_bounds (A'\A) M p (hT p hp).1 (hT p hp).2.2.1 (fun n hn=>hBP n (Finset.mem_sdiff.mp hn).1))
    (fun p hp=>ordinary_row_cofactor_bounds (A\A') M p (hT p hp).1 (hT p hp).2.2.1 (fun n hn=>hAP n (Finset.mem_sdiff.mp hn).1))
    (by
      intro p hp
      letI : Fact p.Prime:=⟨(hT p hp).1⟩
      have he := hpass p (hTR hp)
      rw [(hT p hp).2.2.2.2,pow_one] at he
      exact ordinary_row_signed_transfer A A' M p p (hT p hp).2.1 (hT p hp).2.2.1 (dvd_refl p) hAP hBP he.symm)
  let E:= (T.biUnion (fun p=>(J p∪N p).image (fun j=>p*j))) ∪
        (S.biUnion (fun p=>(Finset.Icc 1 (M/p)).image (fun j=>p*j))) ∪
        (C.biUnion (fun p=>(Finset.Icc 1 (M/p)).image (fun j=>p*j)))
  have hE : Q*E.card≤4*M := by exact_mod_cast hbudget E Finset.Subset.rfl
  have hK : K0≤B/t := (Nat.le_div_iff_mul_le ht).2 (by
    have hh := (le_max_right B1 (t*K0)).trans hB0
    simpa [Nat.mul_comm] using hh)
  have hBt : B<t*(B/t+1) := by
    have h := Nat.div_add_mod B t
    have hr := Nat.mod_lt B ht
    nlinarith
  have hMhi : M<2^(B+1) := by rw [hB]; exact Nat.lt_pow_succ_log_self (by decide) M
  let U:=insert none (R.image some)
  let G:=fun i=>ZMod (highSupportMod R k i)
  let w:=highSupportWeight M R k
  let sites:=highSupportSites A A' M R k
  have hcert : ∀ i∈U,Nonempty (LocalRowCertificate A A' (sites i) E (fun n=>w n i) M Q) := by
    intro i hi
    cases i with
    | none =>
      exact ⟨inactive_row_certificate A A' _ E _ M Q (by intro n hn; exact (ZMod.natCast_eq_zero_iff _ _).mpr (by simp [w,highSupportWeight,highSupportMod]))⟩
    | some p =>
      have hp:p∈R := by simpa [U] using hi
      by_cases hpT:p∈T
      · have htp := hT p hpT
        have hjn := hJN p hpT
        obtain ⟨F,hF,hd,hcl⟩ := hK0 (B/t) hK M B p hMhi hBt htp.1 htp.2.1 htp.2.2.1 htp.2.2.2.1 A A' hAP hBP
          (J p) (N p) hjn.1 hjn.2.1 hjn.2.2.1 hjn.2.2.2.1 hjn.2.2.2.2
        have hsites := ordinary_support_eq A A' M R k p htp.1 htp.2.1 htp.2.2.1 htp.2.2.2.2 hAP hBP
        apply row_certificate_of_classification A A' _ E _ M Q F (hF.trans hsites.symm) hd
        intro H hH
        obtain ⟨hz,hcl'⟩ := hcl H hH
        refine ⟨?_,?_⟩
        · have hm:highSupportMod R k (some p)=p := by simp [highSupportMod,hp,htp.2.2.2.2]
          unfold w highSupportWeight
          rw [show highSupportMod R k (some p)=p from hm]
          exact hz
        · rcases hcl' with hc|hc
          · left
            intro n hn
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,hpT,hc hn⟩))
          · exact Or.inr hc
      · have hz := actual_high_cell_neutral A A' M R k p hp (hpass p hp)
        refine ⟨whole_row_certificate A A' _ E _ M Q hz ?_⟩
        have hcases:p∈S ∨ p∈P := by
          rw [hRsplit] at hp
          rcases Finset.mem_union.mp hp with h|h
          · exact Or.inl ((Finset.mem_union.mp h).resolve_left hpT)
          · exact Or.inr h
        rcases hcases with hS'|hP'
        · intro n hn
          have hs := hS p hS'
          have he := ordinary_support_eq A A' M R k p hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.2 hAP hBP
          change n∈highSupportSites A A' M R k (some p) at hn
          rw [he] at hn
          obtain ⟨hn,⟨j,rfl⟩⟩ := Finset.mem_filter.mp hn
          have hn' := (Finset.mem_union.mp hn).elim (fun h=>hAP _ (Finset.mem_sdiff.mp h).1) (fun h=>hBP _ (Finset.mem_sdiff.mp h).1)
          have hj0:0<j := by
            by_contra! h; have : j=0:=by omega
            simp [this] at hn'
          have hj : j∈Finset.Icc 1 (M/p) := Finset.mem_Icc.mpr ⟨hj0,(Nat.le_div_iff_mul_le hs.1.pos).2 (by simpa [Nat.mul_comm] using hn'.2)⟩
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hS',Finset.mem_image.mpr ⟨j,hj,rfl⟩⟩))
        · intro n hn
          have hp' := hR p hp
          have hh := high_cell_subset_multiples A A' M R e k p hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2.1 hAP hBP hn
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨carrier p,Finset.mem_image.mpr ⟨p,hP',rfl⟩,hh⟩)
  let cert : ∀ i, i∈U→LocalRowCertificate A A' (sites i) E (fun n=>w n i) M Q :=
    fun i hi=>Classical.choice (hcert i hi)
  let F : Option ℕ→Finset (Finset ℕ) := fun i=>if h:i∈U then (cert i h).blocks else ∅
  have hF : ∀ i (hi:i∈U),F i=(cert i hi).blocks := by intro i hi; dsimp only [F]; rw [dif_pos hi]
  apply actual_high_path_transfer A A' E a M Q R e k F z hR hA hA' hAI hA'I ha hQ _ _ _ hE _ _ hlo hhi
  · intro i hi; rw [hF i hi]; exact (cert i hi).cover
  · intro i hi; rw [hF i hi]; exact (cert i hi).disjoint
  · intro i hi; rw [hF i hi]; exact (cert i hi).neutral
  · intro i hi; rw [hF i hi]; exact (cert i hi).mixed
  · intro i hi; rw [hF i hi]; exact (cert i hi).budget
#print axioms uniform_high_path
end Erdos287
