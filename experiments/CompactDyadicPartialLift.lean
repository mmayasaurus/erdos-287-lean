import CompactDyadicTrim
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- One genuine carrier for each untrimmed valuation suffices. The
higher missing digits were already removed by the trim, and the
normalized quotient by 2^R has exactly e-R remaining digits. -/
theorem dyadic_partial_lift (B e R:ℕ) (hB:2^e≤B) (hB':B<2^(e+1)) (he:0<e) (hR:R≤e)
    (d:ℕ→ℕ)
    (hd:∀ j,0<j→j≤e-R→2≤d j∧d j≤B∧(d j).factorization 2=j)
    (N:ℤ) (hN:(2:ℤ)^R∣N):
    ∃ T⊆(Finset.Icc 1 (e-R)).image d,(2:ℤ)^e∣N+∑ x∈T,((evenD B/x:ℕ):ℤ) := by
  let D:=evenD B
  let J:=e-R
  let U:ℕ→Finset ℕ:=fun i=>{d (J-i)}
  let w:ℕ→ℤ:=fun x=>((D/x:ℕ):ℤ)/(2:ℤ)^R
  have hv:D.factorization 2=e:=tiny_D_val B 2 e (by decide) he hB hB'
  have hw:∀ i<J,∀ x∈U i,(2:ℤ)^R∣((D/x:ℕ):ℤ) ∧ ∃ u:ℤ,w x=(2:ℤ)^i*u∧(u:ZMod 2)≠0:=by
    intro i hi x hx
    have hx':x=d (J-i):=by simpa [U] using hx
    subst x
    obtain ⟨h2,hB'',hval⟩:=hd (J-i) (by omega) (by omega)
    have hdiv:d (J-i)∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨h2,hB''⟩)
    have hfac:(D/d (J-i)).factorization 2=R+i:=by
      rw [Nat.factorization_div hdiv,Finsupp.tsub_apply,hv,hval]
      dsimp [J] at hi ⊢
      omega
    obtain ⟨u,hu,hu'⟩:=valuation_weight D (d (J-i)) 2 (R+i) (by decide) (evenD_pos B) (by omega) hdiv hfac
    have hpow:(2:ℤ)^(R+i)=(2:ℤ)^R*(2:ℤ)^i:=pow_add _ _ _
    change ((D/d (J-i):ℕ):ℤ)=(2:ℤ)^(R+i)*u at hu
    rw [hpow,mul_assoc] at hu
    refine ⟨⟨(2:ℤ)^i*u,hu⟩,u,?_,hu'⟩
    change ((D/d (J-i):ℕ):ℤ)/(2:ℤ)^R=(2:ℤ)^i*u
    rw [hu,Int.mul_ediv_cancel_left _ (by positivity : (2:ℤ)^R≠0)]
  obtain ⟨n,hn⟩:=hN
  have hdis:∀ i<J,∀ j<J,i≠j→Disjoint (U i) (U j):=by
    intro i hi j hj hne
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hx1:x=d (J-i):=by simpa [U] using hx
    have hx2:x=d (J-j):=by simpa [U] using hx'
    have h1: (d (J-i)).factorization 2=J-i:=(hd _ (by omega) (by omega)).2.2
    have h2: (d (J-j)).factorization 2=J-j:=(hd _ (by omega) (by omega)).2.2
    rw [←hx1] at h1
    rw [←hx2] at h2
    omega
  let u:ℕ→ℕ→ℤ:=fun i x=>w x/(2:ℤ)^i
  have hweight:∀ i<J,∀ x∈U i,w x=(2:ℤ)^i*u i x:=by
    intro i hi x hx
    obtain ⟨_,v,hv,hv'⟩:=hw i hi x hx
    dsimp [u]
    rw [hv,Int.mul_ediv_cancel_left _ (by positivity : (2:ℤ)^i≠0)]
  have hcover:∀ i<J,∀ r:ZMod 2,∃ T⊆U i,(∑ x∈T,(u i x:ZMod 2))=r:=by
    intro i hi r
    let x:=d (J-i)
    have hx:x∈U i:=by simp [x,U]
    obtain ⟨_,v,hv,hv'⟩:=hw i hi x hx
    have hnv:(u i x:ZMod 2)≠0:=by
      dsimp [u]
      rw [hv,Int.mul_ediv_cancel_left _ (by positivity : (2:ℤ)^i≠0)]
      exact hv'
    have hv1:(u i x:ZMod 2)=1:=by
      have hh:∀ z:ZMod 2,z=0∨z=1:=by decide
      exact (hh _).resolve_left hnv
    have hh:∀ z:ZMod 2,z=0∨z=1:=by decide
    have hr: r=0∨r=1:=hh r
    rcases hr with rfl|rfl
    · exact ⟨∅,Finset.empty_subset _,by simp⟩
    · exact ⟨{x},Finset.singleton_subset_iff.mpr hx,by simpa using hv1⟩
  obtain ⟨T,hT,hmod⟩:=complete_layer_menu 2 J (by decide) n U w u hdis hweight hcover
  have hTsub:T⊆(Finset.Icc 1 J).image d:=by
    intro x hx
    obtain ⟨i,hi,hx⟩:=Finset.mem_biUnion.mp (hT hx)
    have hi':i<J:=Finset.mem_range.mp hi
    have hx':x=d (J-i):=by simpa [U] using hx
    exact Finset.mem_image.mpr ⟨J-i,Finset.mem_Icc.mpr (by omega),hx'.symm⟩
  refine ⟨T,hTsub,?_⟩
  have hwEq:∀ x∈T,((D/x:ℕ):ℤ)=(2:ℤ)^R*w x:=by
    intro x hx
    obtain ⟨i,hi,hx⟩:=Finset.mem_biUnion.mp (hT hx)
    obtain ⟨h,_⟩:=hw i (Finset.mem_range.mp hi) x hx
    obtain ⟨a,ha⟩:=h
    change ((D/x:ℕ):ℤ)=(2:ℤ)^R*(((D/x:ℕ):ℤ)/(2:ℤ)^R)
    rw [ha,Int.mul_ediv_cancel_left _ (by positivity : (2:ℤ)^R≠0)]
  have hs:(∑ x∈T,((D/x:ℕ):ℤ))=(2:ℤ)^R*∑ x∈T,w x:=by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hwEq
  change (2:ℤ)^e∣N+∑ x∈T,((D/x:ℕ):ℤ)
  rw [hn,hs,←mul_add,show e=R+J by dsimp [J];omega,pow_add]
  exact mul_dvd_mul_left _ hmod

#print axioms dyadic_partial_lift
end Erdos287.FreeLayerLift
