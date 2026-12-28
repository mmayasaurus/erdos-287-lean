import SparseReservePairMass
open scoped BigOperators
namespace Erdos287
/-- The reciprocal differences of pairs at distance between r
and K are in [r/M²,K/a²]. They furnish a fine mass interval
after the common one-per-pair deletion. -/
theorem pair_mass_difference_bounds (a M r K x y:ℕ)
    (ha:0<a) (hM:0<M) (hx:a≤x) (hy:y≤M) (hr:0<r) (hxy:x+r≤y) (hK:y-x<K):
    (r:ℚ)/(M:ℚ)^2≤(1:ℚ)/x-1/y ∧ (1:ℚ)/x-1/y≤(K:ℚ)/(a:ℚ)^2 := by
  have hx0:0<(x:ℚ):=by exact_mod_cast ha.trans_le hx
  have hy0:0<(y:ℚ):=by exact_mod_cast (show 0<y by omega)
  have hxr:(a:ℚ)≤x:=by exact_mod_cast hx
  have hyr:(y:ℚ)≤M:=by exact_mod_cast hy
  have hxy':(x:ℚ)+r≤y:=by exact_mod_cast hxy
  have hgap:(y:ℚ)-x≤K:=by
    have h:(y:ℚ)≤(x:ℚ)+K:=by exact_mod_cast (show y≤x+K by omega)
    linarith
  have hM0:0<(M:ℚ):=by exact_mod_cast hM
  have ha0:0<(a:ℚ):=by exact_mod_cast ha
  have he:(1:ℚ)/x-1/y=((y:ℚ)-x)/((x:ℚ)*y):=by field_simp
  rw [he]
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hm: (x:ℚ)*y≤(M:ℚ)^2:=by nlinarith [mul_le_mul (show (x:ℚ)≤M by linarith) hyr hy0.le hM0.le]
    have hr0:0≤(r:ℚ):=by positivity
    have h1:=mul_le_mul_of_nonneg_left hm hr0
    have h2:=mul_le_mul_of_nonneg_right (show (r:ℚ)≤(y:ℚ)-x by linarith) (show 0≤(M:ℚ)^2 by positivity)
    nlinarith only [h1,h2]
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hm:(a:ℚ)^2≤(x:ℚ)*y:=by nlinarith [mul_le_mul hxr (show (a:ℚ)≤y by linarith) ha0.le hx0.le]
    have h1:=mul_le_mul_of_nonneg_right hgap (show 0≤(a:ℚ)^2 by positivity)
    have h2:=mul_le_mul_of_nonneg_left hm (show 0≤(K:ℚ) by positivity)
    nlinarith only [h1,h2]

theorem safe_pair_fine_bracket (A P:Finset ℕ) (E:Finset (ℕ×ℕ)) (M B a r K:ℕ) (z:ℚ)
    (hB:B≤M) (ha:0<a) (hM:0<M) (hr:0<r) (hA:A⊆Finset.Icc a M) (hg:compactGapSafe A a M)
    (hP:P⊆Finset.Icc a M) (hpar:∀ d∈P,d%2=0)
    (hsmooth:∀ d∈P,boundedPrimePowers d B)
    (hpass:Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)
    (hE:∀ w∈E,w.1∈safeEvenReserve P A a M∧w.2∈safeEvenReserve P A a M∧w.1+r≤w.2∧w.2-w.1<K)
    (hdis:(↑E:Set (ℕ×ℕ)).PairwiseDisjoint (fun w=>({w.1,w.2}:Finset ℕ)))
    (hlo:0≤(∑ d∈A,(1:ℚ)/d)-(∑ w∈E,(1:ℚ)/w.2)-z)
    (hhi:(∑ d∈A,(1:ℚ)/d)-(∑ w∈E,(1:ℚ)/w.2)-z≤(E.card:ℚ)*r/(M:ℚ)^2):
    ∃ S⊆A,compactGapSafe S a M∧
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)∧
      0≤(∑ d∈S,(1:ℚ)/d)-z∧(∑ d∈S,(1:ℚ)/d)-z≤(K:ℚ)/(a:ℚ)^2 := by
  classical
  let w:=fun q:ℕ×ℕ=>(1:ℚ)/q.1-1/q.2
  have hb:∀ q∈E,(r:ℚ)/(M:ℚ)^2≤w q∧w q≤(K:ℚ)/(a:ℚ)^2:=by
    intro q hq
    obtain ⟨hql,hqr,hgap,hK⟩:=hE q hq
    have hq1:=Finset.mem_Icc.mp (hP (Finset.mem_filter.mp hql).1)
    have hq2:=Finset.mem_Icc.mp (hP (Finset.mem_filter.mp hqr).1)
    exact pair_mass_difference_bounds a M r K q.1 q.2 ha hM hq1.1 hq2.2 hr hgap hK
  have hsum: (E.card:ℚ)*r/(M:ℚ)^2≤∑ q∈E,w q:=by
    have hh:=Finset.sum_le_sum (fun q hq=>(hb q hq).1)
    rw [Finset.sum_const,nsmul_eq_mul] at hh
    simpa [mul_div_assoc] using hh
  -- Encode the finite pair set by any injection into naturals
  -- and then use the general nonnegative greedy subset bound.
  obtain ⟨F,hF,hfl,hfh⟩:∃ F⊆E,0≤((∑ d∈A,(1:ℚ)/d)-(∑ q∈E,(1:ℚ)/q.2)-z)-(∑ q∈F,w q)∧
    ((∑ d∈A,(1:ℚ)/d)-(∑ q∈E,(1:ℚ)/q.2)-z)-(∑ q∈F,w q)≤(K:ℚ)/(a:ℚ)^2:=by
    let T:ℚ:=(∑ d∈A,(1:ℚ)/d)-(∑ q∈E,(1:ℚ)/q.2)-z
    let f:ℕ×ℕ→ℕ:=fun q=>Nat.pair q.1 q.2
    have hinj:Function.Injective f:=by intro x y h;have hh:=congrArg Nat.unpair h; simpa [f] using hh
    let g:ℕ→ℚ:=fun n=>w (Nat.unpair n)
    have hg':∀ q,g (f q)=w q:=by intro q;cases q;simp [g,f]
    have hfull:(∑ d∈E.image f,g d)=∑ q∈E,w q:=by rw [Finset.sum_image hinj.injOn];exact Finset.sum_congr rfl (fun q hq=>hg' q)
    obtain ⟨U,hU,hu1,hu2⟩:=subset_mass_near (E.image f) g T ((K:ℚ)/(a:ℚ)^2) (by positivity) hlo (fun d hd=>by
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hd
      rw [hg']
      exact ⟨(by positivity : 0≤(r:ℚ)/(M:ℚ)^2).trans (hb q hq).1,(hb q hq).2⟩) (by rw [hfull];exact hhi.trans hsum)
    let F:=E.filter (fun q=>f q∈U)
    have hf:F.image f=U:=by
      ext d
      constructor
      · intro hd
        obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hd
        exact (Finset.mem_filter.mp hq).2
      · intro hd
        obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp (hU hd)
        exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,hd⟩,rfl⟩
    have he:∑ q∈F,w q=∑ d∈U,g d:=by rw [←hf,Finset.sum_image hinj.injOn];exact Finset.sum_congr rfl (fun q hq=>(hg' q).symm)
    exact ⟨F,Finset.filter_subset _ _,by rwa [he],by rwa [he]⟩
  obtain ⟨S,hS,hg',hpass',he⟩:=safe_pair_choice_mass A P E F M B a hB ha hA hg hP hpar hsmooth hpass (fun q hq=>⟨(hE q hq).1,(hE q hq).2.1,by have :=(hE q hq).2.2.1;omega⟩) hdis hF
  exact ⟨S,hS,hg',hpass',by rw [he];dsimp [w] at hfl;linarith,by rw [he];dsimp [w] at hfh;linarith⟩
#print axioms pair_mass_difference_bounds
#print axioms safe_pair_fine_bracket
end Erdos287
