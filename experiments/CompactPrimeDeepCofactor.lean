import CompactLogDeepCofactor
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem scaled_prime_menu_disjoint (p v t u:ℕ) (hp:p.Prime) (h3:3≤p) (hv:0<v)
    (ht:t.Prime) (hu:u.Prime) (htb:max p 8<t) (hub:max p 8<u) (hne:t≠u):
    Disjoint ((deepBase p).image (fun k=>v*k*t)) ((deepBase p).image (fun k=>v*k*u)) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨l,hl,he⟩:=Finset.mem_image.mp hy
  have hkl:=deepBase_props p hp h3 k hk
  have hll:=deepBase_props p hp h3 l hl
  have hEq:l*u=k*t:=by
    apply Nat.eq_of_mul_eq_mul_left hv
    simpa only [mul_assoc] using he
  have hd:t∣l*u:=hEq ▸ (dvd_mul_left t k)
  rcases ht.dvd_mul.mp hd with h|h
  · have :=Nat.le_of_dvd hll.2.1 h
    omega
  · have h':t=u:=(Nat.prime_dvd_prime_iff_eq ht hu).mp h
    exact hne h'

theorem deep_prime_cofactor_menu (H p r v:ℕ) (P K Q:Finset ℕ)
    (hp:p.Prime) (h3:3≤p) (hr:0<r) (hv:0<v) (hpH:p≤H)
    (hP:∀ q∈P,q.Prime∧3≤q∧q≤H)
    (hQ:∀ t∈Q,t.Prime∧max H 8<t∧deepLo p r≤t∧t≤deepHi p r)
    (hcard:K.card<Q.card):
    ∃ F:Finset ℕ,F.card≤(deepBase p).card ∧
      (∀ k∈F,Even k∧20*p^r≤100*k∧100*k≤94*p^r∧
          k.factorization 2≤Nat.log 2 (max p 8)∧(∀ q∈P,p≤q→¬q∣k)∧v*k∉K) ∧
      (∀ x:ZMod p,∃ T⊆F,(∑ k∈T,(k:ZMod p)⁻¹)=x) := by
  classical
  have hlarge:∀ t∈Q,max p 8<t:=fun t ht=>lt_of_le_of_lt (max_le_max hpH le_rfl) (hQ t ht).2.1
  have hex:∃ t∈Q,∀ k∈deepBase p,v*k*t∉K:=by
    by_contra! h
    let f:ℕ→ℕ:=fun t=>if ht:t∈Q then v*(Classical.choose (h t ht))*t else 0
    have hf:∀ t∈Q,f t∈K:=by
      intro t ht
      simpa [f,ht] using (Classical.choose_spec (h t ht)).2
    have hi:Set.InjOn f (Q: Set ℕ):=by
      intro t ht u hu he
      by_contra hn
      have ht':t∈Q:=ht
      have hu':u∈Q:=hu
      have hd:=scaled_prime_menu_disjoint p v t u hp h3 hv (hQ t ht').1 (hQ u hu').1 (hlarge t ht') (hlarge u hu') hn
      have hm:f t∈(deepBase p).image (fun k=>v*k*t):=by
        simp only [f,dif_pos ht']
        exact Finset.mem_image.mpr ⟨_,(Classical.choose_spec (h t ht')).1,rfl⟩
      have hm':f u∈(deepBase p).image (fun k=>v*k*u):=by
        simp only [f,dif_pos hu']
        exact Finset.mem_image.mpr ⟨_,(Classical.choose_spec (h u hu')).1,rfl⟩
      exact Finset.disjoint_left.mp hd hm (he.symm ▸ hm')
    have hle:=Finset.card_le_card_of_injOn f (show Set.MapsTo f (Q:Set ℕ) (K:Set ℕ) from hf) hi
    omega
  obtain ⟨t,ht,ha⟩:=hex
  obtain ⟨htp,htH,htl,hth⟩:=hQ t ht
  have ht2:¬2∣t:=by
    intro h
    have he:2=t:=(Nat.prime_dvd_prime_iff_eq (by decide:Nat.Prime 2) htp).mp h
    omega
  have hpt:¬p∣t:=by
    intro h
    have he:p=t:=(Nat.prime_dvd_prime_iff_eq hp htp).mp h
    omega
  refine ⟨(deepBase p).image (fun k=>k*t),Finset.card_image_le,?_,scaled_menu_full p hp (deepBase p) t htp.pos hpt (deepBase_full p hp h3)⟩
  intro k hk
  obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp hk
  obtain ⟨hev,hpos,hmax,hnd⟩:=deepBase_props p hp h3 l hl
  obtain ⟨hkl,hkh⟩:=deep_scaled_geometry p r l t hp h3 hr hl htl hth
  refine ⟨hev.mul_right _,hkl,hkh,?_,?_,?_⟩
  · rw [odd_scale_preserves_v2 t l htp.pos hpos ht2]
    have hpw:2^(l.factorization 2)∣l:=(Nat.Prime.pow_dvd_iff_le_factorization (by decide:Nat.Prime 2) hpos.ne').mpr le_rfl
    exact Nat.le_log_of_pow_le (by decide:1<2) ((Nat.le_of_dvd hpos hpw).trans hmax)
  · intro q hq hpq hd
    have hq':=(hP q hq).1
    rcases hq'.dvd_mul.mp hd with h|h
    · exact hnd q hq' hpq h
    · have hEq:q=t:=(Nat.prime_dvd_prime_iff_eq hq' htp).mp h
      have :=(hP q hq).2.2
      omega
  · rw [←mul_assoc]
    exact ha l hl

#print axioms scaled_prime_menu_disjoint
#print axioms deep_prime_cofactor_menu
end Erdos287.FreeLayerLift
