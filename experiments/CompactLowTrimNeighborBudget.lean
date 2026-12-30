import CompactActualProtectedTag
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem all_trim_neighbor_card (A B:ℕ) (I:Finset ℕ) (R:ℕ→ℕ)
    (hA:0<A) (hP:∀ q∈I,q.Prime∧R q≤Nat.log q B):
    (I.biUnion (fun q=>trimNeighborPool A B q (R q))).card≤2*∑ q∈I,q^R q := by
  apply (Finset.card_biUnion_le).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  have hc:=multi_top_trim_card A B q (R q) (hP q hq).1 hA (hP q hq).2
  unfold trimNeighborPool
  have h1:((multiTopTrim A B q (R q)).image (fun d=>d+1)).card≤(multiTopTrim A B q (R q)).card:=Finset.card_image_le
  have h2:((multiTopTrim A B q (R q)).image (fun d=>d-1)).card≤(multiTopTrim A B q (R q)).card:=Finset.card_image_le
  exact (Finset.card_union_le _ _).trans (by omega)

theorem actual_protected_tag_menu_low (B p j:ℕ) (I:Finset ℕ) (R:ℕ→ℕ) (Q:Finset ℕ)
    (hp:p.Prime) (h3:3≤p) (hj:0<j) (hB:1000≤B) (h5:5∣B)
    (hP:∀ q∈I,q.Prime∧R q≤Nat.log q B)
    (hQ:∀ t∈Q,t.Prime∧max p 8<t∧(∀ q∈I,q<t)∧
      9*actualTagHi p (B/p^j)<10*t∧t≤actualTagHi p (B/p^j))
    (hX:1000≤B/p^j) (hT:100≤(B/p^j)/p)
    (hjn:j≤Nat.log p B-R p) (hhigh:∀ q∈I,max p 8<q^(Nat.log q B-R q+1))
    (hcard:2*(∑ q∈I,q^R q)<Q.card) :
    ∃ F:Finset ℕ,F.card≤(deepBase p).card ∧
      (∀ k∈F,(B+4)/5<p^j*k∧p^j*k<B∧Even (p^j*k)∧
        (∀ q∈I,p≤q→¬q∣k)∧
        p^j*k∉I.biUnion (fun q=>multiTopTrim ((B+4)/5) B q (R q))∧
        p^j*k∉I.biUnion (fun q=>trimNeighborPool ((B+4)/5) B q (R q))) ∧
      (∀ x:ZMod p,∃ T⊆F,(∑ k∈T,(k:ZMod p)⁻¹)=x) := by
  classical
  let A:ℕ:=(B+4)/5
  let K:=I.biUnion (fun q=>trimNeighborPool A B q (R q))
  have hKcard:K.card≤2*(∑ q∈I,q^R q):=all_trim_neighbor_card A B I R (by dsimp [A];omega) hP
  have hv:0<p^j:=pow_pos hp.pos _
  have hex:∃ t∈Q,∀ k∈deepBase p,p^j*k*t∉K:=by
    by_contra! h
    let f:ℕ→ℕ:=fun t=>if ht:t∈Q then p^j*(Classical.choose (h t ht))*t else 0
    have hf:∀ t∈Q,f t∈K:=by
      intro t ht
      simpa [f,ht] using (Classical.choose_spec (h t ht)).2
    have hi:Set.InjOn f (Q: Set ℕ):=by
      intro t ht u hu he
      by_contra hn
      have ht':t∈Q:=ht
      have hu':u∈Q:=hu
      have hd:=scaled_prime_menu_disjoint p (p^j) t u hp h3 hv (hQ t ht').1 (hQ u hu').1 (hQ t ht').2.1 (hQ u hu').2.1 hn
      have hm:f t∈(deepBase p).image (fun k=>p^j*k*t):=by
        simp only [f,dif_pos ht']
        exact Finset.mem_image.mpr ⟨_,(Classical.choose_spec (h t ht')).1,rfl⟩
      have hm':f u∈(deepBase p).image (fun k=>p^j*k*u):=by
        simp only [f,dif_pos hu']
        exact Finset.mem_image.mpr ⟨_,(Classical.choose_spec (h u hu')).1,rfl⟩
      exact Finset.disjoint_left.mp hd hm (he.symm ▸ hm')
    have hle:=Finset.card_le_card_of_injOn f (show Set.MapsTo f (Q:Set ℕ) (K:Set ℕ) from hf) hi
    omega
  obtain ⟨t,ht,htavoid⟩:=hex
  obtain ⟨htp,ht8,htP,htlo,hthi⟩:=hQ t ht
  have hpt:p<t:=lt_of_le_of_lt (le_max_left _ _) ht8
  have hnd:¬p∣t:=fun h=>ne_of_lt hpt ((Nat.prime_dvd_prime_iff_eq hp htp).mp h)
  refine ⟨(deepBase p).image (fun k=>k*t),Finset.card_image_le,?_,scaled_menu_full p hp (deepBase p) t htp.pos hnd (deepBase_full p hp h3)⟩
  intro k hk
  obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp hk
  have hprop:=deepBase_props p hp h3 l hl
  have hgeo:=actual_tag_geometry B p j l t hp h3 hB h5 hl htlo hthi hX hT
  refine ⟨by simpa [Nat.mul_assoc] using hgeo.1,by simpa [Nat.mul_assoc] using hgeo.2,
    (hprop.1.mul_right _).mul_left _,?_,?_,?_⟩
  · intro q hq hpq hd
    rcases (hP q hq).1.dvd_mul.mp hd with h|h
    · exact hprop.2.2.2 q (hP q hq).1 hpq h
    · exact ne_of_lt (htP q hq) ((Nat.prime_dvd_prime_iff_eq (hP q hq).1 htp).mp h)
  · rw [←Nat.mul_assoc]
    exact tagged_trim_avoid A B p j l t I R hp h3 htp htP hl hpt hP hjn hhigh
  · rw [←Nat.mul_assoc]
    intro h
    exact htavoid l hl h
#print axioms all_trim_neighbor_card
#print axioms actual_protected_tag_menu_low
end Erdos287.FreeLayerLift
