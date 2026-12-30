import CompactTrimContactCount
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

def trimNeighborPool (A B q R:ℕ):Finset ℕ :=
  (multiTopTrim A B q R).image (fun d=>d+1) ∪ (multiTopTrim A B q R).image (fun d=>d-1)

theorem trim_neighbor_high_card (A B p q j R:ℕ) (hp:p.Prime) (hq:q.Prime)
    (hn:p≠q) (hA:0<A) (hR:R≤Nat.log q B) (hK:q^R≤p^j):
    ((trimNeighborPool A B q R).filter (fun d=>p^j∣d)).card≤2 := by
  let K:=q^R
  let e:=Nat.log q B-R+1
  let U:=(Finset.range K).filter (fun k=>p^j∣q^e*k+1)
  let V:=(Finset.range K).filter (fun k=>q^e*k>0∧p^j∣q^e*k-1)
  have hc:=trimmed_neighbor_card p q e j K hp hq hn hK
  let f:=fun k:ℕ=>q^e*k+1
  let g:=fun k:ℕ=>q^e*k-1
  have hsub:((trimNeighborPool A B q R).filter (fun d=>p^j∣d))⊆U.image f∪V.image g:=by
    intro d hd
    obtain ⟨hm,hdiv⟩:=Finset.mem_filter.mp hd
    rcases Finset.mem_union.mp hm with hm|hm
    · obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hm
      obtain ⟨k,hk,hkp,hak⟩:=multi_top_trim_cofactor A B q R a hq hA hR ha
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkp,?_⟩,?_⟩)
      · change p^j∣q^e*k+1
        rwa [←hak]
      · dsimp [f,e];rw [hak]
    · obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hm
      obtain ⟨k,hk,hkp,hak⟩:=multi_top_trim_cofactor A B q R a hq hA hR ha
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkp,?_⟩,?_⟩)
      · change q^e*k>0∧p^j∣q^e*k-1
        rw [←hak]
        exact ⟨by have :=(Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1;omega,hdiv⟩
      · dsimp [g,e];rw [hak]
  apply (Finset.card_le_card hsub).trans
  have h1:(U.image f).card≤1:=Finset.card_image_le.trans hc.1
  have h2:(V.image g).card≤1:=Finset.card_image_le.trans hc.2
  exact (Finset.card_union_le _ _).trans (by omega)

theorem all_trim_neighbor_high_card (A B p j:ℕ) (I:Finset ℕ) (R:ℕ→ℕ)
    (hp:p.Prime) (hj:0<j) (hA:1<A)
    (hP:∀ q∈I,q.Prime∧R q≤Nat.log q B)
    (hK:∀ q∈I,q^R q≤p^j):
    (((I.biUnion (fun q=>trimNeighborPool A B q (R q))).filter (fun d=>p^j∣d))).card≤2*I.card := by
  let V:=fun q=> (trimNeighborPool A B q (R q)).filter (fun d=>p^j∣d)
  have hsub:((I.biUnion (fun q=>trimNeighborPool A B q (R q))).filter (fun d=>p^j∣d))⊆I.biUnion V:=by
    intro d hd
    obtain ⟨hq,hh⟩:=Finset.mem_filter.mp hd
    obtain ⟨q,hq',hd⟩:=Finset.mem_biUnion.mp hq
    exact Finset.mem_biUnion.mpr ⟨q,hq',Finset.mem_filter.mpr ⟨hd,hh⟩⟩
  have hcard:∀ q∈I,(V q).card≤2:=by
    intro q hq
    by_cases h:p=q
    · subst q
      have hem:V p=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro d hd
        obtain ⟨hm,hdiv⟩:=Finset.mem_filter.mp hd
        have hdv:p∣d:=dvd_trans (dvd_pow_self p hj.ne') hdiv
        rcases Finset.mem_union.mp hm with hm|hm
        · obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hm
          have hpa:p∣a:=dvd_trans (dvd_pow_self p (by have :=(hP p hq).2;omega)) (Finset.mem_filter.mp ha).2
          have h0:=Nat.mod_eq_zero_of_dvd hpa
          have h1:=Nat.mod_eq_zero_of_dvd hdv
          rw [Nat.add_mod,h0,zero_add,Nat.mod_eq_of_lt hp.one_lt,Nat.mod_eq_of_lt hp.one_lt] at h1
          omega
        · obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hm
          have hpa:p∣a:=dvd_trans (dvd_pow_self p (by have :=(hP p hq).2;omega)) (Finset.mem_filter.mp ha).2
          have ha0:1<a:=by have :=(Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1;omega
          have h0:=Nat.mod_eq_zero_of_dvd hpa
          have h1:=Nat.mod_eq_zero_of_dvd hdv
          have h2:=Nat.add_mod (a-1) 1 p
          rw [show a-1+1=a by omega,h0,h1,zero_add,Nat.mod_eq_of_lt hp.one_lt,Nat.mod_eq_of_lt hp.one_lt] at h2
          omega
      simp [hem]
    · exact trim_neighbor_high_card A B p q j (R q) hp (hP q hq).1 h (by omega) (hP q hq).2 (hK q hq)
  apply (Finset.card_le_card hsub).trans
  apply (Finset.card_biUnion_le).trans
  calc
    _≤∑ q∈I,2:=Finset.sum_le_sum hcard
    _=2*I.card:=by simp [Nat.mul_comm]
#print axioms trim_neighbor_high_card
#print axioms all_trim_neighbor_high_card
end Erdos287.FreeLayerLift
