import PengWidth271Finish
import PengWidthGeneralTail
namespace Erdos287
set_option maxHeartbeats 0
theorem peng_width271_no_nine (A:Finset ℕ) (u:ℕ)
    (hu:0<u) (hmax:∀ a∈A,a≤271) (hcard:9≤A.card)
    (hdiv:∀ a∈A,∀ b∈A,a<b→b-a∣u+a):False := by
  classical
  let f:=fun a:ℕ=>(u+a).factorization 2
  let T:=A.filter (fun a=>7≤f a)
  have ht:2≤T.card:=peng_width_high_tail A u 7 hu hcard hdiv
  have htne:T.Nonempty:=Finset.card_pos.mp (by omega)
  let l:=T.min' htne
  have hl:l∈T:=Finset.min'_mem _ _
  have hmin:∀ x∈T,l≤x:=fun x hx=>Finset.min'_le _ _ hx
  have hld:128∣u+l:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega : u+l≠0)).mpr (Finset.mem_filter.mp hl).2
  have hTsub:∀ x∈T,x=l∨x=l+128∨x=l+256:=by
    intro x hx
    have hxd:128∣u+x:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega : u+x≠0)).mpr (Finset.mem_filter.mp hx).2
    have hd:128∣x-l:=by rw [show x-l=(u+x)-(u+l) by omega];exact Nat.dvd_sub hxd hld
    obtain ⟨k,hk⟩:=hd
    have hm:=hmax x (Finset.mem_filter.mp hx).1
    have hle:=hmin x hx
    omega
  obtain ⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (by omega:1<T.card)
  have hlmax:l≤143:=by
    have ha':=hTsub a ha
    have hb':=hTsub b hb
    have hma:=hmax a (Finset.mem_filter.mp ha).1
    have hmb:=hmax b (Finset.mem_filter.mp hb).1
    omega
  let d:=143-l
  let B:=A.image (fun x=>x+d)
  let L:=A.filter (fun a=>f a<7)
  have hpart:L∪T=A:=by
    ext x
    simp only [L,T,Finset.mem_union,Finset.mem_filter]
    constructor
    · tauto
    · intro hx
      by_cases h:f x<7
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,by omega⟩
  have hd:Disjoint L T:=Finset.disjoint_left.mpr (fun x hx hy=>by
    have h1:f x<7:=(Finset.mem_filter.mp hx).2
    have h2:7≤f x:=(Finset.mem_filter.mp hy).2
    omega)
  have hCards:=Finset.card_union_of_disjoint hd
  rw [hpart] at hCards
  have hfi:Set.InjOn f L:=by
    intro x hx y hy hxy
    have hxA:x∈A:=(Finset.mem_filter.mp hx).1
    have hyA:y∈A:=(Finset.mem_filter.mp hy).1
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact peng_distinct_dyadic_levels (u+x) (u+y) (by omega) (by omega)
        (by rw [show u+y-(u+x)=y-x by omega];exact hdiv x hxA y hyA h) hxy
    · exact peng_distinct_dyadic_levels (u+y) (u+x) (by omega) (by omega)
        (by rw [show u+x-(u+y)=x-y by omega];exact hdiv y hyA x hxA h) hxy.symm

  let F:=L.image (fun x=>x+d)
  let v:=fun y:ℕ=>f (y-d)
  have hF:F⊆B:=by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨x,(Finset.mem_filter.mp hx).1,rfl⟩
  have hinj:Set.InjOn v F:=by
    intro x hx y hy he
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hy
    simp [v] at he
    have hij:=hfi hi hj he
    rw [hij]
  have hvc:∀ y∈F,v y<7:=by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    simpa [v] using (Finset.mem_filter.mp hx).2
  have hFcard:F.card=L.card:=Finset.card_image_of_injOn (fun a ha b hb he=>by omega)
  have hpool:∀ y∈F,y∈peng271Pool (v y):=by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    let c:=f x
    have hc:c<7:=(Finset.mem_filter.mp hx).2
    have hxA:x∈A:=(Finset.mem_filter.mp hx).1
    have hm:=hmax x hxA
    have hv':(u+x).factorization 2=c:=rfl
    rw [show v (x+d)=c by simp [v,c]]
    have hpos:0<u+x:=by omega
    have hdc:2^c∣u+x:=(Nat.prime_two.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)
    have hndc:¬2^(c+1)∣u+x:=by
      intro h
      have hh:=(Nat.prime_two.pow_dvd_iff_le_factorization hpos.ne').mp h
      omega
    have huMod:2^(c+1)∣u+l:=(Nat.pow_dvd_pow 2 (by omega : c+1≤7)).trans hld
    have hres:(u+x)%2^(c+1)=2^c:=by
      obtain ⟨q,hq⟩:=hdc
      have hodd:q%2=1:=by
        by_contra hn
        apply hndc
        rw [hq,Nat.pow_succ]
        exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero (by omega))
      rw [hq,Nat.pow_succ,Nat.mul_mod_mul_left]
      simp [hodd]
    change x+d∈peng271Pool c
    unfold peng271Pool
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by dsimp [d];omega),?_⟩
    apply decide_eq_true
    have heq:u+l+(x+d)=u+x+143:=by dsimp [d];omega
    have hz: (u+l)%2^(c+1)=0:=Nat.mod_eq_zero_of_dvd huMod
    calc
      (x+d)%2^(c+1) = (u+l+(x+d))%2^(c+1) := by
        rw [Nat.add_mod (u+l),hz,zero_add,Nat.mod_mod]
      _ = (u+x+143)%2^(c+1) := congrArg (fun n:ℕ=>n%2^(c+1)) heq
      _ = (143+2^c)%2^(c+1) := by
        have hpow:2^c<2^(c+1):=by
          rw [Nat.pow_succ]
          have hp:0<2^c:=by positivity
          omega
        rw [Nat.add_comm 143]
        exact Nat.add_mod_eq_add_mod_right 143 (by rw [hres,Nat.mod_eq_of_lt hpow])
  have hspan:∀ x∈B,∀ y∈B,x≤y+271:=by
    intro x hx y hy
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hy
    have hh:=hmax i hi
    omega
  have hok:width64PairOK B:=by
    intro i hi j hj
    obtain ⟨hiB,hiLt⟩:=Finset.mem_filter.mp hi
    obtain ⟨hjB,hjLt⟩:=Finset.mem_filter.mp hj
    obtain ⟨hi1,hi2⟩:=Finset.mem_product.mp hiB
    obtain ⟨hj1,hj2⟩:=Finset.mem_product.mp hjB
    obtain ⟨x,hx,hxe⟩:=Finset.mem_image.mp hi1
    obtain ⟨y,hy,hye⟩:=Finset.mem_image.mp hi2
    obtain ⟨v,hv,hve⟩:=Finset.mem_image.mp hj1
    obtain ⟨w,hw,hwe⟩:=Finset.mem_image.mp hj2
    have hxy:x<y:=by omega
    have hvw:v<w:=by omega
    have hh: x≡v [MOD Nat.gcd (y-x) (w-v)]:=(peng_two_edge_translation x v (y-x) (w-v) (by omega) (by omega)).mp ⟨u,hu,hdiv x hx y hy hxy,hdiv v hv w hw hvw⟩
    rw [←hxe,←hye,←hve,←hwe,show y+d-(x+d)=y-x by omega,show w+d-(v+d)=w-v by omega]
    exact hh.add_right d

  have hshiftT (x:ℕ) (hx:x∈T):x+d∈B:=Finset.mem_image.mpr ⟨x,(Finset.mem_filter.mp hx).1,rfl⟩
  have h143:143∈B:=by
    have h:=hshiftT l hl
    rw [show l+d=143 by dsimp [d];omega] at h
    exact h
  by_cases h1:l+128∈T
  · have h271:271∈B:=by
      have h:=hshiftT _ h1
      rw [show l+128+d=271 by dsimp [d];omega] at h
      exact h
    by_cases h2:l+256∈T
    · have h399:399∈B:=by
        have h:=hshiftT _ h2
        rw [show l+256+d=399 by dsimp [d];omega] at h
        exact h
      have hsub:T⊆({l,l+128,l+256}:Finset ℕ):=by
        intro x hx
        rcases hTsub x hx with h|h|h <;> simp [h]
      have htc:T.card≤3:=(Finset.card_le_card hsub).trans (by
        exact (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right (Finset.card_insert_le _ _) _).trans (by simp)))
      exact peng271_finish B F v hF hinj hvc hpool hspan hok [143,271,399]
        (by simp [peng271Stage7]) (by simp [h143,h271,h399]) (by simp;omega)
    · have hsub:T⊆({l,l+128}:Finset ℕ):=by
        intro x hx
        rcases hTsub x hx with h|h|h
        · simp [h]
        · simp [h]
        · exact (h2 (h ▸ hx)).elim
      have htc:T.card≤2:=(Finset.card_le_card hsub).trans (by exact (Finset.card_insert_le _ _).trans (by simp))
      exact peng271_finish B F v hF hinj hvc hpool hspan hok [143,271]
        (by simp [peng271Stage7]) (by simp [h143,h271]) (by simp;omega)
  · have hsub:T⊆({l,l+256}:Finset ℕ):=by
      intro x hx
      rcases hTsub x hx with h|h|h
      · simp [h]
      · exact (h1 (h ▸ hx)).elim
      · simp [h]
    have h2:l+256∈T:=by
      by_contra hn
      have ht':T⊆{l}:=by
        intro x hx
        rcases hTsub x hx with h|h|h
        · simp [h]
        · exact (h1 (h ▸ hx)).elim
        · exact (hn (h ▸ hx)).elim
      have hc:=Finset.card_le_card ht'
      simp at hc
      omega
    have h399:399∈B:=by
      have h:=hshiftT _ h2
      rw [show l+256+d=399 by dsimp [d];omega] at h
      exact h
    have htc:T.card≤2:=(Finset.card_le_card hsub).trans (by exact (Finset.card_insert_le _ _).trans (by simp))
    exact peng271_finish B F v hF hinj hvc hpool hspan hok [143,399]
      (by simp [peng271Stage7]) (by simp [h143,h399]) (by simp;omega)
#print axioms peng_width271_no_nine
end Erdos287
