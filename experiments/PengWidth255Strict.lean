import PengWidth255Normalize
import PengWidthGeneralTail
namespace Erdos287
set_option maxHeartbeats 0
theorem peng_width255_no_nine (A:Finset ℕ) (u:ℕ)
    (hu:0<u) (hmax:∀ a∈A,a≤255) (hcard:9≤A.card)
    (hdiv:∀ a∈A,∀ b∈A,a<b→b-a∣u+a):False := by
  classical
  let f:=fun a:ℕ=>(u+a).factorization 2
  let T:=A.filter (fun a=>7≤f a)
  have ht:2≤T.card:=peng_width_high_tail A u 7 hu hcard hdiv
  obtain ⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (by omega:1<T.card)
  have hpair (x y:ℕ) (hx:x∈T) (hy:y∈T) (hxy:x<y):y=x+128:=by
    have hdX:128∣u+x:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega : u+x≠0)).mpr (Finset.mem_filter.mp hx).2
    have hdY:128∣u+y:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega : u+y≠0)).mpr (Finset.mem_filter.mp hy).2
    have hd:128∣y-x:=by rw [show y-x=(u+y)-(u+x) by omega];exact Nat.dvd_sub hdY hdX
    obtain ⟨k,hk⟩:=hd
    have hm:=hmax y (Finset.mem_filter.mp hy).1
    omega
  obtain ⟨l,hl,r,hr,he⟩:∃ l∈T,∃ r∈T,r=l+128:=by
    rcases lt_or_gt_of_ne hab with h|h
    · exact ⟨a,ha,b,hb,hpair a b ha hb h⟩
    · exact ⟨b,hb,a,ha,hpair b a hb ha h⟩
  have htSub:T⊆{l,r}:=by
    intro x hx
    have hmx:=hmax x (Finset.mem_filter.mp hx).1
    have hmr:=hmax r (Finset.mem_filter.mp hr).1
    by_cases hxl:x=l
    · simp [hxl]
    by_cases hxr:x=r
    · simp [hxr]
    rcases lt_or_gt_of_ne hxl with h|h
    · have hh:=hpair x l hx hl h
      omega
    · have hh:=hpair l x hl hx h
      omega
  have htcard:T.card≤2:=(Finset.card_le_card htSub).trans (by exact (Finset.card_insert_le _ _).trans (by simp))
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
  have hlcard:7≤L.card:=by
    rw [←hpart,Finset.card_union_of_disjoint hd] at hcard
    omega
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
  have hsub:L.image f⊆Finset.range 7:=by
    intro n hn
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  have hcolors:L.image f=Finset.range 7:=Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_range,Finset.card_image_of_injOn hfi];exact hlcard)
  have hlmax:l≤127:=by have hh:=hmax r (Finset.mem_filter.mp hr).1;omega
  let d:=127-l
  let B:=A.image (fun x=>x+d)
  have h127:127∈B:=Finset.mem_image.mpr ⟨l,(Finset.mem_filter.mp hl).1,by dsimp [d];omega⟩
  have h255:255∈B:=Finset.mem_image.mpr ⟨r,(Finset.mem_filter.mp hr).1,by dsimp [d];omega⟩
  have hld:128∣u+l:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega : u+l≠0)).mpr (Finset.mem_filter.mp hl).2
  have hpool:∀ c<7,∃ n∈B,n∈peng255Pool c:=by
    intro c hc
    have hc':c∈L.image f:=hcolors.symm ▸ Finset.mem_range.mpr hc
    obtain ⟨x,hx,hv⟩:=Finset.mem_image.mp hc'
    have hxA:x∈A:=(Finset.mem_filter.mp hx).1
    have hm:=hmax x hxA
    have hv':(u+x).factorization 2=c:=hv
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
    refine ⟨x+d,Finset.mem_image.mpr ⟨x,hxA,rfl⟩,?_⟩
    unfold peng255Pool
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by dsimp [d];omega),?_⟩
    apply decide_eq_true
    have heq:u+l+(x+d)=u+x+127:=by dsimp [d];omega
    have hz: (u+l)%2^(c+1)=0:=Nat.mod_eq_zero_of_dvd huMod
    calc
      (x+d)%2^(c+1) = (u+l+(x+d))%2^(c+1) := by
        rw [Nat.add_mod (u+l),hz,zero_add,Nat.mod_mod]
      _ = (u+x+127)%2^(c+1) := congrArg (fun n:ℕ=>n%2^(c+1)) heq
      _ = (127+2^c)%2^(c+1) := by
        have hpow:2^c<2^(c+1):=by
          rw [Nat.pow_succ]
          have hp:0<2^c:=by positivity
          omega
        rw [Nat.add_comm 127]
        exact Nat.add_mod_eq_add_mod_right 127 (by rw [hres,Nat.mod_eq_of_lt hpow])
  have hspan:∀ x∈B,∀ y∈B,x≤y+255:=by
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
  exact peng255_no_normalized B h127 h255 hpool hspan hok
#print axioms peng_width255_no_nine
end Erdos287
