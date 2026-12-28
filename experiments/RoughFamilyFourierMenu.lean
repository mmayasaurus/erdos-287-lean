import ContactProtectedSmoothSupply
import RoughPartnerBothContacts
import CommonPartnerContactBudget
import MixedColumnActualPairMenu
import ProtectedContactAverage
open scoped BigOperators
namespace Erdos287

/-- Each column chooses its rough quotient before the common
multiplier is chosen. All resulting partners are physically close,
have uniformly bounded factor cost, and lie below the active layer. -/
theorem rough_column_quotient_family (J:Finset ℕ) (Q W e T H:ℕ)
    (he:0<e) (hH:0<H) (hwide:8*(2*T.sqrt+1)≤H)
    (hJ:∀ q∈J,q≤2*W)
    (hhi:Q*(2*W)/2^e+210*H+1≤T):
    ∃ t:ℕ→ℕ, ∀ q∈J,0<t q∧Odd (t q)∧t q≤T∧
        (∑ r∈(t q).primeFactors,(1:ℝ)/r)≤1/4∧
        Q*q<2^e*t q∧2^e*t q≤Q*q+2^e*(210*H+1) := by
  classical
  have hex:∀ q∈J,∃ t:ℕ,0<t∧Odd t∧t≤T∧
       (∑ r∈t.primeFactors,(1:ℝ)/r)≤1/4∧Q*q<2^e*t∧2^e*t≤Q*q+2^e*(210*H+1):=by
    intro q hq
    have hh:Q*q/2^e≤Q*(2*W)/2^e:=Nat.div_le_div_right (Nat.mul_le_mul_left Q (hJ q hq))
    exact rough_dyadic_partner Q q e T H hH he hwide (by omega)
  choose f hf using hex
  exact ⟨fun q=>if h:q∈J then f q h else 1,fun q hq=>by simpa [hq] using hf q hq⟩

/-- Select a single smooth multiplier from an eligible index set E,
with two separate bad-contact sets for active and partner slopes.
The estimates need only hold on the full progression; neither
independence nor a uniform distribution of E is assumed. -/
theorem rough_family_retained_columns (E J:Finset ℕ) (X D:ℕ)
    (A B:ℕ→Finset ℕ) (hE:E.Nonempty) (hD:0<D)
    (hden:4*X≤D*E.card)
    (hA:∀ q∈J,D*(A q).card≤X)
    (hB:∀ q∈J,D*(B q).card≤X):
    ∃ i∈E,J.card≤2*(J.filter (fun q=>i∉A q∪B q)).card := by
  classical
  let U:=fun q=>A q∪B q
  have hU:∀ q∈J,2*(U q).card≤E.card:=by
    intro q hq
    have hu:=Finset.card_union_le (A q) (B q)
    have hh:=Nat.mul_le_mul_left D hu
    have ha:=hA q hq
    have hb:=hB q hq
    have h1:D*(2*(U q).card)≤D*E.card:=by dsimp [U];nlinarith only [hh,ha,hb,hden]
    exact Nat.le_of_mul_le_mul_left h1 hD
  have hG:∀ q∈J,E.card≤2*(E.filter (fun i=>i∉U q)).card:=by
    intro q hq
    have hi:(E∩U q).card≤(U q).card:=Finset.card_le_card Finset.inter_subset_right
    have hs:=Finset.card_sdiff_add_card_inter E (U q)
    have he:E.filter (fun i=>i∉U q)=E\U q:=by ext x;simp
    rw [he]
    have hh:=hU q hq
    omega
  have hsum:∑ i∈E,(J.filter (fun q=>i∉U q)).card=∑ q∈J,(E.filter (fun i=>i∉U q)).card:=by
    calc
      _=∑ i∈E,∑ q∈J,if i∉U q then (1:ℕ) else 0:=by
        apply Finset.sum_congr rfl
        intro i hi
        rw [←Finset.sum_filter];simp
      _=∑ q∈J,∑ i∈E,if i∉U q then (1:ℕ) else 0:=Finset.sum_comm
      _=_:=by apply Finset.sum_congr rfl;intro q hq;rw [←Finset.sum_filter];simp
  by_contra! hn
  have hlt:∑ i∈E,2*(J.filter (fun q=>i∉U q)).card<∑ _i∈E,J.card:=by
    apply Finset.sum_lt_sum_of_nonempty hE
    intro i hi
    exact hn i hi
  rw [←Finset.mul_sum,hsum] at hlt
  have hge:∑ _q∈J,E.card≤∑ q∈J,2*(E.filter (fun i=>i∉U q)).card:=Finset.sum_le_sum hG
  rw [←Finset.mul_sum] at hge
  simp only [Finset.sum_const,nsmul_eq_mul] at hlt hge
  simp only [Nat.cast_id] at hlt hge
  have he:E.card*J.card=J.card*E.card:=Nat.mul_comm _ _
  omega

/-- Physical scale for the uniform rough family. In a narrow
cofactor interval the same root-scale dyadic factor works for
every prime column, and the number of factors can grow only logarithmically. -/
theorem rough_column_dyadic_scale (Q W H Y:ℕ)
    (hW:0<W) (hQ:0<Q) (hlarge:16≤Q*W)
    (hwide:8*(2*(4*Nat.sqrt (Q*W)+210*H+10).sqrt+1)≤H)
    (hbuf:Y*(4*Nat.sqrt (Q*W)+210*H+10)<Q):
    ∃ e T:ℕ,0<e∧2^e≤T∧Y*T<Q∧2^e≤Nat.sqrt (Q*W)∧
      8*(2*T.sqrt+1)≤H∧Q*(2*W)/2^e+210*H+1≤T := by
  let X:=Nat.sqrt (Q*W)
  let e:=Nat.log 2 X
  let T:=4*X+210*H+10
  have hX:4≤X:=Nat.le_sqrt.mpr (by simpa using hlarge)
  have hX0:0<X:=by omega
  have he:0<e:=by
    have h:=Nat.le_log_of_pow_le (by decide:1<2) (show 2^1≤X by simpa using (show 2≤X by omega))
    exact Nat.lt_of_lt_of_le (by decide:0<1) h
  have hd:2^e≤X:=Nat.pow_log_le_self _ hX0.ne'
  have hd0:0<2^e:=pow_pos (by decide) _
  have hdhi:X<2*2^e:=by
    have hh:=Nat.lt_pow_succ_log_self (by decide:1<2) X
    rw [pow_succ,Nat.mul_comm] at hh
    exact hh
  have hXsq:Q*W<(X+1)^2:=Nat.sqrt_lt'.mp (show Nat.sqrt (Q*W)<X+1 by dsimp [X];omega)
  have hc:Q*(2*W)<(4*X+8)*2^e:=by
    have h1:2*(Q*W)<2*(X+1)^2:=Nat.mul_lt_mul_of_pos_left hXsq (by decide)
    have h2:2*(X+1)^2≤(4*X+8)*2^e:=by
      have hh:=Nat.mul_le_mul_left (2*X+4) (show X+1≤2*2^e by omega)
      nlinarith only [hh]
    nlinarith only [h1,h2]
  have hc':Q*(2*W)/2^e<4*X+8:=(Nat.div_lt_iff_lt_mul hd0).2 hc
  exact ⟨e,T,he,by dsimp [T];omega,hbuf,hd,hwide,by dsimp [T];omega⟩

#print axioms rough_column_quotient_family
#print axioms rough_family_retained_columns
#print axioms rough_column_dyadic_scale
end Erdos287

namespace Erdos287
/-- Translate the actual interval bad sets into the index version
of the combined rough partner sieve. -/
theorem rough_partner_interval_contact_loss (t e U V M K k j b D C:ℕ)
    (ht:0<t) (hto:Odd t) (hUV:U≤V)
    (hbudget:∑ p∈t.primeFactors,(1:ℝ)/p≤1/4)
    (hj:16≤j) (hk:2*j≤k) (hcount:16*t.primeFactors.card≤2^j)
    (hX:2^(8*k)≤(V-U+1)/K+1) (hK:K≤2^b) (hKT:K≤V-U+1)
    (hmargin:132*D*(b+2)≤k) (hC:0<C)
    (hscale:M≤C*(2^e)^2*(V-U+1))
    (hT:4*C*((2*D)*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M))))^2≤V-U+1)
    (hT2:2*(2*D)*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M)))≤V-U+1):
    D*(properNeighborBad (2^e*t) U V M K∪ordinaryNeighborBad (2^e*t) U V K).card≤V-U+1 := by
  classical
  let A:=2^e*t
  let T:=V-U+1
  let P:=properNeighborBad A U V M K
  let O:=ordinaryNeighborBad A U V K
  let f:=fun s:ℕ=>s-U
  let S:=P.image f
  let B:=((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m U T 1))∪
        ((Finset.Icc 1 K).biUnion (fun m=>signedContactSet A m U T (-1)))
  have hsub:S⊆Finset.range T:=by
    intro i hi
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hi
    obtain ⟨hUs,hsV,_⟩:=(mem_properNeighborBad _ _ _ _ _ _).mp hs
    exact Finset.mem_range.mpr (by dsimp [f,T];omega)
  have hPP:∀ i∈S,∃ m l r:ℕ,∃ sg:Bool,
      1≤m∧m≤K∧2≤l∧2≤r∧r^l≤M∧
      (A:ℤ)*((U:ℤ)+i)+(if sg then 1 else -1)=m*(r:ℤ)^l:=by
    intro i hi
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hi
    obtain ⟨hUs,hsV,m,l,r,sg,hm,hmK,hl,hr,hpow,he⟩:=(mem_properNeighborBad _ _ _ _ _ _).mp hs
    have hcast:(U:ℤ)+(f s:ℤ)=(s:ℤ):=by exact_mod_cast Nat.add_sub_of_le hUs
    exact ⟨m,l,r,sg,hm,hmK,hl,hr,hpow,by rw [hcast];exact he⟩
  have hO:O.image f⊆B:=by
    intro i hi
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hi
    obtain ⟨hUs,hsV,m,r,sg,hm,hmK,hr,hsg,he⟩:=(mem_ordinaryNeighborBad _ _ _ _ _).mp hs
    have hi:f s<T:=by dsimp [f,T];omega
    have hcast:(U:ℤ)+(f s:ℤ)=(s:ℤ):=by exact_mod_cast Nat.add_sub_of_le hUs
    have hmem:=signedContactSet_contains A m U T (f s) r sg hm hi hr hsg (by rw [hcast];exact he)
    rcases hsg with rfl|rfl
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨m,Finset.mem_Icc.mpr ⟨hm,hmK⟩,hmem⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m,Finset.mem_Icc.mpr ⟨hm,hmK⟩,hmem⟩)
  have hlow:∀ s∈P∪O,U≤s:=by
    intro s hs
    rcases Finset.mem_union.mp hs with h|h
    · exact ((mem_properNeighborBad _ _ _ _ _ _).mp h).1
    · exact ((mem_ordinaryNeighborBad _ _ _ _ _).mp h).1
  have hinj:Set.InjOn f (↑(P∪O):Set ℕ):=by
    intro s hs r hr he
    change s-U=r-U at he
    have h1:=hlow s hs
    have h2:=hlow r hr
    omega
  have hcard:(P∪O).card≤(S∪B).card:=by
    rw [←Finset.card_image_of_injOn hinj,Finset.image_union]
    exact Finset.card_le_card (Finset.union_subset_union (by rfl) hO)
  have hh:=rough_partner_both_contact_loss t e U T M K k j b D C ht hto hbudget hj hk hcount
    hX hK hKT hmargin hC hscale hT hT2 S hsub hPP
  exact (Nat.mul_le_mul_left D hcard).trans hh
#print axioms rough_partner_interval_contact_loss
end Erdos287

namespace Erdos287
/-- The old active-column estimate is also a combined interval
bound with the same D convention as the new partner estimate. -/
theorem active_column_interval_contact_loss (p q l U V M K k b D C:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hq2:q≠2) (hne:p≠q) (hl:0<l)
    (hUV:U≤V) (hk:32≤k) (hX:2^(8*k)≤(V-U+1)/K+1)
    (hK:K≤2^b) (hKT:K≤V-U+1) (hmargin:324*D*(b+2)≤k)
    (hC:0<C) (hscale:M≤C*(p^l*q)*(V-U+1))
    (hT:2*(2*D)*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M)*(Nat.log 2 M)))≤V-U+1)
    (hM:2*C*(2*D)*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M)*(Nat.log 2 M)))≤M.sqrt):
    D*(properNeighborBad (p^l*q) U V M K∪ordinaryNeighborBad (p^l*q) U V K).card≤V-U+1 := by
  let A:=p^l*q
  let P:=properNeighborBad A U V M K
  let O:=ordinaryNeighborBad A U V K
  have hpc:=properNeighborBad_card p q l U V M K hp hq hq2 hne hl
  have hpR:=power_contact_relative_budget M A (V-U+1)
    ((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M)*(Nat.log 2 M))) C (2*D)
      (mul_pos (pow_pos hp.pos _) hq.pos) hC hscale hT hM
  have hP:(2*D)*P.card≤V-U+1:=by
    apply (Nat.mul_le_mul_left _ hpc).trans
    convert hpR using 1 <;> ring
  have hO:=ordinary_contact_interval_transfer p q l U V K k b (2*D)
    hp hq hUV hk hX hK hKT (by nlinarith only [hmargin]) O
    (fun s hs=>(mem_ordinaryNeighborBad _ _ _ _ _).mp hs)
  have hu:=Nat.mul_le_mul_left (2*D) (Finset.card_union_le P O)
  change D*(P∪O).card≤V-U+1
  nlinarith only [hP,hO,hu]

/-- Match the rough columns after selecting the common multiplier.
The Fourier criterion depends only on the retained prime columns,
not the individual composite factors of their partners. -/
theorem rough_family_actual_fourier (M p j e W Y H T U V D N R:ℕ)
    (hp:p.Prime) (hj:0<j∧j≤Nat.log p M) (he:0<e)
    (hW:1<W) (hwp:2*W≤p)
    (J E:Finset ℕ) (t:ℕ→ℕ) (hEn:E.Nonempty) (hUV:U≤V)
    (hE:∀ s∈E,0<s∧U≤s∧s≤V∧s%2=0∧s.Coprime p∧boundedPrimePowers s Y)
    (hD:0<D) (hden:4*(V-U+1)≤D*E.card)
    (hJ:∀ q∈J,q.Prime∧W<q∧q≤2*W∧q.Coprime p)
    (ht:∀ q∈J,0<t q∧Odd (t q)∧t q≤T∧
       p^j*q<2^e*t q∧2^e*t q≤p^j*q+2^e*(210*H+1))
    (hdt:2^e≤T) (hbuf:Y*T<p^j)
    (hsep:2*(2^e*(210*H+1))<p^j)
    (hM:2*p^j*V*W+V*2^e*(210*H+1)≤M)
    (A B:ℕ→Finset ℕ)
    (hA:∀ q∈J,D*(A q).card≤V-U+1)
    (hB:∀ q∈J,D*(B q).card≤V-U+1)
    (hN0:2*N≤J.card)
    (hR:Real.log ((2*W+2)*p:ℕ)<((R:ℝ)+1)*Real.log W)
    (hN:2*Real.log (2*(p:ℝ))≤(N:ℝ))
    (hN2:28*(R:ℝ)<N)
    (hN3:128*(R:ℝ)^2*(2*(W:ℝ))^2*Real.log (2*(p:ℝ))<(N:ℝ)^3):
    ∃ s∈E,∃ G⊆J,∃ f:ℕ → ℕ,
      N≤G.card∧
      (∀ q∈G,f q=s*(2^e*t q))∧
      (∀ q∈G,s∉A q∪B q∧p^j*(s*q)<f q∧f q≤M∧f q%2=0∧
              (∀ r:ℕ,r.Prime → r^((f q).factorization r)<p^j))∧
      (↑(G.image (fun q=>(p^j*(s*q),f q))):Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)) ∧
      (∀ v∈G.image (fun q=>(p^j*(s*q),f q)),(↑(p^(Nat.log p M-j):ℕ):ℤ)∣
        ((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ)) ∧
      ∀ z:ZMod p,∃ F⊆G.image (fun q=>(p^j*(s*q),f q)),∑ v∈F,
        (↑((((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ))/(p^(Nat.log p M-j):ℕ)):ZMod p)=z := by
  classical
  obtain ⟨s,hs,hG⟩:=rough_family_retained_columns E J (V-U+1) D A B hEn hD hden hA hB
  let G:=J.filter (fun q=>s∉A q∪B q)
  let f:=fun q=>s*(2^e*t q)
  let L:=s*2^e*(210*H+1)
  have hGsub:G⊆J:=Finset.filter_subset _ _
  have hNG:N≤G.card:=by change J.card≤2*G.card at hG;omega
  obtain ⟨hs0,hsU,hsV,hse,hsc,hsm⟩:=hE s hs
  have hL:2*L<p^j*s:=by
    have hh:=Nat.mul_lt_mul_of_pos_right hsep hs0
    dsimp [L]
    nlinarith only [hh]
  have hg:∀ q∈G,p^j*(s*q)<f q∧f q≤p^j*(s*q)+L∧f q%2=0∧
       (∀ r:ℕ,r.Prime → r^((f q).factorization r)<p^j):=by
    intro q hq
    obtain ⟨ht0,hto,htT,h1,h2⟩:=ht q (hGsub hq)
    have htodd:t q%2=1:=by obtain ⟨v,hv⟩:=hto;omega
    have hlow:=Nat.mul_lt_mul_of_pos_left h1 hs0
    have hhi:=Nat.mul_le_mul_left s h2
    refine ⟨by dsimp [f];nlinarith only [hlow],by dsimp [f,L];nlinarith only [hhi],?_,?_⟩
    · apply Nat.mod_eq_zero_of_dvd
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 2 he.ne') _) _
    · intro r hr
      exact ((bounded_prime_powers_mul s (2^e*t q) Y T hs0.ne'
        (Nat.mul_pos (pow_pos (by decide) _) ht0).ne' hsm
        (dyadic_odd_power_bound e (t q) T ht0 htodd hdt htT)) r hr).trans_lt hbuf
  obtain ⟨hinj,hdis⟩:=mixed_column_partner_disjoint G (p^j) s L f (pow_pos hp.pos _) hs0 hL
    (fun q hq=>⟨(hg q hq).2.1,by have hh:=(hg q hq).1;omega⟩)
  have heq:∀ q∈G,(min (p^j*(s*q)) (f q),max (p^j*(s*q)) (f q))=(p^j*(s*q),f q):=by
    intro q hq
    have hh: p^j*(s*q)≤f q:=(hg q hq).1.le
    simp [min_eq_left hh,max_eq_right hh]
  have hdis':(↑(G.image (fun q=>(p^j*(s*q),f q))):Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)):=by
    have hh:G.image (fun q=>(min (p^j*(s*q)) (f q),max (p^j*(s*q)) (f q)))=G.image (fun q=>(p^j*(s*q),f q)):=Finset.image_congr heq
    rwa [←hh]
  have hJG:∀ q∈G,q.Prime∧W<q∧q≤2*W∧q.Coprime p∧p^j*(s*q)≤M∧
      0<f q∧f q≤M∧(f q).factorization p<j:=by
    intro q hq
    obtain ⟨hqP,hlo,hhi,hcop⟩:=hJ q (hGsub hq)
    obtain ⟨h1,h2,h3,hval⟩:=hg q hq
    have hbound:p^j*(s*q)≤2*p^j*V*W:=by
      have hh:=Nat.mul_le_mul_left (p^j) (Nat.mul_le_mul hsV hhi)
      nlinarith only [hh]
    have hLb:L≤V*2^e*(210*H+1):=Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsV)
    have hfM:f q≤M:=by omega
    have hfv:(f q).factorization p<j:=by
      by_contra! hn
      exact (not_lt_of_ge (Nat.pow_le_pow_right hp.pos hn)) (hval p hp)
    exact ⟨hqP,hlo,hhi,hcop,h1.le.trans hfM,by omega,hfM,hfv⟩
  have hNGq:(N:ℝ)≤G.card:=by exact_mod_cast hNG
  obtain ⟨hd,hf⟩:=mixed_column_actual_pair_menu M p j s W R hp hs0 hsc hj G f hW hwp hJG hR
    (hN.trans hNGq) (hN2.trans_le hNGq) (hN3.trans_le (pow_le_pow_left₀ (by positivity) hNGq 3))
  refine ⟨s,hs,G,hGsub,f,hNG,(fun q _=>rfl),?_,hdis',hd,hf⟩
  intro q hq
  exact ⟨(Finset.mem_filter.mp hq).2,(hg q hq).1,(hJG q hq).2.2.2.2.2.2.1,(hg q hq).2.2.1,(hg q hq).2.2.2⟩

#print axioms active_column_interval_contact_loss
#print axioms rough_family_actual_fourier
end Erdos287

namespace Erdos287
/-- Actual protected Fourier menu after combining both contact
estimates for every column. All scale conditions are explicit,
but the individual partner choices and common multiplier are conclusions. -/
theorem rough_family_protected_fourier (M p j e W Y H T U V D N R K k z b C C':ℕ)
    (hp:p.Prime) (hj:0<j∧j≤Nat.log p M) (he:0<e)
    (hW:1<W) (hwp:2*W≤p)
    (J E:Finset ℕ) (hEn:E.Nonempty) (hUV:U≤V)
    (hE:∀ s∈E,0<s∧U≤s∧s≤V∧s%2=0∧s.Coprime p∧boundedPrimePowers s Y)
    (hD:0<D) (hden:4*(V-U+1)≤D*E.card)
    (hJ:∀ q∈J,q.Prime∧W<q∧q≤2*W∧q.Coprime p)
    (hJne:∀ q∈J,q≠p)
    (hH:0<H) (hwide:8*(2*T.sqrt+1)≤H)
    (hhi:p^j*(2*W)/2^e+210*H+1≤T)
    (hdt:2^e≤T) (hbuf:Y*T<p^j)
    (hsep:2*(2^e*(210*H+1))<p^j)
    (hM:2*p^j*V*W+V*2^e*(210*H+1)≤M)
    (hz:16≤z) (hk:2*z≤k) (hcount:16*Nat.log 2 T≤2^z)
    (hX:2^(8*k)≤(V-U+1)/K+1) (hK:K≤2^b) (hKT:K≤V-U+1)
    (hmargin:324*D*(b+2)≤k) (hC:0<C) (hC':0<C')
    (hscale:M≤C*(p^j*W)*(V-U+1))
    (hscale':M≤C'*(2^e)^2*(V-U+1))
    (hT:2*(2*D)*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M)*(Nat.log 2 M)))≤V-U+1)
    (hM':2*C*(2*D)*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M)*(Nat.log 2 M)))≤M.sqrt)
    (hT':4*C'*((2*D)*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M))))^2≤V-U+1)
    (hT2':2*(2*D)*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M)))≤V-U+1)
    (hN0:2*N≤J.card)
    (hR:Real.log ((2*W+2)*p:ℕ)<((R:ℝ)+1)*Real.log W)
    (hN:2*Real.log (2*(p:ℝ))≤(N:ℝ))
    (hN2:28*(R:ℝ)<N)
    (hN3:128*(R:ℝ)^2*(2*(W:ℝ))^2*Real.log (2*(p:ℝ))<(N:ℝ)^3):
    ∃ s∈E,∃ G⊆J,∃ f:ℕ→ℕ,
      N≤G.card∧
      (∀ q∈G,p^j*(s*q)<f q∧f q≤M∧f q%2=0∧
        (∀ r:ℕ,r.Prime → r^((f q).factorization r)<p^j)∧
        ∀ m l r:ℕ,∀ σ:ℤ,1≤m → m≤K → 0<l → r.Prime → r^l≤M → (σ=1∨σ= -1) →
           ((p^j*(s*q):ℕ):ℤ)+σ≠m*(r:ℤ)^l ∧
           (f q:ℤ)+σ≠m*(r:ℤ)^l)∧
      (↑(G.image (fun q=>(p^j*(s*q),f q))):Set (ℕ×ℕ)).PairwiseDisjoint (fun v=>({v.1,v.2}:Finset ℕ)) ∧
      (∀ v∈G.image (fun q=>(p^j*(s*q),f q)),(↑(p^(Nat.log p M-j):ℕ):ℤ)∣
        ((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ)) ∧
      ∀ w:ZMod p,∃ F⊆G.image (fun q=>(p^j*(s*q),f q)),∑ v∈F,
        (↑((((Nat.lcmUpto M/v.1:ℕ):ℤ)-(Nat.lcmUpto M/v.2:ℕ))/(p^(Nat.log p M-j):ℕ)):ZMod p)=w := by
  classical
  obtain ⟨t,ht⟩:=rough_column_quotient_family J (p^j) W e T H he hH hwide
    (fun q hq=>(hJ q hq).2.2.1) hhi
  let A:=fun q=>properNeighborBad (p^j*q) U V M K∪ordinaryNeighborBad (p^j*q) U V K
  let B:=fun q=>properNeighborBad (2^e*t q) U V M K∪ordinaryNeighborBad (2^e*t q) U V K
  have hA:∀ q∈J,D*(A q).card≤V-U+1:=by
    intro q hq
    obtain ⟨hqp,hqlo,hqhi,hqcop⟩:=hJ q hq
    have hqs:M≤C*(p^j*q)*(V-U+1):=by
      apply hscale.trans
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hqlo.le))
    exact active_column_interval_contact_loss p q j U V M K k b D C hp hqp (by omega)
      (Ne.symm (hJne q hq)) hj.1 hUV (by omega) hX hK hKT hmargin hC hqs hT hM'
  have hB:∀ q∈J,D*(B q).card≤V-U+1:=by
    intro q hq
    obtain ⟨ht0,hto,htT,hcost,hlo,hhi⟩:=ht q hq
    have hlog:(t q).primeFactors.card≤Nat.log 2 T:=
      Nat.le_log_of_pow_le (by decide) ((rough_partner_factor_card (t q) ht0).trans htT)
    exact rough_partner_interval_contact_loss (t q) e U V M K k z b D C' ht0 hto hUV hcost hz hk
      ((Nat.mul_le_mul_left 16 hlog).trans hcount) hX hK hKT (by nlinarith only [hmargin]) hC' hscale' hT' hT2'
  -- Reuse the exact menu lemma, then recover the specific partner map
  -- by retaining its defining equality in the conclusion below.
  obtain ⟨s,hs,G,hG,f,hNG,hfdef,hgood,hdis,hd,hf⟩:=rough_family_actual_fourier M p j e W Y H T U V D N R hp hj he hW hwp
    J E t hEn hUV hE hD hden hJ (fun q hq=>by
      obtain ⟨h0,h1,h2,_,h3,h4⟩:=ht q hq
      exact ⟨h0,h1,h2,h3,h4⟩) hdt hbuf hsep hM A B hA hB hN0 hR hN hN2 hN3
  refine ⟨s,hs,G,hG,f,hNG,?_,hdis,hd,hf⟩
  intro q hq
  obtain ⟨hbad,hlo,hfM,hpar,hlow⟩:=hgood q hq
  refine ⟨hlo,hfM,hpar,hlow,?_⟩
  intro m l r σ hm hmK hl hr hpow hσ
  have hU:U≤s:=(hE s hs).2.1
  have hV:s≤V:=(hE s hs).2.2.1
  have hbadA:s∉A q:=fun h=>hbad (Finset.mem_union_left _ h)
  have hbadB:s∉B q:=fun h=>hbad (Finset.mem_union_right _ h)
  have hact:=no_large_prime_power_neighbor (p^j*q) U V M K s hU hV
    (fun h=>hbadA (Finset.mem_union_right _ h)) (fun h=>hbadA (Finset.mem_union_left _ h))
    m l r σ hm hmK hl hr hpow hσ
  have hpart:=no_large_prime_power_neighbor (2^e*t q) U V M K s hU hV
    (fun h=>hbadB (Finset.mem_union_right _ h)) (fun h=>hbadB (Finset.mem_union_left _ h))
    m l r σ hm hmK hl hr hpow hσ
  constructor
  · convert hact using 1 <;> push_cast <;> ring
  · rw [hfdef q hq]
    convert hpart using 1 <;> push_cast <;> ring
#print axioms rough_family_protected_fourier
end Erdos287
