import LargePrimeDyadicTag
import TaggedBandCollisionBudget
import VariableTagContact
import RoughCollisionChoice
open scoped BigOperators
namespace Erdos287
theorem rough_family_protected_fourier_collision_tag (M p j e W Y H T U V D N R K k z b C B0 C0:ℕ)
    (hp:p.Prime) (hp2:p≠2) (hj:0<j∧j≤Nat.log p M) (he:0<e)
    (hW:1<W) (hwp:2*W≤p)
    (J E:Finset ℕ) (hEn:E.Nonempty) (hUV:U≤V)
    (hE:∀ s∈E,0<s∧U≤s∧s≤V∧s%2=0∧s.factorization 2=1∧s.Coprime p∧boundedPrimePowers s Y)
    (hD:0<D) (hden:8*(V-U+1)≤D*E.card)
    (S:Finset ℕ)
    (hSpos:∀ x∈S,0<x∧x≤M∧x.divisors.card≤B0)
    (hSbudget:4*S.card*B0≤H*C0)
    (hSactive:∀ q∈J,(S.filter (fun x=>p^j*q∣x)).card≤C0)
    (hC0:8*C0≤E.card)
    (hJ:∀ q∈J,q.Prime∧W<q∧q≤2*W∧q.Coprime p)
    (hJne:∀ q∈J,q≠p) (hq2:∀ q∈J,q≠2)
    (hH:0<H) (hwide:32*(2*T.sqrt+1)≤H)
    (hhi:p^j*(2*W)/2^e+210*H+1≤T)
    (hdt:2^e≤T) (hbuf:Y*T<p^j)
    (hsep:2*(2^e*(210*H+1))<p^j)
    (hM:2*p^j*V*W+V*2^e*(210*H+1)≤M)
    (hz:16≤z) (hk:2*z≤k) (hcount:16*Nat.log 2 T≤2^z)
    (hX:2^(8*k)≤(V-U+1)/K+1) (hK:K≤2^b) (hKT:K≤V-U+1)
    (hmargin:324*D*(b+2)≤k) (hC:0<C)
    (hscale:M≤C*(p^j*W)*(V-U+1))
    (hT:2*(2*D)*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M)*(Nat.log 2 M)))≤V-U+1)
    (hM':2*C*(2*D)*((2*K*(Nat.log 2 M))*(2*(Nat.log 2 M)*(Nat.log 2 M)))≤M.sqrt)
    (hcontact:∀ t:ℕ,0<t→Odd t→t≤T→
      (∑ p∈t.primeFactors,(1:ℝ)/p≤1/4)→p^j*W<2^e*t→
      2^e*t≤p^j*(2*W)+2^e*(210*H+1)→
      D*(properNeighborBad (2^e*t) U V M K∪ordinaryNeighborBad (2^e*t) U V K).card≤V-U+1)
    (hN0:2*N≤J.card)
    (hR:Real.log ((2*W+2)*p:ℕ)<((R:ℝ)+1)*Real.log W)
    (hN:2*Real.log (2*(p:ℝ))≤(N:ℝ))
    (hN2:28*(R:ℝ)<N)
    (hN3:128*(R:ℝ)^2*(2*(W:ℝ))^2*Real.log (2*(p:ℝ))<(N:ℝ)^3):
    ∃ s∈E,∃ G⊆J,∃ f:ℕ→ℕ,
      N≤G.card∧
      (∀ q∈G,p^j*(s*q)∉S∧f q∉S∧(p^j*(s*q)).factorization p=j∧
        (p^j*(s*q)).factorization 2=1∧(f q).factorization 2=e+1∧
        (∀ r:ℕ,r.Prime → r ≠ p → r^((p^j*(s*q)).factorization r)<p^j)∧
        f q≤p^j*(s*q)+s*2^e*(210*H+1)∧p^j*(s*q)<f q∧f q≤M∧f q%2=0∧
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
  obtain ⟨t,ht⟩:=rough_column_quotient_avoid_family J (p^j) W e T H M B0 C0 S he hH hwide
    (fun q hq=>(hJ q hq).2.2.1) hhi hSpos hSbudget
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
    obtain ⟨ht0,hto,htT,hcost,hlo,hhi,havoid⟩:=ht q hq
    have hlow:p^j*W<2^e*t q:=lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (hJ q hq).2.1.le) hlo
    have hupper:2^e*t q≤p^j*(2*W)+2^e*(210*H+1):=
      hhi.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hJ q hq).2.2.1) _)
    exact hcontact (t q) ht0 hto htT hcost hlow hupper
  let S':=S.filter (fun x=>x.factorization 2=1∨x.factorization 2=e+1)
  have hS':∀ q∈J,4*((S'.filter (fun x=>p^j*q∣x)).card+(S'.filter (fun x=>2^e*t q∣x)).card)≤E.card:=by
    intro q hq
    have h1:(S'.filter (fun x=>p^j*q∣x)).card≤C0:=(Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hSactive q hq)
    have h2:(S'.filter (fun x=>2^e*t q∣x)).card≤C0:=(Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (ht q hq).2.2.2.2.2.2
    omega
  -- Reuse the exact menu lemma, then recover the specific partner map
  -- by retaining its defining equality in the conclusion below.
  obtain ⟨s,hs,G,hG,f,hNG,hfdef,hgood,hdis,hd,hf⟩:=rough_family_actual_fourier_dyadic_tag M p j e W Y H T U V D N R hp hp2 hj he hW hwp
    J E t hEn hUV hE hD hden S' hS' hJ hq2 (fun q hq=>by
      obtain ⟨h0,h1,h2,_,h3,h4,_⟩:=ht q hq
      exact ⟨h0,h1,h2,h3,h4⟩) hdt hbuf hsep hM A B hA hB hN0 hR hN hN2 hN3
  refine ⟨s,hs,G,hG,f,hNG,?_,hdis,hd,hf⟩
  intro q hq
  obtain ⟨hbad,havoid1,havoid2,hval,hmax,hgap,hlo,hfM,hpar,hlow⟩:=hgood q hq
  obtain ⟨hfEq,htag1,htag2⟩:=hfdef q hq
  have hnot1:p^j*(s*q)∉S:=fun hin=>havoid1 (Finset.mem_filter.mpr ⟨hin,Or.inl htag1⟩)
  have hnot2:f q∉S:=fun hin=>havoid2 (Finset.mem_filter.mpr ⟨hin,Or.inr htag2⟩)
  refine ⟨hnot1,hnot2,hval,htag1,htag2,hmax,hgap,hlo,hfM,hpar,hlow,?_⟩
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
  · rw [hfEq]
    convert hpart using 1 <;> push_cast <;> ring
#print axioms rough_family_protected_fourier_collision_tag
end Erdos287
