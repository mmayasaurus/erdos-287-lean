import OmissionPoolProduct
open scoped BigOperators
namespace Erdos287
/-- A representation s*q with q prime above W has bounded
multiplicity: every distinct column prime divides the product.
This is more general than asking the smooth multiplier to
avoid all the column primes. -/
theorem product_column_fiber_bound (E J:Finset ℕ) (W X k x:ℕ)
    (hW:1<W) (hJ:∀ q∈J,q.Prime∧W≤q)
    (hx:0<x) (hX:x≤X) (hK:X<W^(k+1)):
    (((E.product J).filter (fun z=>z.1*z.2=x)).card)≤k := by
  classical
  let F:=(E.product J).filter (fun z=>z.1*z.2=x)
  let C:=F.image Prod.snd
  have hi:Set.InjOn Prod.snd (↑F:Set (ℕ×ℕ)):=by
    intro a ha b hb he
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hq:b.2∈J:=(Finset.mem_product.mp (Finset.mem_filter.mp hb).1).2
    have hp:= (hJ b.2 hq).1.pos
    have hf:a.1=b.1:=by
      apply Nat.eq_of_mul_eq_mul_right hp
      rw [←he]
      rw [ha']
      rw [he,hb']
    exact Prod.ext hf he
  have hC:∀ q∈C,q.Prime∧W≤q∧q∣x:=by
    intro q hq
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hq
    obtain ⟨hzP,hzEq⟩:=Finset.mem_filter.mp hz
    obtain ⟨_,hqJ⟩:=Finset.mem_product.mp hzP
    exact ⟨(hJ z.2 hqJ).1,(hJ z.2 hqJ).2,hzEq ▸ dvd_mul_left z.2 z.1⟩
  have hc:x≠0:=hx.ne'
  have hprod:(∏ q∈C,q)∣x:=by
    have aux:∀ S⊆C,(∏ q∈S,q)∣x:=by
      intro S
      induction S using Finset.induction_on with
      | empty=>simp
      | @insert q S hq ih=>
        intro hsub
        have hq' : q∈C:=hsub (Finset.mem_insert_self _ _)
        have hS:S⊆C:=(Finset.subset_insert _ _).trans hsub
        rw [Finset.prod_insert hq]
        apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
        · apply Nat.Coprime.prod_right
          intro r hr
          exact (Nat.coprime_primes (hC q hq').1 (hC r (hS hr)).1).mpr (fun h=>hq (h ▸ hr))
        · exact (hC q hq').2.2
        · exact ih hS
    exact aux C (fun _ h=>h)
  have hpow:W^C.card≤∏ q∈C,q:=by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod' (fun q hq=>(hC q hq).2.1)
  have hh:W^C.card<W^(k+1):=hpow.trans_lt ((Nat.le_of_dvd hx hprod).trans hX |>.trans_lt hK)
  have hcard:C.card≤k:=by
    by_contra! hn
    exact (not_le_of_gt hh) (Nat.pow_le_pow_right (by omega) hn)
  rwa [Finset.card_image_of_injOn hi] at hcard

#print axioms product_column_fiber_bound
end Erdos287

namespace Erdos287
/-- Product multiplicity is controlled by the number of column
prime factors of a cofactor. Thus local omission rates aggregate
even if the multipliers share some column primes. -/
theorem bounded_multiplicity_omission_rate (E J H:Finset ℕ) (A W X k D C:ℕ)
    (hA:0<A) (hW:1<W) (hJ:∀ q∈J,q.Prime∧W≤q)
    (hE:∀ s∈E,∀ q∈J,0<s*q∧s*q≤X)
    (hX:X<W^(k+1))
    (hlocal:∀ s∈E,D*(J.filter (fun q=>A*s*q∈H)).card≤C*J.card):
    D*((E.product J).image (fun z=>A*z.1*z.2)∩H).card≤
      C*k*((E.product J).image (fun z=>A*z.1*z.2)).card := by
  classical
  let P:=E.product J
  let f:ℕ×ℕ→ℕ:=fun z=>A*z.1*z.2
  have hf:P.card≤k*(P.image f).card:=by
    rw [Finset.card_eq_sum_card_image f P]
    have hcard:∀ y∈P.image f,(P.filter (fun z=>f z=y)).card≤k:=by
      intro y hy
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
      have hdat:=hE z.1 (Finset.mem_product.mp hz).1 z.2 (Finset.mem_product.mp hz).2
      have he:P.filter (fun a=>f a=f z)=P.filter (fun a=>a.1*a.2=z.1*z.2):=by
        ext a
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ha,he⟩
          exact ⟨ha,Nat.eq_of_mul_eq_mul_left hA (by simpa [f,mul_assoc] using he)⟩
        · rintro ⟨ha,he⟩
          exact ⟨ha,by simpa [f,mul_assoc] using congrArg (fun t=>A*t) he⟩
      rw [he]
      exact product_column_fiber_bound E J W X k (z.1*z.2) hW hJ hdat.1 hdat.2 hX
    exact (Finset.sum_le_sum hcard).trans (by simp [Nat.mul_comm])
  have hcard:P.card=E.card*J.card:=Finset.card_product _ _
  calc
    _≤D*∑ s∈E,(J.filter (fun q=>A*s*q∈H)).card:=Nat.mul_le_mul_left D (omitted_product_count E J H A)
    _=∑ s∈E,D*(J.filter (fun q=>A*s*q∈H)).card:=by rw [Finset.mul_sum]
    _≤∑ s∈E,C*J.card:=Finset.sum_le_sum hlocal
    _=C*P.card:=by rw [hcard];simp;ring
    _≤C*(k*(P.image f).card):=Nat.mul_le_mul_left C hf
    _=_:=by dsimp [P,f];ring
#print axioms bounded_multiplicity_omission_rate
end Erdos287
