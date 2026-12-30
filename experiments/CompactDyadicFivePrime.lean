import CompactPrimeDeepSupply
import CompactPrimeDyadicExceptAnchors
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

theorem dyadic_prime_row_no_product : ∃ C:ℕ,∀ B J H:ℕ,∀ K:Finset ℕ,
    3≤H→0<J→4*H*2^J≤B→16*(C+2*max H 8+1)≤B→
    K.card≤4→(∀ x∈K,x.factorization 2≤2)→
    ∃ d:ℕ→ℕ,∀ j,0<j→j≤J→B/4<d j∧d j<3*B/4∧
      (d j).factorization 2=j∧(∀ q:ℕ,q.Prime→3≤q→q≤H→¬q∣d j)∧d j∉K := by
  obtain ⟨C,hC⟩:=eventually_five_large_primes
  refine ⟨C,?_⟩
  intro B J H K hH hJ hfit hB hK hKv
  have hex:∀ j,0<j→j≤J→∃ d:ℕ,B/4<d∧d<3*B/4∧d.factorization 2=j∧
    (∀ q:ℕ,q.Prime→3≤q→q≤H→¬q∣d)∧d∉K:=by
    intro j hj hj'
    by_cases h:j≤2
    · let t:=2^j
      let X:=B/(2*t)
      have ht:0<t:=by dsimp [t];positivity
      have ht4:t≤4:=Nat.pow_le_pow_right (by decide:0<2) h
      have hb:2*t*(C+2*max H 8+1)≤B:=(Nat.mul_le_mul_right _ (show 2*t≤16 by omega)).trans hB
      have hx:C+2*max H 8+1≤X:= (Nat.le_div_iff_mul_le (by positivity:0<2*t)).mpr (by simpa [Nat.mul_comm] using hb)
      obtain ⟨Q,hQ,hqp⟩:=hC H X (by omega)
      let F:=Q.image (fun q=>t*q)
      have hF:F.card=Q.card:=Finset.card_image_of_injective _ (fun a b he=>Nat.eq_of_mul_eq_mul_left ht he)
      have hn:¬F⊆K:=by intro h;have :=Finset.card_le_card h;omega
      obtain ⟨d,hd,havoid⟩:=Finset.not_subset.mp hn
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hd
      obtain ⟨hq',hqH,hql,hqh⟩:=hqp q hq
      have hXlo:2*t*X≤B:=by dsimp [X];simpa [Nat.mul_comm] using Nat.div_mul_le_self B (2*t)
      have hXhi:B<2*t*(X+1):=by
        dsimp [X]
        exact (Nat.div_lt_iff_lt_mul (by positivity:0<2*t)).mp (by omega) |>.trans_eq (Nat.mul_comm _ _)
      have hl: B<4*(t*q):=by
        have hm:=Nat.mul_lt_mul_of_pos_left (show X+1<2*q by omega) (show 0<2*t by positivity)
        nlinarith only [hm,hXhi]
      have hh:2*(t*q)≤B:=by
        have hm:=Nat.mul_le_mul_left (2*t) hqh
        nlinarith only [hm,hXlo]
      have hnd:¬2∣q:=by
        intro h
        have he:2=q:=(Nat.prime_dvd_prime_iff_eq (by decide:Nat.Prime 2) hq').mp h
        omega
      refine ⟨t*q,by omega,by omega,?_,?_,havoid⟩
      · dsimp [t]
        rw [Nat.factorization_mul (by positivity:2^j≠0) hq'.ne_zero,Finsupp.add_apply,
          Nat.factorization_pow_self (by decide:Nat.Prime 2),Nat.factorization_eq_zero_of_not_dvd hnd,add_zero]
      · intro p hp hp3 hpH hdiv
        rcases hp.dvd_mul.mp hdiv with h|h
        · have hh:=Nat.le_of_dvd (by decide:0<2) (hp.dvd_of_dvd_pow h)
          omega
        · have he:p=q:=(Nat.prime_dvd_prime_iff_eq hp hq').mp h
          omega
    · have hfit':4*H*2^j≤B:=(Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide:0<2) hj')).trans hfit
      obtain ⟨d,hl,hh,hval,hnd⟩:=dyadic_prime_cofactor B j H hH hj hfit'
      have havoid:d∉K:=by intro hd;have :=hKv d hd;omega
      exact ⟨d,hl,by omega,hval,hnd,havoid⟩
  classical
  let d:ℕ→ℕ:=fun j=>if h:0<j∧j≤J then Classical.choose (hex j h.1 h.2) else 0
  refine ⟨d,?_⟩
  intro j hj hj'
  simp only [d,dif_pos (show 0<j∧j≤J from ⟨hj,hj'⟩)]
  exact Classical.choose_spec (hex j hj hj')
#print axioms dyadic_prime_row_no_product
end Erdos287.FreeLayerLift
