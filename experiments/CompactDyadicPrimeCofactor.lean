import CompactDyadicRowSupply
import Mathlib.NumberTheory.Bertrand
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- Bertrand's postulate yields an odd prime cofactor above the
finite target cutoff, with no product-sized modulus requirement. -/
theorem dyadic_prime_cofactor (B j H:ℕ) (hH:3≤H) (hj:0<j) (hB:4*H*2^j≤B):
    ∃ d:ℕ,B/4<d∧d≤B/2∧d.factorization 2=j∧
      (∀ p:ℕ,p.Prime→3≤p→p≤H→¬p∣d) := by
  let t:=2^j
  let n:=B/(4*t)
  have ht:0<t:=by dsimp [t];positivity
  have hn:H≤n:=(Nat.le_div_iff_mul_le (show 0<4*t by positivity)).mpr (by change 4*H*t≤B at hB;convert hB using 1 <;> ring)
  obtain ⟨q,hq,hql,hqh⟩:=Nat.exists_prime_lt_and_le_two_mul n (by omega)
  let d:=t*q
  have hprod:4*t*n≤B:=by dsimp [n];simpa [Nat.mul_comm] using Nat.div_mul_le_self B (4*t)
  have hrem:B<4*t*(n+1):=by
    have h:=Nat.mod_add_div B (4*t)
    have hr:=Nat.mod_lt B (show 0<4*t by positivity)
    dsimp [n];nlinarith
  have hnd:¬2∣q:=by
    intro h
    have he:= (Nat.prime_dvd_prime_iff_eq (by decide:Nat.Prime 2) hq).mp h
    omega
  refine ⟨d,?_,?_,?_,?_⟩
  · have hh:=Nat.mul_le_mul_left (4*t) (show n+1≤q by omega)
    change B/4<t*q
    have htq:B<4*(t*q):=by nlinarith only [hh,hrem]
    omega
  · have hh:=Nat.mul_le_mul_left t hqh
    change t*q≤B/2
    have htq:2*(t*q)≤B:=by nlinarith only [hh,hprod]
    omega
  · dsimp [d,t]
    rw [Nat.factorization_mul (by positivity:2^j≠0) hq.ne_zero,Finsupp.add_apply,
      Nat.factorization_pow_self (by decide:Nat.Prime 2),Nat.factorization_eq_zero_of_not_dvd hnd,add_zero]
  · intro p hp hp3 hpH hdiv
    rcases hp.dvd_mul.mp hdiv with h|h
    · have hh := Nat.le_of_dvd (by decide:0<2) (hp.dvd_of_dvd_pow h)
      omega
    · have he: p=q:=(Nat.prime_dvd_prime_iff_eq hp hq).mp h
      omega

theorem dyadic_prime_trim_card (A B E H:ℕ) (hH:3≤H) (hA:0<A) (hB:2^E≤B) (hB':B<2^(E+1))
    (hH':8*H≤B):
    ∃ J:ℕ,0<J∧J≤E ∧ 4*H*2^J≤B ∧
      (dyadicTrim A B E (E-J)).card≤8*H := by
  let J:=Nat.log 2 (B/(4*H))
  have hQ:2≤B/(4*H):=(Nat.le_div_iff_mul_le (by omega:0<4*H)).mpr (by omega)
  have hJ:0<J:=Nat.log_pos (by decide:1<2) hQ
  have hJpow:2^J≤B/(4*H):=Nat.pow_log_le_self _ (by omega)
  have hJ':J≤E:=by
    apply Nat.le_of_not_gt
    intro h
    have hh:2^(E+1)≤2^J:=Nat.pow_le_pow_right (by decide) (by omega)
    have hh':B/(4*H)≤B:=Nat.div_le_self _ _
    omega
  have hfit:4*H*2^J≤B:=by
    have hh:2^J*(4*H)≤B:=(Nat.le_div_iff_mul_le (by omega:0<4*H)).mp hJpow
    simpa [Nat.mul_comm] using hh
  have hpow:2^E=2^J*2^(E-J):=by rw [←pow_add,Nat.add_sub_of_le hJ']
  have hhi:B/(4*H)<2^(J+1):=Nat.lt_pow_succ_log_self (by decide:1<2) _
  have hbig:B<4*H*2^(J+1):=by
    exact (Nat.div_lt_iff_lt_mul (by omega:0<4*H)).mp hhi |>.trans_eq (Nat.mul_comm _ _)
  have h2R:2^(E-J)≤8*H:=by
    rw [pow_succ] at hbig
    rw [hpow] at hB
    by_contra! h
    have hh:=Nat.mul_lt_mul_of_pos_left h (show 0<2^J by positivity)
    nlinarith
  exact ⟨J,hJ,hJ',hfit,(dyadic_trim_card A B E (E-J) hA hB' (by omega)).trans h2R⟩

#print axioms dyadic_prime_cofactor
#print axioms dyadic_prime_trim_card
end Erdos287.FreeLayerLift
