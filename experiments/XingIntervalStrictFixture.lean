import XingIntervalForbiddenMonotone
namespace Erdos287
open Classical
noncomputable section

/-- In [5,6] the prime-3 double is ruled out by its actual row mass,
although the crude cap times the common denominator is too large. -/
theorem xing_interval_double_fixture :
    6∈xingIntervalForbidden 5 6 2 2 ∧
    6∉xingAdaptiveForbidden 5 6 2 2 := by
  constructor
  · refine Finset.mem_filter.mpr ⟨by decide,3,1,2,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,?_,by decide⟩
    have he:((Finset.Icc 1 2).filter (fun j:ℕ=>5≤3^1*j∧3^1*j≤6))={2}:=by decide
    rw [he,Finset.sum_singleton]
    have hl:Nat.lcmUpto 2=2:=by decide
    rw [hl]
    decide
  · intro h
    obtain ⟨p,e,K,hp,he,hy,hm,hmax,hK,hKJ,hj,hjp,hsmall,hd⟩:=(Finset.mem_filter.mp h).2
    have hpd:p∣6:=(dvd_pow_self p he.ne').trans hd
    have hpd':p∣2*3:=by simpa using hpd
    rcases hp.dvd_mul.mp hpd' with h|h
    · have hp2:p=2:=(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h
      subst p
      have hval:e≤(6:ℕ).factorization 2:=(Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 2) (by decide : (6:ℕ)≠0)).mp hd
      have hv:(6:ℕ).factorization 2=1:=by
        rw [show (6:ℕ)=2*3 by decide,Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply]
        norm_num [Nat.prime_two.factorization_self, Nat.prime_three.factorization]
      rw [hv] at hval
      have he1:e=1:=by omega
      subst e
      norm_num at hy
    · have hp3:p=3:=(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h
      subst p
      have hval:e≤(6:ℕ).factorization 3:=(Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 3) (by decide : (6:ℕ)≠0)).mp hd
      have hv:(6:ℕ).factorization 3=1:=by
        rw [show (6:ℕ)=3*2 by decide,Nat.factorization_mul (by decide) (by decide),Finsupp.add_apply]
        norm_num [Nat.prime_three.factorization_self, Nat.prime_two.factorization]
      rw [hv] at hval
      have he1:e=1:=by omega
      subst e
      norm_num at hj
      have hk:K=2:=by omega
      subst K
      have hL:Nat.lcmUpto 2=2:=by decide
      rw [hL] at hsmall
      omega
#print axioms xing_interval_double_fixture
end
end Erdos287
