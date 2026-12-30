import CompactMultiLevelPole
open scoped BigOperators
namespace Erdos287.CompactPole
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The top two physical levels can tie after partial cancellation.
A common denominator computes the surviving depth exactly. -/
theorem tied_two_grid_factorization (p e N M C D:ℕ) (hp:p.Prime)
    (hC:0<C) (hD:0<D) (hN:0<N) (hM:0<M)
    (hc:¬p∣C) (hd:¬p∣D):
    (((N:ℚ)/(p^e*C:ℕ))+(M:ℚ)/(p^e*D:ℕ)).den.factorization p=
      e-(N*D+M*C).factorization p := by
  have hEq:(N:ℚ)/(p^e*C:ℕ)+(M:ℚ)/(p^e*D:ℕ)=
      ((N*D+M*C:ℕ):ℚ)/(p^e*(C*D):ℕ):=by
    push_cast
    have hp0:(p:ℚ)≠0:=by exact_mod_cast hp.ne_zero
    have hc0:(C:ℚ)≠0:=by exact_mod_cast hC.ne'
    have hd0:(D:ℚ)≠0:=by exact_mod_cast hD.ne'
    field_simp
  rw [hEq,power_grid_den_factorization p e _ _ hp (by positivity) (by positivity)]
  have hcd:¬p∣C*D:=fun hh=>(hp.dvd_mul.mp hh).elim hc hd
  have hv:(C*D).factorization p=0:=by
    by_contra! hn
    have h:1≤(C*D).factorization p:=by omega
    have hh: p^1∣C*D:=(hp.pow_dvd_iff_le_factorization (Nat.mul_pos hC hD).ne').mpr h
    exact hcd (by simpa using hh)
  rw [hv,Nat.add_zero]

/-- If a deeper numerator is divisible by the required power, rewrite
it to the shallower grid before combining. -/
theorem tied_physical_levels (p e f N M C D:ℕ) (hp:p.Prime)
    (hef:f≤e) (hC:0<C) (hD:0<D) (hN:0<N) (hM:0<M)
    (hc:¬p∣C) (hd:¬p∣D) (hdiv:p^(e-f)∣N):
    (((N:ℚ)/(p^e*C:ℕ))+(M:ℚ)/(p^f*D:ℕ)).den.factorization p=
      f-(N/p^(e-f)*D+M*C).factorization p := by
  have hN':0<N/p^(e-f):=Nat.div_pos (Nat.le_of_dvd hN hdiv) (pow_pos hp.pos _)
  have hEq:(N:ℚ)/(p^e*C:ℕ)=((N/p^(e-f):ℕ):ℚ)/(p^f*C:ℕ):=by
    have hmul:(N/p^(e-f))*p^(e-f)=N:=Nat.div_mul_cancel hdiv
    have hpow:p^e=p^(e-f)*p^f:=by rw [←pow_add,show e-f+f=e by omega]
    calc
      (N:ℚ)/(p^e*C:ℕ)=(( (N/p^(e-f))*p^(e-f):ℕ):ℚ)/(p^(e-f)*p^f*C:ℕ):=by rw [hmul,←hpow]
      _=_:=by
        have hc0:(C:ℚ)≠0:=by exact_mod_cast hC.ne'
        have hp0:(p:ℚ)≠0:=by exact_mod_cast hp.ne_zero
        push_cast
        field_simp
  rw [hEq]
  exact tied_two_grid_factorization p f _ M C D hp hC hD hN' hM hc hd
#print axioms tied_two_grid_factorization
#print axioms tied_physical_levels
end Erdos287.CompactPole
