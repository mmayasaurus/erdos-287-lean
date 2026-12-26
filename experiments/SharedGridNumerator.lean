import CofactorGridTransfer
open scoped BigOperators
namespace Erdos287

/-- If x=N/C lies on a smaller grid G dividing C, then the
integer numerator N is divisible by the exact quotient C/G. -/
theorem grid_numerator_divisibility (N C G:ℕ) (hC:0<C) (hG:0<G)
    (hg:G∣C) (hden:((N:ℚ)/C).den∣G) :
    C/G∣N := by
  let x:ℚ:=(N:ℚ)/C
  obtain ⟨k,hk⟩:=hden
  have hden0:0<x.den:=x.den_pos
  have hnum:x.num≥0:=Rat.num_nonneg.mpr (by dsimp [x];positivity)
  have hx:x=(x.num:ℚ)/x.den:=(Rat.num_div_den x).symm
  have hx':(N:ℚ)/C=(x.num.natAbs:ℚ)/x.den:=by
    calc
      _=x:=rfl
      _=(x.num:ℚ)/x.den:=hx
      _=_:=by congr 1; have hh:=congrArg (fun z:ℤ=>(z:ℚ)) (Int.natAbs_of_nonneg hnum).symm; simpa only [Int.cast_natCast] using hh
  have he:N*x.den=x.num.natAbs*C:=by
    exact_mod_cast (div_eq_div_iff (by positivity : (C:ℚ)≠0) (by positivity : (x.den:ℚ)≠0)).mp hx'
  have hCG:C/G*G=C:=Nat.div_mul_cancel hg
  have hN:N=(C/G)*(k*x.num.natAbs):=by
    apply Nat.eq_of_mul_eq_mul_right hden0
    calc
      N*x.den=x.num.natAbs*C:=he
      _=x.num.natAbs*((C/G)*(x.den*k)):=by rw [←hk, hCG]
      _=_:=by ring
  exact ⟨k*x.num.natAbs,hN⟩

/-- A prime-row mask must pass a stronger modulus when the
complementary selected denominator grid is known. -/
theorem cofactor_shared_grid_modulus (N p C D B:ℕ) (y t:ℚ)
    (hp:0<p) (hC:0<C) (hD:0<D) (hB:0<B)
    (hpass:p∣N)
    (hs:(N:ℚ)/(p*C:ℕ)+y=t)
    (hy:y.den∣D) (ht:t.den∣B) :
    p*(C/Nat.gcd C (Nat.lcm B D))∣N := by
  obtain ⟨k,hk⟩:=hpass
  let G:=Nat.gcd C (Nat.lcm B D)
  have hG:0<G:=Nat.gcd_pos_of_pos_left _ hC
  have hEq:(k:ℚ)/C=(N:ℚ)/(p*C:ℕ):=by
    rw [hk]
    push_cast
    field_simp
  have hden:((k:ℚ)/C).den∣C:=by
    have h:=Rat.den_dvd (k:ℤ) (C:ℤ)
    simpa [Rat.divInt_eq_div] using Int.natCast_dvd_natCast.mp h
  have hs':(k:ℚ)/C+y=t:=by rw [hEq];exact hs
  have hgrid:((k:ℚ)/C).den∣G:=row_shared_grid _ y t C D B hs' hden hy ht
  have hd:C/G∣k:=grid_numerator_divisibility k C G hC hG (Nat.gcd_dvd_left _ _) hgrid
  rw [hk]
  exact Nat.mul_dvd_mul_left p hd

theorem cofactor_shared_grid_empty (N p C D B U:ℕ) (y t:ℚ)
    (hp:0<p) (hC:0<C) (hD:0<D) (hB:0<B) (hpass:p∣N)
    (hs:(N:ℚ)/(p*C:ℕ)+y=t) (hy:y.den∣D) (ht:t.den∣B)
    (hN:N≤U) (hU:U<p*(C/Nat.gcd C (Nat.lcm B D))) : N=0 := by
  by_contra! hne
  have h:=cofactor_shared_grid_modulus N p C D B y t hp hC hD hB hpass hs hy ht
  exact (not_le_of_gt hU) ((Nat.le_of_dvd (Nat.pos_of_ne_zero hne) h).trans hN)
#print axioms grid_numerator_divisibility
#print axioms cofactor_shared_grid_modulus
#print axioms cofactor_shared_grid_empty
end Erdos287
