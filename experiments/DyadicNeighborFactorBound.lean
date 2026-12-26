import Mathlib.Tactic
namespace Erdos287

/-- If two factors have a gcd bounded by G, a prime power
in their product cannot exceed G times the larger factor. -/
theorem prime_power_factor_bound (A B p k G:ℕ) (hp:p.Prime)
    (hA:0<A) (hB:0<B) (hG:Nat.gcd A B≤G) (hd:p^k∣A*B) :
    p^k≤G*max A B := by
  have hval:= (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hA.ne' hB.ne')).mp hd
  rw [Nat.factorization_mul hA.ne' hB.ne',Finsupp.add_apply] at hval
  let i:=A.factorization p
  let j:=B.factorization p
  have hi:p^i∣A:=(hp.pow_dvd_iff_le_factorization hA.ne').mpr le_rfl
  have hj:p^j∣B:=(hp.pow_dvd_iff_le_factorization hB.ne').mpr le_rfl
  have hpos:0<Nat.gcd A B:=Nat.gcd_pos_of_pos_left B hA
  have hpow:p^k≤p^(i+j):=Nat.pow_le_pow_right hp.pos hval
  rw [pow_add] at hpow
  rcases le_total i j with h|h
  · have he:p^i∣B:=(hp.pow_dvd_iff_le_factorization hB.ne').mpr h
    have hg:p^i≤G:=(Nat.le_of_dvd hpos (Nat.dvd_gcd hi he)).trans hG
    exact hpow.trans (Nat.mul_le_mul hg ((Nat.le_of_dvd hB hj).trans (le_max_right _ _)))
  · have he:p^j∣A:=(hp.pow_dvd_iff_le_factorization hA.ne').mpr h
    have hg:p^j≤G:=(Nat.le_of_dvd hpos (Nat.dvd_gcd he hj)).trans hG
    rw [mul_comm] at hpow
    exact hpow.trans (Nat.mul_le_mul hg ((Nat.le_of_dvd hA hi).trans (le_max_left _ _)))

/-- The two factors of x^2−1 share at most 2. -/
theorem square_minus_factor_gcd (x:ℕ) (hx:1<x) :
    Nat.gcd (x-1) (x+1)≤2 := by
  have hd:Nat.gcd (x-1) (x+1)∣2:=by
    have h:=Nat.dvd_sub (Nat.gcd_dvd_right (x-1) (x+1)) (Nat.gcd_dvd_left (x-1) (x+1))
    have he:x+1-(x-1)=2:=by omega
    rwa [he] at h
  exact Nat.le_of_dvd (by decide) hd

/-- The factors of x^3+1 share at most 3. -/
theorem cube_plus_factor_gcd (x:ℕ) (hx:1≤x) :
    Nat.gcd (x+1) (x*x-x+1)≤3 := by
  let g:=Nat.gcd (x+1) (x*x-x+1)
  have h1:g∣x+1:=Nat.gcd_dvd_left _ _
  have h2:g∣x*x-x+1:=Nat.gcd_dvd_right _ _
  have hx2:x≤x*x:=by nlinarith
  have h3:g∣(x*x-x+1)+2*(x+1):=dvd_add h2 (dvd_mul_of_dvd_right h1 _)
  have h4:g∣x*(x+1):=dvd_mul_of_dvd_right h1 _
  have h5:g∣((x*x-x+1)+2*(x+1))-x*(x+1):=Nat.dvd_sub h3 h4
  have he:((x*x-x+1)+2*(x+1))-x*(x+1)=3:=by
    rw [Nat.mul_add x,mul_one];omega
  rw [he] at h5
  exact Nat.le_of_dvd (by decide) h5

/-- Every prime power in the two neighbors of powers x^6 is
bounded polynomially below the scale. This algebraic part of
the top-dyadic contact limitation is independent of prime distribution. -/
theorem sixth_power_neighbor_bounds (x p k:ℕ) (hx:1<x) (hp:p.Prime) :
    (p^k∣x^6-1→p^k≤2*(x^3+1)) ∧
    (p^k∣x^6+1→p^k≤3*(x^4+1)) := by
  constructor
  · intro hd
    have h3:1<x^3:=by
      have hh:2^3≤x^3:=Nat.pow_le_pow_left (by omega) 3
      norm_num at hh
      omega
    have he:(x^3-1)*(x^3+1)=x^6-1:=by
      apply Nat.eq_sub_of_add_eq
      have h:1≤x^3:=by omega
      have hh:x^3-1+1=x^3:=by omega
      nlinarith [show (x^3-1)*(x^3+1)+(x^3+1)=x^3*(x^3+1) by nth_rw 2 [←one_mul (x^3+1)]; rw [←Nat.add_mul,hh]]
    rw [←he] at hd
    have h:=prime_power_factor_bound (x^3-1) (x^3+1) p k 2 hp (by omega) (by positivity)
      (square_minus_factor_gcd (x^3) h3) hd
    rwa [max_eq_right (by omega : x^3-1≤x^3+1)] at h
  · intro hd
    let y:=x^2
    have hy:1≤y:=by dsimp [y]; nlinarith
    have hy2:y≤y*y:=by nlinarith
    have he:(y+1)*(y*y-y+1)=x^6+1:=by
      have hh:y*y-y+y=y*y:=by omega
      have hm:(y+1)*(y*y-y)+(y+1)*y=(y+1)*(y*y):=by rw [←Nat.mul_add,hh]
      rw [Nat.mul_add]
      dsimp [y] at *
      nlinarith
    rw [←he] at hd
    have h:=prime_power_factor_bound (y+1) (y*y-y+1) p k 3 hp (by positivity) (by omega)
      (cube_plus_factor_gcd y hy) hd
    apply h.trans
    apply Nat.mul_le_mul_left
    apply max_le
    · dsimp [y]; nlinarith
    · have hyy:y*y=x^4:=by dsimp [y]; ring
      omega
#print axioms prime_power_factor_bound
#print axioms square_minus_factor_gcd
#print axioms cube_plus_factor_gcd
#print axioms sixth_power_neighbor_bounds
end Erdos287
