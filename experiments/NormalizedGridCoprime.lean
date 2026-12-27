import ActualNormalizedPrimeCollision
open scoped BigOperators
namespace Erdos287

/-- If an integer menu has gcd g of differences, then all its
rational mass differences lie on the grid C/gcd(C,g). -/
theorem normalized_step_grid_upper (m:Finset ℤ) (C:ℕ) (r:ℤ) (hC:0<C)
    (g:ℕ) (hg:g=integerDifferenceStep m r) :
    massDifferenceGrid (m.image (fun x:ℤ=>(x:ℚ)/C)) ((r:ℚ)/C) ∣ C/Nat.gcd C g := by
  classical
  unfold massDifferenceGrid
  apply Finset.lcm_dvd
  intro x hx
  obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hx
  have h:(g:ℤ)∣n-r:=by rw [hg];exact int_step_difference_dvd m r n hn
  let d:=Nat.gcd C g
  have hdC:d∣C:=Nat.gcd_dvd_left _ _
  have hdg:d∣g:=Nat.gcd_dvd_right _ _
  have hd:0<d:=Nat.gcd_pos_of_pos_left _ hC
  have hdn:(d:ℤ)∣n-r:=(Int.natCast_dvd_natCast.mpr hdg).trans h
  obtain ⟨z,hz⟩:=hdn
  have he:((n:ℚ)/C-(r:ℚ)/C)=(z:ℚ)/(C/d:ℕ):=by
    have h1:((C/d:ℕ):ℚ)*(d:ℚ)=C:=by exact_mod_cast Nat.div_mul_cancel hdC
    have h2:(n:ℚ)-(r:ℚ)=(d:ℚ)*(z:ℚ):=by exact_mod_cast hz
    rw [←sub_div,h2]
    have hd0:(d:ℚ)≠0:=by exact_mod_cast hd.ne'
    have hc0:(C:ℚ)≠0:=by exact_mod_cast hC.ne'
    have hCD:0<C/d:=Nat.div_pos (Nat.le_of_dvd hC hdC) hd
    field_simp
    linear_combination (z:ℚ)*h1
  rw [he]
  have hden:=Rat.den_dvd z ((C/d:ℕ):ℤ)
  simpa only [Rat.divInt_eq_div,Int.cast_natCast] using Int.natCast_dvd_natCast.mp hden

theorem normalized_step_coprime_of_full_grid (m:Finset ℤ) (C:ℕ) (r:ℤ) (hC:0<C)
    (he:massDifferenceGrid (m.image (fun x:ℤ=>(x:ℚ)/C)) ((r:ℚ)/C)=C):
    (integerDifferenceStep m r).Coprime C := by
  have h:=normalized_step_grid_upper m C r hC _ rfl
  rw [he] at h
  let d:=Nat.gcd C (integerDifferenceStep m r)
  have hd:0<d:=Nat.gcd_pos_of_pos_left _ hC
  have hv:C≤C/d:=Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hC (Nat.gcd_dvd_left _ _)) hd) h
  have hmul:(C/d)*d=C:=Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have he':d=1:=by
    by_contra! hn
    have h2:2≤d:=by omega
    nlinarith
  exact (Nat.coprime_iff_gcd_eq_one.mpr he').symm

#print axioms normalized_step_grid_upper
#print axioms normalized_step_coprime_of_full_grid
end Erdos287
