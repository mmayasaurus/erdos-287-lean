import ClearedRowQuotientTransfer
open scoped BigOperators
namespace Erdos287

/-- Any shared divisor of the scaled local lattice steps is a
necessary divisor of the difference from the desired total. -/
theorem joint_affine_mass_grid (P:Finset ℕ) (D:ℕ) (d:ℕ→ℕ) (k a g:ℕ→ℤ)
    (G:ℤ)
    (hk:∀ i∈P,g i∣k i-a i)
    (hG:∀ i∈P,G∣g i * ((D/d i:ℕ):ℤ)) :
    G∣(∑ i∈P,k i*((D/d i:ℕ):ℤ))-(∑ i∈P,a i*((D/d i:ℕ):ℤ)) := by
  rw [←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  rw [←sub_mul]
  obtain ⟨x,hx⟩:=hk i hi
  rw [hx,show g i*x*(↑(D/d i):ℤ)=g i*(↑(D/d i):ℤ)*x by ring]
  exact dvd_mul_of_dvd_left (hG i hi) _

/-- Combine two independently necessary grids, including mass bounds.
This is an obstruction, not a sufficiency assertion for the original
arithmetic masks. -/
theorem affine_grid_intersection_obstruction (x a b g h:ℤ)
    (hg:g∣x-a) (hh:h∣x-b) :
    (Int.gcd g h:ℤ)∣a-b := by
  have h1:(Int.gcd g h:ℤ)∣x-a:=(Int.gcd_dvd_left g h).trans hg
  have h2:(Int.gcd g h:ℤ)∣x-b:=(Int.gcd_dvd_right g h).trans hh
  have h3:=dvd_sub h2 h1
  convert h3 using 1 <;> ring

theorem affine_grid_range_exclusion (D C G L U:ℤ)
    (hlo:L≤D) (hhi:D≤U) (hstep:G∣D-C)
    (hex:∀ n:ℤ,L≤C+G*n→C+G*n≤U→C+G*n≠D) : False := by
  obtain ⟨n,hn⟩:=hstep
  have he:D=C+G*n:=by linarith
  exact hex n (by omega) (by omega) he.symm
#print axioms joint_affine_mass_grid
#print axioms affine_grid_intersection_obstruction
#print axioms affine_grid_range_exclusion
end Erdos287
