import TerminalUnitNoLinearObstruction
open scoped BigOperators
namespace Erdos287

/-- A collection of disjoint required contacts must pay a combined
mass-dependent debt. Each local inequality can use the full arithmetic
menu, not just separately maximized contact count or mass. -/
theorem contact_mass_dual_bound {ι:Type*} (J:Finset ι)
    (c m α:ι→ℚ) (β E T:ℚ)
    (hcover:E≤∑ j∈J,c j) (hm:∑ j∈J,m j=T)
    (hlocal:∀ j∈J,c j≤α j+β*m j):
    E≤(∑ j∈J,α j)+β*T := by
  have h:=Finset.sum_le_sum hlocal
  rw [Finset.sum_add_distrib,←Finset.mul_sum,hm] at h
  exact hcover.trans h

theorem contact_mass_dual_exclusion {ι:Type*} (J:Finset ι)
    (c m α:ι→ℚ) (β E T:ℚ)
    (hcover:E≤∑ j∈J,c j) (hm:∑ j∈J,m j=T)
    (hlocal:∀ j∈J,c j≤α j+β*m j)
    (hbad:(∑ j∈J,α j)+β*T<E) : False :=
  not_le_of_gt hbad (contact_mass_dual_bound J c m α β E T hcover hm hlocal)

/-- Lower and upper bounds must be compatible with a common lattice;
a narrow interval can force the same core mass for two hypothetical
solutions. -/
theorem core_grid_unique (x y:ℚ) (D B:ℕ) (L U:ℚ)
    (hD:0<D) (hB:0<B)
    (hx:x.den∣Nat.gcd D B) (hy:y.den∣Nat.gcd D B)
    (hxl:L≤x) (hxu:x≤U) (hyl:L≤y) (hyu:y≤U)
    (hsmall:U-L<1/(Nat.gcd D B:ℕ)) : x=y := by
  have hdiff:(x-y).den∣Nat.gcd D B:=
    (Rat.sub_den_dvd_lcm x y).trans (Nat.lcm_dvd hx hy)
  by_contra hne
  have hpos:=Nat.gcd_pos_of_pos_left B hD
  have hl:=nonzero_rational_grid_lower (x-y) (Nat.gcd D B) hpos hdiff (sub_ne_zero.mpr hne)
  have hu:|x-y|≤U-L:=by rw [abs_le];constructor <;> linarith
  exact not_lt_of_ge (hl.trans hu) hsmall

#print axioms contact_mass_dual_exclusion
#print axioms core_grid_unique
end Erdos287
