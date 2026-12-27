import CoreGridTarget
import ContactDebtCover171
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

/-- The arithmetic of these actual five rows supplies a common
cofactor grid. A narrow exact bound for the complementary mass would
pin the subtotal used in the joint contact certificate. -/
theorem debt171_cofactor_grid (S:Finset ℕ) (p:ℕ) (hp:p∈debt171Rows)
    (hS:S⊆Finset.Icc 26 171) (hs:gridMass S=1):
    (gridMass (S.filter (fun n=>p∣n))).den∣debt171Grid p:=by
  let J:=debt171ActualRow S p
  have hA:=debt171_actual_menu S p hp hS hs
  have hdiv:p∣∑ j∈J,debt171Grid p/j:=(Finset.mem_filter.mp hA).2
  have hJ:J⊆debt171Cofactors p:=Finset.filter_subset _ _
  have hp':p=17∨p=19∨p=23∨p=29∨p=31:=by simpa [debt171Rows] using hp
  have hp0:0<p:=by omega
  have hC:0<debt171Grid p:=by rcases hp' with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have hj:∀ j∈J,0<j∧j∣debt171Grid p:=by
    intro j hj
    have h:=Finset.mem_Icc.mp (hJ hj)
    exact ⟨by rcases hp' with rfl|rfl|rfl|rfl|rfl <;> norm_num at h <;> omega,Finset.dvd_lcm (hJ hj)⟩
  rw [←debt171_actual_row_mass S p hp hS]
  have hh:=signed_cofactor_grid J id (fun _=>1) p (debt171Grid p) hp0 hC hj (by simp only [one_mul,id_eq,←Nat.cast_sum]; exact_mod_cast hdiv)
  simpa [debt171Mass, J] using hh

def debt171Core (S:Finset ℕ):Finset ℕ:=S.filter (fun n=>∀ p∈debt171Rows,¬p∣n)
def debt171CoreGrid:ℕ:=((Finset.Icc 26 171).filter (fun n=>∀ p∈debt171Rows,¬p∣n)).lcm id

theorem debt171_grid_value : debt171Rows.lcm debt171Grid=2520:=by decide +kernel
theorem debt171_core_grid : Nat.gcd (debt171Rows.lcm debt171Grid) debt171CoreGrid=2520:=by decide +kernel

/-- Conditional narrow core bound: if both ends of the residual
envelope fall within one grid step of the required subtotal, it is
forced, and the contact-mass argument excludes the branch. -/
theorem debt171_core_pins_exclusion (S:Finset ℕ)
    (hS:S⊆Finset.Icc 26 171) (hg:gapSafe S 26 171) (hs:gridMass S=1)
    (hpart:(∑ p∈debt171Rows,gridMass (S.filter (fun n=>p∣n)))+gridMass (debt171Core S)=1)
    (hlo:2357/2520-1/10000≤gridMass (debt171Core S))
    (hhi:gridMass (debt171Core S)≤2357/2520+1/10000):False:=by
  have hcore:debt171Core S⊆(Finset.Icc 26 171).filter (fun n=>∀ p∈debt171Rows,¬p∣n):=by
    intro n hn
    have hh:=Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hS hh.1,hh.2⟩
  have hy:=grid_mass_den_dvd_lcm _ _ hcore
  have h:=core_mass_pinning debt171Rows (fun p=>gridMass (S.filter (fun n=>p∣n))) debt171Grid
    (gridMass (debt171Core S)) (2357/2520) (2357/2520-1/10000) (2357/2520+1/10000) debt171CoreGrid
    hpart (fun p hp=>debt171_cofactor_grid S p hp hS hs) hy
    (by rw [debt171_core_grid];decide +kernel)
    (by decide +kernel) (by decide +kernel) hlo hhi (by norm_num) (by norm_num)
    (by rw [debt171_core_grid];norm_num)
  apply debt171_actual_exclusion S hS hg hs
  rw [h.2]
  norm_num [debt171Target]
#print axioms debt171_cofactor_grid
#print axioms debt171_core_pins_exclusion
end Erdos287
