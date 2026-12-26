import CanonicalHighMassDensity
import FrozenQuantumSum
open scoped BigOperators
namespace Erdos287

/-- Two masks passing the quotient-LCM test have mass differences
on the complementary LCM grid. This is the exact scale relevant
to the interpolation error. -/
theorem quotient_lcm_mass_grid (A B:Finset ℕ) (M X:ℕ) (hXM:X≤M)
    (hA:∀ n∈A,0<n ∧ n≤M) (hB:∀ n∈B,0<n ∧ n≤M)
    (hpass:(∑ n∈B,Nat.lcmUpto M/n)≡(∑ n∈A,Nat.lcmUpto M/n) [MOD Nat.lcmUpto M/Nat.lcmUpto X]) :
    ∃ j:ℤ,(∑ n∈B,(1:ℚ)/n)-(∑ n∈A,(1:ℚ)/n)=(j:ℚ)/Nat.lcmUpto X := by
  let D:=Nat.lcmUpto M
  let C:=Nat.lcmUpto X
  let K:=D/C
  have hd:0<D:=Nat.lcmUpto_pos M
  have hc:0<C:=Nat.lcmUpto_pos X
  have hcd:C∣D:=Nat.lcmUpto_dvd_lcmUpto hXM
  have hmul:K*C=D:=Nat.div_mul_cancel hcd
  have h1:=free_sum_grid A D hd (fun n hn=>⟨(hA n hn).1,Finset.dvd_lcm (Finset.mem_Icc.mpr (hA n hn))⟩)
  have h2:=free_sum_grid B D hd (fun n hn=>⟨(hB n hn).1,Finset.dvd_lcm (Finset.mem_Icc.mpr (hB n hn))⟩)
  obtain ⟨j,hj⟩ := Nat.modEq_iff_dvd.mp hpass.symm
  have hj' : ((∑ n∈B,D/n:ℕ):ℚ)-((∑ n∈A,D/n:ℕ):ℚ)=(K:ℚ)*(j:ℚ) := by exact_mod_cast hj
  have hd':(0:ℚ)<D:=by exact_mod_cast hd
  have hc':(0:ℚ)<C:=by exact_mod_cast hc
  have hmul':(K:ℚ)*C=D:=by exact_mod_cast hmul
  refine ⟨j,?_⟩
  apply (eq_div_iff hc'.ne').2
  apply mul_right_cancel₀ hd'.ne'
  have hs : ((∑ n∈B,(1:ℚ)/n)-(∑ n∈A,(1:ℚ)/n))*(D:ℚ)=(K:ℚ)*j := by
    rw [sub_mul,h2,h1,hj']
  calc
    _ = (((∑ n∈B,(1:ℚ)/n)-(∑ n∈A,(1:ℚ)/n))*(D:ℚ))*(C:ℚ) := by ring
    _ = ((K:ℚ)*j)*C := by rw [hs]
    _ = (j:ℚ)*D := by rw [←hmul']; ring
#print axioms quotient_lcm_mass_grid
end Erdos287
