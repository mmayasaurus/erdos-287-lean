import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- Eliminating a pivot variable in an exact homogeneous modular
equation gives a certified coarser lattice for mass differences.
This is the image of the unrestricted integer kernel; the Boolean
constraints remain separate. -/
theorem kernel_mass_grid {I:Type*} [DecidableEq I]
    (S:Finset I) (p g b v z:ℤ) (w u x:I→ℤ)
    (hp:p∣z+∑ i∈S,u i*x i)
    (hb:g∣p*b)
    (hg:∀ i∈S,g∣w i-u i*b) :
    g∣b*z+∑ i∈S,w i*x i := by
  obtain ⟨t,ht⟩:=hp
  have hm : g∣∑ i∈S,(w i-u i*b)*x i := by
    apply Finset.dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_left (hg i hi) _
  have H:g∣(p*b)*t+∑ i∈S,(w i-u i*b)*x i :=
    dvd_add (dvd_mul_of_dvd_left hb _) hm
  have he : (p*b)*t+∑ i∈S,(w i-u i*b)*x i=b*z+∑ i∈S,w i*x i := by
    simp only [sub_mul,Finset.sum_sub_distrib, mul_assoc]
    have hh : ∑ i∈S,u i*(b*x i)=b*(∑ i∈S,u i*x i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hh]
    linear_combination -b*ht
  rwa [he] at H

/-- Equal cardinality removes one mass variable and exposes the
gcd of within-class weight differences, even without a modulus. -/
theorem fixed_count_mass_grid {I:Type*} [DecidableEq I]
    (S:Finset I) (g b:ℤ) (w x:I→ℤ) (hzero:∑ i∈S,x i=0)
    (hg:∀ i∈S,g∣w i-b) :
    g∣∑ i∈S,w i*x i := by
  have h : g∣∑ i∈S,(w i-b)*x i := by
    apply Finset.dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_left (hg i hi) _
  simp only [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,hzero,mul_zero,sub_zero] at h
  exact h
#print axioms kernel_mass_grid
#print axioms fixed_count_mass_grid
end Erdos287
