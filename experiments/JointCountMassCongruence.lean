import AffineMenuAdd
import JointAffineMassGrid
open scoped BigOperators
namespace Erdos287

/-- An integer linear functional on count/mass differences survives
summing independent blocks. The coefficient may expose a congruence
even when both coordinate projections have step one. -/
theorem joint_count_mass_congruence {I:Type*} [DecidableEq I]
    (J:Finset I) (k m k0 m0:I→ℤ) (d a b:ℤ)
    (h:∀ i∈J,d∣a*(k i-k0 i)+b*(m i-m0 i)):
    d∣a*((∑ i∈J,k i)-(∑ i∈J,k0 i))+
      b*((∑ i∈J,m i)-(∑ i∈J,m0 i)):=by
  rw [←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.dvd_sum h

/-- A single reference direction (u,v) gives a determinant functional.
If each difference vector has determinant divisible by d, so does
the full difference to the target. -/
theorem joint_count_mass_determinant {I:Type*} [DecidableEq I]
    (J:Finset I) (k m k0 m0:I→ℤ) (d u v K T:ℤ)
    (hk:∑ i∈J,k i=K) (hm:∑ i∈J,m i=T)
    (h:∀ i∈J,d∣u*(m i-m0 i)-v*(k i-k0 i)):
    d∣u*(T-∑ i∈J,m0 i)-v*(K-∑ i∈J,k0 i):=by
  have hh:=joint_count_mass_congruence J k m k0 m0 d (-v) u (fun i hi=>by
    convert h i hi using 1 <;> ring)
  rw [hk,hm] at hh
  convert hh using 1 <;> ring

/-- A two-dimensional menu can have full projections while failing
a determinant residue at the desired pair. This is a small arithmetic
fixture, not itself an Egyptian fraction example. -/
def countMassTiny : Finset (ℤ×ℤ):={(0,0),(1,1),(2,0)}
theorem count_mass_tiny_projection:
    countMassTiny.image Prod.fst={0,1,2}∧countMassTiny.image Prod.snd={0,1} ∧
    integerDifferenceStep (countMassTiny.image Prod.fst) 0=1∧
    integerDifferenceStep (countMassTiny.image Prod.snd) 0=1:=by decide +kernel
theorem count_mass_tiny_congruence:∀ x∈countMassTiny,(2:ℤ)∣x.2-x.1:=by decide +kernel
theorem count_mass_tiny_joint_exclusion (x y:ℤ×ℤ)
    (hx:x∈countMassTiny) (hy:y∈countMassTiny)
    (hk:x.1+y.1=1) (hm:x.2+y.2=2):False:=by
  have hh:=dvd_add (count_mass_tiny_congruence x hx) (count_mass_tiny_congruence y hy)
  have he:x.2-x.1+(y.2-y.1)=1:=by linarith
  rw [he] at hh
  norm_num at hh
#print axioms joint_count_mass_determinant
#print axioms count_mass_tiny_joint_exclusion
end Erdos287
