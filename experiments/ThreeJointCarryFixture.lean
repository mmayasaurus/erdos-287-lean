import ThreeColumnDeterminantFixture
namespace Erdos287

/-- Actual reciprocal coefficients for sites 6,8,10 on C=120.
The two quotient rows floor(6/n), floor(8/n) yield determinants
3 and −5. Neither is a unit; together they force denominator one. -/
theorem three_joint_carry_6_8_10
    (t a b c K M Q S A B C T : ℤ) (ht:0<t)
    (hk:a+b+c=t*K) (hm:20*a+15*b+12*c=t*M)
    (h1:a=t*Q) (h2:a+b=t*S)
    (hp:A*a+B*b+C*c+T*t=1) : t=1 := by
  have h3 := three_column_primitive_det t a b c 20 15 12 1 0 0 K M Q A B C T
    hk hm (by simpa using h1) hp
  have h5 := three_column_primitive_det t a b c 20 15 12 1 1 0 K M S A B C T
    hk hm (by simpa using h2) hp
  norm_num at h3 h5
  have h3' : t∣(3:ℤ) := by simpa using dvd_neg.mpr h3
  have h := dvd_sub (dvd_mul_of_dvd_right h3' 2 : t∣2*3) h5
  have h1' : t∣(1:ℤ) := by norm_num at h; exact h
  exact Int.eq_one_of_dvd_one ht.le h1'

/-- The quotient coefficients and normalized mass follow from exact
integer division; the determinant sizes are genuinely coprime. -/
theorem three_joint_fixture_data :
    (120:ℤ)/6=20 ∧ (120:ℤ)/8=15 ∧ (120:ℤ)/10=12 ∧
    (6:ℤ)/6=1 ∧ (6:ℤ)/8=0 ∧ (6:ℤ)/10=0 ∧
    (8:ℤ)/6=1 ∧ (8:ℤ)/8=1 ∧ (8:ℤ)/10=0 := by decide

#print axioms three_joint_carry_6_8_10
#print axioms three_joint_fixture_data
end Erdos287
