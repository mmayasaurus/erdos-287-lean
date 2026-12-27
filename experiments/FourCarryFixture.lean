import FourColumnDeterminant
namespace Erdos287

/-- Actual normalized reciprocal weights for four nonadjacent
optional sites 4,7,9,11 in [2,12], C=2772 and L=27720.
The maximal prime-power quotient rows for 8,7,11 have determinants
of absolute values 2 and 25 in two different row pairs. Their
coprimality forces every primitive denominator to equal 1. -/
theorem four_joint_carry_4_7_9_11
    (t a b c d K M Q R S A B C D T : ℤ)
    (ht:0<t)
    (hc:a+b+c+d=t*K)
    (hm:693*a+396*b+308*c+252*d=t*M)
    (h8:866*a+495*b+385*c+315*d=t*Q)
    (h7:990*a+565*b+440*c+360*d=t*R)
    (h11:630*a+360*b+280*c+229*d=t*S)
    (hp:A*a+B*b+C*c+D*d+T*t=1) : t=1 := by
  have h2 := four_column_primitive_det t a b c d 693 396 308 252
    866 495 385 315 630 360 280 229 K M Q S A B C D T hc hm h8 h11 hp
  have h25 := four_column_primitive_det t a b c d 693 396 308 252
    990 565 440 360 630 360 280 229 K M R S A B C D T hc hm h7 h11 hp
  norm_num [det3] at h2 h25
  have hh : t∣(2:ℤ) := by
    first | exact h2 | simpa using dvd_neg.mpr h2
  have hh' : t∣(25:ℤ) := by
    first | exact h25 | simpa using dvd_neg.mpr h25
  have h := dvd_sub hh' (dvd_mul_of_dvd_right hh 12 : t∣12*2)
  norm_num at h
  exact Int.eq_one_of_dvd_one ht.le h

/-- Exact row minors of the actual maximal prime-power quotient
rows moduli 8,9,7,11. All nonzero minors are nonunit. -/
theorem four_fixture_minor_data :
    ({(det3 441 144 56 551 180 70 490 160 62),
      (det3 441 144 56 551 180 70 630 205 80),
      (det3 441 144 56 551 180 70 401 131 51),
      (det3 441 144 56 490 160 62 630 205 80),
      (det3 441 144 56 490 160 62 401 131 51),
      (det3 441 144 56 630 205 80 401 131 51)}:Finset ℤ) =
    {8,-10,-2,70,-6,25} ∨
    ({(det3 441 144 56 551 180 70 490 160 62),
      (det3 441 144 56 551 180 70 630 205 80),
      (det3 441 144 56 551 180 70 401 131 51),
      (det3 441 144 56 490 160 62 630 205 80),
      (det3 441 144 56 490 160 62 401 131 51),
      (det3 441 144 56 630 205 80 401 131 51)}:Finset ℤ) =
    {-8,10,2,-70,6,-25}:=by decide +kernel

#print axioms four_joint_carry_4_7_9_11
#print axioms four_fixture_minor_data
end Erdos287
