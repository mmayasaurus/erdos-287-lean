import ThreeColumnDeterminantFixture
namespace Erdos287

/-- Two independent carry constraints give a genuinely discrete
three-site bound. If their determinants have a Bézout combination
one, every primitive common denominator is one. -/
theorem two_carry_determinants_primitive
    (t a b c x y z u v w f g h K M Q P A B C T R S : ℤ)
    (ht:0<t) (hk:a+b+c=t*K)
    (hm:x*a+y*b+z*c=t*M)
    (hq:u*a+v*b+w*c=t*Q)
    (hp:f*a+g*b+h*c=t*P)
    (hprim:A*a+B*b+C*c+T*t=1)
    (hbez:R*((x-z)*(v-w)-(y-z)*(u-w))+
       S*((x-z)*(g-h)-(y-z)*(f-h))=1) : t=1 := by
  have h1:=three_column_primitive_det t a b c x y z u v w K M Q A B C T hk hm hq hprim
  have h2:=three_column_primitive_det t a b c x y z f g h K M P A B C T hk hm hp hprim
  have hh := dvd_add (dvd_mul_of_dvd_right h1 R) (dvd_mul_of_dvd_right h2 S)
  rw [hbez] at hh
  exact Int.eq_one_of_dvd_one ht.le hh

#print axioms two_carry_determinants_primitive
end Erdos287
