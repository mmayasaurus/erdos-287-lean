import Mathlib.Tactic
namespace Erdos287

/-- Three-by-three elimination determinant after removing the count
row and first column of a four-site set of integer constraints. -/
def det3 (a b c d e f g h i : ℤ) : ℤ :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem four_column_primitive_det
    (t a b c d x y z w p q r s u v j k K M Q S A B C D T : ℤ)
    (hc : a+b+c+d=t*K)
    (hm : x*a+y*b+z*c+w*d=t*M)
    (hq : p*a+q*b+r*c+s*d=t*Q)
    (hs : u*a+v*b+j*c+k*d=t*S)
    (hprim : A*a+B*b+C*c+D*d+T*t=1) :
    t∣det3 (x-w) (y-w) (z-w) (p-s) (q-s) (r-s) (u-k) (v-k) (j-k) := by
  let E := det3 (x-w) (y-w) (z-w) (p-s) (q-s) (r-s) (u-k) (v-k) (j-k)
  have h1 : t∣E*a := by
    refine ⟨(M-w*K)*((q-s)*(j-k)-(r-s)*(v-k)) -
      (Q-s*K)*((y-w)*(j-k)-(z-w)*(v-k))+
      (S-k*K)*((y-w)*(r-s)-(z-w)*(q-s)),?_⟩
    dsimp [E,det3]
    linear_combination ((q-s)*(j-k)-(r-s)*(v-k))*(hm-w*hc)-
      ((y-w)*(j-k)-(z-w)*(v-k))*(hq-s*hc)+
      ((y-w)*(r-s)-(z-w)*(q-s))*(hs-k*hc)
  have h2 : t∣E*b := by
    refine ⟨(Q-s*K)*((x-w)*(j-k)-(z-w)*(u-k))-
      (M-w*K)*((p-s)*(j-k)-(r-s)*(u-k))-
      (S-k*K)*((x-w)*(r-s)-(z-w)*(p-s)),?_⟩
    dsimp [E,det3]
    linear_combination -((p-s)*(j-k)-(r-s)*(u-k))*(hm-w*hc)+
      ((x-w)*(j-k)-(z-w)*(u-k))*(hq-s*hc)-
      ((x-w)*(r-s)-(z-w)*(p-s))*(hs-k*hc)
  have h3 : t∣E*c := by
    refine ⟨(M-w*K)*((p-s)*(v-k)-(q-s)*(u-k))-
      (Q-s*K)*((x-w)*(v-k)-(y-w)*(u-k))+
      (S-k*K)*((x-w)*(q-s)-(y-w)*(p-s)),?_⟩
    dsimp [E,det3]
    linear_combination ((p-s)*(v-k)-(q-s)*(u-k))*(hm-w*hc)-
      ((x-w)*(v-k)-(y-w)*(u-k))*(hq-s*hc)+
      ((x-w)*(q-s)-(y-w)*(p-s))*(hs-k*hc)
  obtain ⟨aa,haa⟩ := h1
  obtain ⟨bb,hbb⟩ := h2
  obtain ⟨cc,hcc⟩ := h3
  have h4 : t∣E*d := by
    refine ⟨E*K-aa-bb-cc,?_⟩
    linear_combination E*hc-haa-hbb-hcc
  obtain ⟨dd,hdd⟩ := h4
  change t∣E
  refine ⟨A*aa+B*bb+C*cc+D*dd+T*E,?_⟩
  linear_combination -E*hprim+A*haa+B*hbb+C*hcc+D*hdd

#print axioms four_column_primitive_det
end Erdos287
