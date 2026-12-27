import ProtectedEvenConvexBarrier
open scoped BigOperators
namespace Erdos287

/-- Integer-valued linear tests compose under integer combinations.
An integral left inverse is a reusable certificate even when the
matrix has more rows than columns. -/
theorem integer_left_inverse_integrality {I J:Type*} [DecidableEq I] (X:Finset I) (R:Finset J)
    (x:I→ℚ) (A:J→I→ℤ) (B:I→J→ℤ)
    (hrow:∀ j∈R,∃ z:ℤ,(∑ i∈X,(A j i:ℚ)*x i)=z)
    (hBA:∀ i∈X,∀ k∈X,(∑ j∈R,B i j*A j k)=if i=k then 1 else 0):
    ∀ i∈X,∃ z:ℤ,x i=z:=by
  classical
  let v:J→ℤ:=fun j=>if h:j∈R then Classical.choose (hrow j h) else 0
  have hv:∀ j∈R,(∑ i∈X,(A j i:ℚ)*x i)=v j:=by
    intro j hj
    simp only [v,dite_eq_left hj]
    exact Classical.choose_spec (hrow j hj)
  intro i hi
  refine ⟨∑ j∈R,B i j*v j,?_⟩
  symm
  push_cast
  calc
    (∑ j∈R,(B i j:ℚ)*(v j:ℚ))=
        ∑ j∈R,(B i j:ℚ)*(∑ k∈X,(A j k:ℚ)*x k):=by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hv j hj]
    _=∑ k∈X,(∑ j∈R,(B i j:ℚ)*(A j k:ℚ))*x k:=by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _=∑ k∈X,(if i=k then (1:ℚ) else 0)*x k:=by
      apply Finset.sum_congr rfl
      intro k hk
      have hh:=hBA i hi k hk
      have hq:(∑ j∈R,(B i j:ℚ)*(A j k:ℚ))=(if i=k then (1:ℚ) else 0):=by
        exact_mod_cast hh
      rw [hq]
    _=x i:=by simp [ite_mul,hi,eq_comm]

/-- Two integer tests with a unit determinant require both coordinates
to be integral. The determinant sign does not matter. -/
theorem two_site_unit_det (x y:ℚ) (a b c d:ℤ)
    (hdet:a*d-b*c=1∨a*d-b*c= -1)
    (h1:∃ z:ℤ,(a:ℚ)*x+b*y=z)
    (h2:∃ z:ℤ,(c:ℚ)*x+d*y=z):
    (∃ z:ℤ,x=z) ∧ (∃ z:ℤ,y=z):=by
  obtain ⟨u,hu⟩:=h1
  obtain ⟨v,hv⟩:=h2
  have hx:((a*d-b*c:ℤ):ℚ)*x=(d*u-b*v:ℤ):=by push_cast;linear_combination (d:ℚ)*hu-(b:ℚ)*hv
  have hy:((a*d-b*c:ℤ):ℚ)*y=(a*v-c*u:ℤ):=by push_cast;linear_combination (a:ℚ)*hv-(c:ℚ)*hu
  rcases hdet with h|h
  · rw [h] at hx hy
    exact ⟨⟨d*u-b*v,by simpa using hx⟩,⟨a*v-c*u,by simpa using hy⟩⟩
  · rw [h] at hx hy
    exact ⟨⟨b*v-d*u,by push_cast at *;linarith⟩,⟨c*u-a*v,by push_cast at *;linarith⟩⟩

#print axioms integer_left_inverse_integrality
#print axioms two_site_unit_det
end Erdos287
