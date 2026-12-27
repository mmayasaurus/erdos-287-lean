import SparseIntegerLattice
open scoped BigOperators
namespace Erdos287

def carryInteger (x:ℚ):Prop:=∃ z:ℤ,x=z

theorem carry_integer_sub_double (x y:ℚ) (hx:carryInteger x) (hy:carryInteger y):
    carryInteger (x-2*y):=by
  obtain ⟨a,ha⟩:=hx
  obtain ⟨b,hb⟩:=hy
  exact ⟨a-2*b,by rw [ha,hb];push_cast;ring⟩

/-- Consecutive dyadic quotient rows isolate one binary digit per
coefficient. The associated linear forms are integer valued. -/
theorem binary_digit_carry (X:Finset ℕ) (W:ℕ→ℕ) (x:ℕ→ℚ) (k:ℕ)
    (h1:carryInteger (∑ j∈X,((W j/2^k:ℕ):ℚ)*x j))
    (h2:carryInteger (∑ j∈X,((W j/2^(k+1):ℕ):ℚ)*x j)):
    carryInteger (∑ j∈X,(((W j/2^k)%2:ℕ):ℚ)*x j):=by
  have h:=carry_integer_sub_double _ _ h1 h2
  rw [Finset.mul_sum,←Finset.sum_sub_distrib] at h
  have he : ∀ j∈X, ((W j/2^k:ℕ):ℚ)*x j-2*(((W j/2^(k+1):ℕ):ℚ)*x j)=(((W j/2^k)%2:ℕ):ℚ)*x j:=by
    intro j hj
    have hh:=Nat.mod_add_div (W j/2^k) 2
    rw [Nat.div_div_eq_div_mul,←pow_succ] at hh
    have hq:(((W j/2^k)%2:ℕ):ℚ)+2*((W j/2^(k+1):ℕ):ℚ)=((W j/2^k:ℕ):ℚ):=by exact_mod_cast hh
    linear_combination -(x j)*hq
  rwa [Finset.sum_congr rfl he] at h

/-- If all other coordinates are integers, strip their contribution
from any integer linear form. -/
theorem restrict_integer_form (X T:Finset ℕ) (w:ℕ→ℕ) (x:ℕ→ℚ)
    (hT:T⊆X) (hI:∀ j∈X,j∉T→carryInteger (x j))
    (h:carryInteger (∑ j∈X,(w j:ℚ)*x j)):
    carryInteger (∑ j∈T,(w j:ℚ)*x j):=by
  classical
  let U:=X\T
  have hU:∀ j∈U,carryInteger (x j):=fun j hj=>hI j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2
  let z:ℕ→ℤ:=fun j=>if h:j∈U then Classical.choose (hU j h) else 0
  have hz:∀ j∈U,x j=z j:=by
    intro j hj
    simp only [z,dite_eq_left hj]
    exact Classical.choose_spec (hU j hj)
  let A:ℤ:=∑ j∈U,(w j:ℤ)*z j
  have hA:(∑ j∈U,(w j:ℚ)*x j)=(A:ℚ):=by
    dsimp [A]
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    rw [hz j hj]
  obtain ⟨v,hv⟩:=h
  have hs:=Finset.sum_sdiff (f:=fun j:ℕ=>(w j:ℚ)*x j) hT
  change (∑ j∈U,(w j:ℚ)*x j)+(∑ j∈T,(w j:ℚ)*x j)=_ at hs
  rw [hA,hv] at hs
  exact ⟨v-A,by rw [Int.cast_sub];linarith only [hs]⟩

#print axioms binary_digit_carry
#print axioms restrict_integer_form
end Erdos287
