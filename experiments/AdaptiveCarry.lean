module
public import MultiCarryRound
@[expose] public section
open scoped BigOperators
namespace Erdos287

/-- Triangular integrality recovery from threshold quotient rows.
The arbitrary rational coefficients represent a fractional mixture
of gap-valid paths. Each row's earlier entries may be any integers. -/
theorem triangular_integrality (n : ℕ) (x : ℕ→ℚ) (A : ℕ→ℕ→ℕ)
    (hd : ∀ i<n,A i i=1)
    (hz : ∀ i<n,∀ j<n,i<j→A i j=0)
    (hrow : ∀ i<n,∃ z : ℤ, (∑ j∈Finset.range n,(A i j:ℚ)*x j)=(z:ℚ)) :
    ∀ i<n,∃ z : ℤ,x i=(z:ℚ) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    obtain ⟨z,hzrow⟩ := hrow i hi
    have hsplit : (∑ j∈Finset.range n,(A i j:ℚ)*x j) =
        (∑ j∈Finset.range i,(A i j:ℚ)*x j)+x i := by
      have hsub : Finset.range (i+1) ⊆ Finset.range n := Finset.range_mono (by omega)
      have heq : (∑ j∈Finset.range (i+1),(A i j:ℚ)*x j) =
          ∑ j∈Finset.range n,(A i j:ℚ)*x j := by
        apply Finset.sum_subset hsub
        intro j hj hnot
        have hjn := Finset.mem_range.mp hj
        have hij : i<j := by simp [Finset.mem_range] at hnot;omega
        simp [hz i hi j hjn hij]
      rw [←heq,Finset.sum_range_succ,hd i hi]
      simp
    have hV : ∃ z : ℤ, (∑ j∈Finset.range i,(A i j:ℚ)*x j)=(z:ℚ) := by
      classical
      let y : ℕ→ℤ := fun j=>if h : j < i then Classical.choose (ih j h (by omega)) else 0
      refine ⟨∑ j∈Finset.range i,(A i j:ℤ)*y j,?_⟩
      push_cast
      apply Finset.sum_congr rfl
      intro j hj
      have hji := Finset.mem_range.mp hj
      have hy : x j=(y j:ℚ) := by
        simp only [y,dite_eq_left hji]
        exact Classical.choose_spec (ih j hji (by omega))
      rw [hy]
    obtain ⟨v,hv⟩ := hV
    rw [hsplit,hv] at hzrow
    refine ⟨z-v,?_⟩
    push_cast
    linarith

/-- Adaptive modulus C_i=W_i makes quotient matrix triangular
with unit diagonal for strictly decreasing positive integer W. -/
theorem adaptive_threshold_integrality (n : ℕ) (W : ℕ→ℕ) (x : ℕ→ℚ)
    (hp : ∀ i<n,0<W i)
    (ho : ∀ i<n,∀ j<n,i<j→W j<W i)
    (hr : ∀ i<n,∃ z : ℤ, (∑ j∈Finset.range n,((W j/W i:ℕ):ℚ)*(x j))=(z:ℚ)) :
    ∀ i<n,∃ z : ℤ,x i=(z:ℚ) := by
  apply triangular_integrality n x (fun i j=>W j/W i)
  · intro i hi
    exact Nat.div_self (hp i hi)
  · intro i hi j hj hij
    exact Nat.div_eq_of_lt (ho i hi j hj hij)
  · exact hr

/-- In the unit cube, adaptive quotient integrality forces actual
binary selection rather than just a fractional average. -/
theorem adaptive_threshold_binary (n : ℕ) (W : ℕ→ℕ) (x : ℕ→ℚ)
    (hp : ∀ i<n,0<W i)
    (ho : ∀ i<n,∀ j<n,i<j→W j<W i)
    (hx : ∀ i<n,0≤x i∧x i≤1)
    (hr : ∀ i<n,∃ z : ℤ, (∑ j∈Finset.range n,((W j/W i:ℕ):ℚ)*(x j))=(z:ℚ)) :
    ∀ i<n,x i=0∨x i=1 := by
  intro i hi
  obtain ⟨z,hz⟩ := adaptive_threshold_integrality n W x hp ho hr i hi
  have hx' := hx i hi
  rw [hz] at hx'
  have hz0 : 0≤z := by exact_mod_cast hx'.1
  have hz1 : z≤1 := by exact_mod_cast hx'.2
  have h : z=0∨z=1 := by omega
  rcases h with rfl|rfl <;> simp [hz]

#print axioms triangular_integrality
#print axioms adaptive_threshold_integrality
#print axioms adaptive_threshold_binary
end Erdos287

namespace Erdos287
open scoped BigOperators

/-- Exact cleared mass and integer carry constraints imply the
quotient integrality hypothesis of the adaptive threshold theorem,
even for fractional selection indicators. -/
theorem fractional_carry_implies_quotient (n D C : ℕ) (W : ℕ→ℕ) (x : ℕ→ℚ)
    (hc : 0<C)
    (hs : ∑ j∈Finset.range n,(W j:ℚ)*x j=(D:ℚ))
    (hr : ∃ k : ℤ, ∑ j∈Finset.range n,((W j%C:ℕ):ℚ)*x j =
      (D%C:ℕ)+(C:ℚ)*(k:ℚ)) :
    ∃ z : ℤ, ∑ j∈Finset.range n,((W j/C:ℕ):ℚ)*x j=(z:ℚ) := by
  obtain ⟨k,hk⟩ := hr
  have hdecomp :
      (C:ℚ)*(∑ j∈Finset.range n,((W j/C:ℕ):ℚ)*x j)+
       (∑ j∈Finset.range n,((W j%C:ℕ):ℚ)*x j)=(D:ℚ) := by
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←hs]
    apply Finset.sum_congr rfl
    intro j hj
    have h := Nat.mod_add_div (W j) C
    have h' : ((W j%C:ℕ):ℚ)+(C:ℚ)*((W j/C:ℕ):ℚ)=(W j:ℚ) := by exact_mod_cast h
    calc
      _ = (((W j%C:ℕ):ℚ)+(C:ℚ)*((W j/C:ℕ):ℚ))*x j := by ring
      _ = _ := by rw [h']
  have hd := Nat.mod_add_div D C
  have hd' : ((D%C:ℕ):ℚ)+(C:ℚ)*((D/C:ℕ):ℚ)=(D:ℚ) := by exact_mod_cast hd
  rw [hk] at hdecomp
  refine ⟨(D/C:ℕ)-k,?_⟩
  push_cast
  have hcq : 0<(C:ℚ) := by exact_mod_cast hc
  have he : (C:ℚ)*(∑ j∈Finset.range n,((W j/C:ℕ):ℚ)*x j) =
      (C:ℚ)*((D/C:ℕ)-(k:ℚ)) := by linarith
  exact (mul_left_cancel₀ hcq.ne' he)

/-- Full exactness statement for the adaptive carry relaxation:
mass equality, a unit cube, and an integer remainder carry at each
selected threshold imply every fractional indicator is binary. -/
theorem adaptive_carry_binary (n D : ℕ) (W : ℕ→ℕ) (x : ℕ→ℚ)
    (hp : ∀ i<n,0<W i)
    (ho : ∀ i<n,∀ j<n,i<j→W j<W i)
    (hx : ∀ i<n,0≤x i ∧ x i≤1)
    (hs : ∑ j∈Finset.range n,(W j:ℚ)*x j=(D:ℚ))
    (hr : ∀ i<n,∃ k : ℤ, ∑ j∈Finset.range n,((W j%W i:ℕ):ℚ)*x j =
      (D%W i:ℕ)+(W i:ℚ)*(k:ℚ)) :
    ∀ i<n,x i=0∨x i=1 := by
  apply adaptive_threshold_binary n W x hp ho hx
  intro i hi
  exact fractional_carry_implies_quotient n D (W i) W x (hp i hi) hs (hr i hi)

#print axioms fractional_carry_implies_quotient
#print axioms adaptive_carry_binary
end Erdos287

namespace Erdos287
open scoped BigOperators
/-- Threshold moduli need not equal the weights themselves: it
suffices to have a unit diagonal and to exceed every later weight. -/
theorem adaptive_threshold_flexible (n D : ℕ) (W C : ℕ→ℕ) (x : ℕ→ℚ)
    (hp : ∀ i<n,0<C i)
    (hd : ∀ i<n,C i≤W i ∧ W i<2*C i)
    (hz : ∀ i<n,∀ j<n,i<j→W j<C i)
    (hx : ∀ i<n,0≤x i∧x i≤1)
    (hs : ∑ j∈Finset.range n,(W j:ℚ)*x j=(D:ℚ))
    (hr : ∀ i<n,∃ k : ℤ, ∑ j∈Finset.range n,((W j%C i:ℕ):ℚ)*x j =
      (D%C i:ℕ)+(C i:ℚ)*(k:ℚ)) :
    ∀ i<n,x i=0∨x i=1 := by
  have hdiag (i : ℕ) (hi : i<n) : W i/C i=1 := by
    have h1 : 1≤W i/C i := (Nat.le_div_iff_mul_le (hp i hi)).mpr (by simpa using (hd i hi).1)
    have h2 : W i/C i<2 := (Nat.div_lt_iff_lt_mul (hp i hi)).mpr (by simpa [Nat.mul_comm] using (hd i hi).2)
    omega
  have hrows : ∀ i<n,∃ z : ℤ, ∑ j∈Finset.range n,((W j/C i:ℕ):ℚ)*x j=(z:ℚ) :=
    fun i hi=>fractional_carry_implies_quotient n D (C i) W x (hp i hi) hs (hr i hi)
  intro i hi
  obtain ⟨z,hzi⟩ := triangular_integrality n x (fun i j=>W j/C i) hdiag
    (fun i hi j hj hij=>Nat.div_eq_of_lt (hz i hi j hj hij)) hrows i hi
  have h := hx i hi
  rw [hzi] at h
  have h0 : 0≤z := by exact_mod_cast h.1
  have h1 : z≤1 := by exact_mod_cast h.2
  have hz' : z=0∨z=1 := by omega
  rcases hz' with rfl|rfl <;> simp [hzi]
#print axioms adaptive_threshold_flexible
end Erdos287
