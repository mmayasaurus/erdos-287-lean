module
public import PairCountIntegrality
@[expose] public section
namespace Erdos287

theorem integral_sub (u v : ℚ) (hu : IsIntegralQ u) (hv : IsIntegralQ v) :
    IsIntegralQ (u-v) := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,rfl⟩ := hv
  exact ⟨a-b,by push_cast; ring⟩

theorem integral_add (u v : ℚ) (hu : IsIntegralQ u) (hv : IsIntegralQ v) :
    IsIntegralQ (u+v) := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,rfl⟩ := hv
  exact ⟨a+b,by push_cast; ring⟩

theorem integral_int_mul (a : ℤ) (u : ℚ) (hu : IsIntegralQ u) :
    IsIntegralQ ((a:ℚ)*u) := by
  obtain ⟨b,rfl⟩ := hu
  exact ⟨a*b,by push_cast; ring⟩

/-- Two coprime integer multipliers certify integrality of a rational variable.
The witnesses may be obtained by integer combinations of hyperedge rows. -/
theorem coprime_multiplier_integrality (a b : ℤ) (x : ℚ)
    (h : IsCoprime a b) (ha : IsIntegralQ ((a:ℚ)*x))
    (hb : IsIntegralQ ((b:ℚ)*x)) : IsIntegralQ x := by
  obtain ⟨s,t,hst⟩ := h
  have hstq : (s:ℚ)*(a:ℚ)+(t:ℚ)*(b:ℚ)=1 := by exact_mod_cast hst
  have hsum := integral_add _ _ (integral_int_mul s _ ha) (integral_int_mul t _ hb)
  have he : (s:ℚ)*((a:ℚ)*x)+(t:ℚ)*((b:ℚ)*x)=x := by
    calc
      _ = ((s:ℚ)*(a:ℚ)+(t:ℚ)*(b:ℚ))*x := by ring
      _ = x := by rw [hstq, one_mul]
  rwa [he] at hsum

/-- Four triple-count constraints: all rational coordinates agree modulo 1, and
each is in the lattice (1/3)Z. -/
theorem triple_hyperedge_torsion (a b c d : ℚ)
    (h1 : IsIntegralQ (a+b+c)) (h2 : IsIntegralQ (a+b+d))
    (h3 : IsIntegralQ (a+c+d)) (h4 : IsIntegralQ (b+c+d)) :
    IsIntegralQ (b-a) ∧ IsIntegralQ (c-a) ∧ IsIntegralQ (d-a) ∧ IsIntegralQ (3*a) := by
  have hb := integral_sub _ _ h4 h3
  have hc := integral_sub _ _ h4 h2
  have hd := integral_sub _ _ h4 h1
  have hbe : b+c+d-(a+c+d)=b-a := by ring
  have hce : b+c+d-(a+b+d)=c-a := by ring
  have hde : b+c+d-(a+b+c)=d-a := by ring
  rw [hbe] at hb
  rw [hce] at hc
  rw [hde] at hd
  have hthree := integral_sub _ _ (integral_sub _ _ h1 hb) hc
  have hh : a+b+c-(b-a)-(c-a)=3*a := by ring
  rw [hh] at hthree
  exact ⟨hb,hc,hd,hthree⟩

/-- A mass row coprime to the triple-incidence torsion eliminates thirds. -/
theorem triple_hyperedge_mass_integral (a b c d : ℚ) (wa wb wc wd : ℤ)
    (h1 : IsIntegralQ (a+b+c)) (h2 : IsIntegralQ (a+b+d))
    (h3 : IsIntegralQ (a+c+d)) (h4 : IsIntegralQ (b+c+d))
    (hm : IsIntegralQ ((wa:ℚ)*a+(wb:ℚ)*b+(wc:ℚ)*c+(wd:ℚ)*d))
    (hcop : IsCoprime (3:ℤ) (wa+wb+wc+wd)) :
    IsIntegralQ a ∧ IsIntegralQ b ∧ IsIntegralQ c ∧ IsIntegralQ d := by
  obtain ⟨hb,hc,hd,h3a⟩ := triple_hyperedge_torsion a b c d h1 h2 h3 h4
  have hs := integral_sub _ _ (integral_sub _ _ (integral_sub _ _ hm
    (integral_int_mul wb _ hb)) (integral_int_mul wc _ hc)) (integral_int_mul wd _ hd)
  have he : (wa:ℚ)*a+(wb:ℚ)*b+(wc:ℚ)*c+(wd:ℚ)*d-(wb:ℚ)*(b-a)-(wc:ℚ)*(c-a)-(wd:ℚ)*(d-a)=((wa+wb+wc+wd:ℤ):ℚ)*a := by push_cast; ring
  rw [he] at hs
  have ha := coprime_multiplier_integrality 3 (wa+wb+wc+wd) a hcop (by simpa using h3a) hs
  have aux (z : ℚ) (hz : IsIntegralQ (z-a)) : IsIntegralQ z := by
    have h := integral_add _ _ hz ha
    convert h using 1 <;> ring
  exact ⟨ha,aux b hb,aux c hc,aux d hd⟩

#print axioms coprime_multiplier_integrality
#print axioms triple_hyperedge_torsion
#print axioms triple_hyperedge_mass_integral
end Erdos287

namespace Erdos287
/-- Real arithmetic realization of the four triple rows in [20,35]. -/
theorem triple_hyperedge_divisor_fixture :
    ((List.range' 20 16).filter (fun d=>24273%d=0))=[27,29,31] ∧
    ((List.range' 20 16).filter (fun d=>20677%d=0))=[23,29,31] ∧
    ((List.range' 20 16).filter (fun d=>19251%d=0))=[23,27,31] ∧
    ((List.range' 20 16).filter (fun d=>18009%d=0))=[23,27,29] := by decide +kernel

theorem triple_hyperedge_mass_fixture (a b c d : ℚ)
    (h1 : IsIntegralQ (a+b+c)) (h2 : IsIntegralQ (a+b+d))
    (h3 : IsIntegralQ (a+c+d)) (h4 : IsIntegralQ (b+c+d))
    (hm : IsIntegralQ (330442912800*a+281488407200*b+262075413600*c+245167322400*d)) :
    IsIntegralQ a ∧ IsIntegralQ b ∧ IsIntegralQ c ∧ IsIntegralQ d := by
  apply triple_hyperedge_mass_integral a b c d 330442912800 281488407200 262075413600 245167322400 h1 h2 h3 h4
  · norm_num
    exact hm
  · refine ⟨?_,?_,?_⟩
    · exact -746116037333
    · exact 2
    · norm_num
#print axioms triple_hyperedge_divisor_fixture
#print axioms triple_hyperedge_mass_fixture
end Erdos287

namespace Erdos287
open scoped BigOperators
/-- Integer combinations of certified rows remain integral, with no restriction
on the size of the matrix or the signs of its entries. -/
theorem integral_finset_sum {ι : Type*} (S : Finset ι) (f : ι→ℚ)
    (h : ∀ i∈S, IsIntegralQ (f i)) : IsIntegralQ (∑ i∈S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact integral_add _ _ (h a (Finset.mem_insert_self a S))
      (ih (fun i hi=>h i (Finset.mem_insert_of_mem hi)))

theorem row_combination_integral {ι κ : Type*} (R : Finset ι) (C : Finset κ)
    (A : ι→κ→ℤ) (x : κ→ℚ) (v : ι→ℤ) (w : κ→ℤ)
    (h : ∀ i∈R, IsIntegralQ (∑ j∈C, (A i j:ℚ)*x j))
    (hc : ∀ j∈C, (∑ i∈R, v i*A i j)=w j) :
    IsIntegralQ (∑ j∈C, (w j:ℚ)*x j) := by
  have hsum := integral_finset_sum R (fun i => (v i:ℚ)*(∑ j∈C, (A i j:ℚ)*x j))
      (fun i hi=>integral_int_mul _ _ (h i hi))
  have he : (∑ i∈R, (v i:ℚ)*(∑ j∈C, (A i j:ℚ)*x j)) =
      ∑ j∈C, (w j:ℚ)*x j := by
    simp_rw [Finset.mul_sum, ←mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [←Finset.sum_mul]
    have hcast : (∑ i∈R, (v i:ℚ)*(A i j:ℚ))=(w j:ℚ) := by exact_mod_cast hc j hj
    rw [hcast]
  rwa [he] at hsum

/-- A pair of coprime row-span certificates isolates one coordinate.
This is a rational-integrality certificate without requiring Smith form
or computing any matrix inverse in Lean. -/
theorem two_row_span_certificates {ι κ : Type*} [DecidableEq κ]
    (R : Finset ι) (C : Finset κ) (A : ι→κ→ℤ) (x : κ→ℚ)
    (u v : ι→ℤ) (j : κ) (hj : j∈C) (a b : ℤ)
    (h : ∀ i∈R, IsIntegralQ (∑ k∈C, (A i k:ℚ)*x k))
    (hu : ∀ k∈C, (∑ i∈R, u i*A i k)=if k=j then a else 0)
    (hv : ∀ k∈C, (∑ i∈R, v i*A i k)=if k=j then b else 0)
    (hab : IsCoprime a b) : IsIntegralQ (x j) := by
  apply coprime_multiplier_integrality a b (x j) hab
  · have h1 := row_combination_integral R C A x u (fun k=>if k=j then a else 0) h hu
    simpa [apply_ite, ite_mul, Finset.sum_ite_eq',hj] using h1
  · have h1 := row_combination_integral R C A x v (fun k=>if k=j then b else 0) h hv
    simpa [apply_ite, ite_mul, Finset.sum_ite_eq',hj] using h1
#print axioms row_combination_integral
#print axioms two_row_span_certificates
end Erdos287
