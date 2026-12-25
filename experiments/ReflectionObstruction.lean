module
public import Mathlib.Tactic
public import SplitDenominators
@[expose] public section
open scoped BigOperators
namespace Erdos287

/-- A reflected pair contributes a multiple of P after clearing
against any common denominator L coprime to P. -/
theorem reflected_pair_cancels (P T L d e : ℕ)
    (hP : P∣T) (hT : d+e=T)
    (hd : d∣L) (he : e∣L) (hcop : P.Coprime (d*e)) :
    P∣L/d+L/e := by
  have hx : (d*e)*(L/d+L/e)=T*L := by
    rw [Nat.mul_add]
    calc
      d*e*(L/d)+d*e*(L/e) = e*(L/d*d)+d*(L/e*e) := by ring
      _ = T*L := by rw [Nat.div_mul_cancel hd,Nat.div_mul_cancel he,←Nat.add_mul,Nat.add_comm e d,hT]
  apply hcop.dvd_of_dvd_mul_left
  rw [hx]
  exact dvd_mul_of_dvd_left hP _

/-- At a prime endpoint sum T, an unmatched singleton d in a
reflection-cancelled sum-one list must be congruent to 1. -/
theorem reflected_single_forces_one (P L d R : ℕ)
    (_hP : 1<P) (hcop : P.Coprime L)
    (hd : d∣L) (hR : P∣R)
    (hs : L/d+R=L) : P∣d-1 := by
  have h : P∣d*R := dvd_mul_of_dvd_right hR _
  have hm := congrArg (fun z : ℕ=>d*z) hs
  rw [Nat.mul_add,Nat.mul_div_cancel' hd] at hm
  have hh : d*R=L*(d-1) := by
    calc
      _ = d*L-L := by omega
      _ = L*(d-1) := by rw [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_comm L d]
  rw [hh] at h
  exact hcop.dvd_of_dvd_mul_left h

theorem reflected_single_impossible (P L d R : ℕ)
    (hP : 1<P) (hcop : P.Coprime L)
    (hd : d∣L) (hR : P∣R) (hlo : 1<d) (hhi : d<P) :
    L/d+R≠L := by
  intro hs
  have h := reflected_single_forces_one P L d R hP hcop hd hR hs
  have hh := Nat.le_of_dvd (by omega : 0<d-1) h
  omega

/-- Sum over any number of reflected pairs of integers with
unit numerators. The pairs need not be consecutive sites. -/
def reflectWeight (L : ℕ) (Q : List (ℕ×ℕ)) : ℕ :=
  (Q.map (fun z=>L/z.1+L/z.2)).sum

theorem reflectWeight_divides (P T L : ℕ) (Q : List (ℕ×ℕ))
    (hP : P∣T)
    (hQ : ∀ z∈Q,z.1+z.2=T ∧ z.1∣L ∧ z.2∣L ∧ P.Coprime (z.1*z.2)) :
    P∣reflectWeight L Q := by
  induction Q with
  | nil => simp [reflectWeight]
  | cons z Q ih =>
    have hz := hQ z (by simp)
    exact Nat.dvd_add (reflected_pair_cancels P T L z.1 z.2 hP hz.1 hz.2.1 hz.2.2.1 hz.2.2.2)
      (ih (fun w hw=>hQ w (by simp [hw])))

/-- The residual reflected pairs cannot alone sum to the target
if the clearing denominator is coprime to a nontrivial modulus. -/
theorem reflectWeight_not_target (P T L : ℕ) (Q : List (ℕ×ℕ))
    (hp : 1<P) (hc : P.Coprime L) (hP : P∣T)
    (hQ : ∀ z∈Q,z.1+z.2=T ∧ z.1∣L ∧ z.2∣L ∧ P.Coprime (z.1*z.2)) :
    reflectWeight L Q≠L := by
  intro he
  have h := reflectWeight_divides P T L Q hP hQ
  rw [he] at h
  have hg := Nat.gcd_eq_left h
  change P.gcd L=1 at hc
  rw [hg] at hc
  omega

#print axioms reflected_pair_cancels
#print axioms reflected_single_impossible
#print axioms reflectWeight_divides
#print axioms reflectWeight_not_target
end Erdos287

namespace Erdos287
/-- If the reflection center T is prime and all paired sites lie
strictly between 1 and T, the canonical clearing denominator
may be chosen as the product of the sites, which is coprime to T.
In particular a paired list with at most one unmatched positive
site cannot sum to one. -/
theorem prime_reflect_list_exclusion (T : ℕ) (Q : List (ℕ×ℕ)) (d : ℕ)
    (hp : T.Prime)
    (hQ : ∀ z∈Q,0<z.1 ∧ 0<z.2 ∧ z.1+z.2=T)
    (hd : 1<d ∧ d<T) :
    unitSum (d::(Q.flatMap (fun z=>[z.1,z.2])))≠1 := by
  let A := d::(Q.flatMap (fun z=>[z.1,z.2]))
  let L := denom A
  have hA : ∀ x∈A,0<x ∧ x<T := by
    intro x hx
    simp only [A,List.mem_cons,List.mem_flatMap,List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|⟨z,hz,hx⟩
    · omega
    · have hz' := hQ z hz
      rcases hx with rfl|rfl <;> omega
  have hLcop : T.Coprime L := by
    have helper : ∀ B : List ℕ,(∀ x∈B,0<x∧x<T) → T.Coprime (denom B) := by
      intro B
      induction B with
      | nil => simp [denom]
      | cons x B ih =>
        intro h
        have hx := h x (by simp)
        have hcp : T.Coprime x := hp.coprime_iff_not_dvd.mpr
          (fun hh=> (not_le_of_gt hx.2) (Nat.le_of_dvd hx.1 hh))
        simp only [denom]
        exact hcp.mul_right (ih (fun y hy=>h y (by simp [hy])))
    exact helper A hA
  have hdiv : ∀ x∈A,x∣L := by
    intro x hx
    have helper : ∀ B : List ℕ, ∀ x∈B,x∣denom B := by
      intro B
      induction B with
      | nil => simp
      | cons y B ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hh
        · exact dvd_mul_right _ _
        · exact dvd_mul_of_dvd_right (ih x hh) _
    exact helper A x hx
  have hr : T∣reflectWeight L Q := by
    apply reflectWeight_divides T T L Q (dvd_refl T)
    intro z hz
    have ha := hQ z hz
    have hx : z.1∈A := by exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨z,hz,by simp⟩)
    have hy : z.2∈A := by exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨z,hz,by simp⟩)
    refine ⟨ha.2.2,hdiv z.1 hx,hdiv z.2 hy,?_⟩
    exact (hLcop.of_dvd_right (hdiv _ hx)).mul_right (hLcop.of_dvd_right (hdiv _ hy))
  intro hs
  have hcleared := sum_div_eq_of_cleared L A (fun x hx=>(hA x hx).1) hdiv
    ((unitSum_one_iff A (fun x hx=>(hA x hx).1)).mp hs)
  have helper : ∀ (Z : List (ℕ×ℕ)) (N : ℕ),
      ((Z.flatMap (fun z=>[z.1,z.2])).map (fun x=>N/x)).sum=reflectWeight N Z := by
    intro Z N
    induction Z with
    | nil => simp [reflectWeight]
    | cons z Z ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      change N/z.1+(N/z.2+0)+((Z.flatMap (fun z=>[z.1,z.2])).map (fun x=>N/x)).sum =
        N/z.1+N/z.2+reflectWeight N Z
      rw [ih]
      omega
  have hR := helper Q L
  change L/d+((Q.flatMap (fun z=>[z.1,z.2])).map (fun x=>L/x)).sum=L at hcleared
  rw [hR] at hcleared
  exact reflected_single_impossible T L d (reflectWeight L Q) hp.one_lt hLcop (hdiv _ (by simp [A])) hr hd.1 hd.2 hcleared

#print axioms prime_reflect_list_exclusion
end Erdos287

namespace Erdos287
/-- Direct prime reflection exclusion, with no unmatched site.
This is the usual rational sum statement rather than a supplied
clearing congruence. -/
theorem prime_reflect_pairs_exclusion (T : ℕ) (Q : List (ℕ×ℕ))
    (hp : T.Prime)
    (hQ : ∀ z∈Q,0<z.1 ∧ 0<z.2 ∧ z.1+z.2=T) :
    unitSum (Q.flatMap (fun z=>[z.1,z.2]))≠1 := by
  let A := Q.flatMap (fun z=>[z.1,z.2])
  let L := denom A
  have hA : ∀ x∈A,0<x∧x<T := by
    intro x hx
    obtain ⟨z,hz,hx⟩ := List.mem_flatMap.mp hx
    have h := hQ z hz
    simp at hx
    rcases hx with rfl|rfl <;> omega
  have hcop : T.Coprime L := by
    have helper : ∀ B : List ℕ,(∀ x∈B,0<x∧x<T)→ T.Coprime (denom B) := by
      intro B
      induction B with
      | nil => simp [denom]
      | cons x B ih =>
        intro h
        have hx := h x (by simp)
        have hcp : T.Coprime x := hp.coprime_iff_not_dvd.mpr
          (fun hh=> (not_le_of_gt hx.2) (Nat.le_of_dvd hx.1 hh))
        simp only [denom]
        exact hcp.mul_right (ih (fun y hy=>h y (by simp [hy])))
    exact helper A hA
  have hdiv : ∀ x∈A,x∣L := by
    have helper : ∀ B : List ℕ,∀ x∈B,x∣denom B := by
      intro B
      induction B with
      | nil => simp
      | cons y B ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hh
        · exact dvd_mul_right _ _
        · exact dvd_mul_of_dvd_right (ih x hh) _
    exact helper A
  have hQ' : ∀ z∈Q,z.1+z.2=T ∧ z.1∣L ∧ z.2∣L ∧ T.Coprime (z.1*z.2) := by
    intro z hz
    have ha := hQ z hz
    have hx : z.1∈A := List.mem_flatMap.mpr ⟨z,hz,by simp⟩
    have hy : z.2∈A := List.mem_flatMap.mpr ⟨z,hz,by simp⟩
    exact ⟨ha.2.2,hdiv _ hx,hdiv _ hy,
      (hcop.of_dvd_right (hdiv _ hx)).mul_right (hcop.of_dvd_right (hdiv _ hy))⟩
  intro hs
  have hcleared := sum_div_eq_of_cleared L A (fun x hx=>(hA x hx).1) hdiv
    ((unitSum_one_iff A (fun x hx=>(hA x hx).1)).mp hs)
  have helper : ∀ (Z : List (ℕ×ℕ)) (N : ℕ),
      ((Z.flatMap (fun z=>[z.1,z.2])).map (fun x=>N/x)).sum=reflectWeight N Z := by
    intro Z N
    induction Z with
    | nil => simp [reflectWeight]
    | cons z Z ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      change N/z.1+(N/z.2+0)+((Z.flatMap (fun z=>[z.1,z.2])).map (fun x=>N/x)).sum =
        N/z.1+N/z.2+reflectWeight N Z
      rw [ih]
      omega
  have hR := helper Q L
  exact reflectWeight_not_target T T L Q hp.one_lt hcop (dvd_refl T) hQ' (hR.symm.trans hcleared)
#print axioms prime_reflect_pairs_exclusion
end Erdos287
