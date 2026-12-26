import ActualHighPrimeNormalization
import ActualPeeledSparsity
open scoped BigOperators
namespace Erdos287

def ordinaryRowCofactors (A:Finset ℕ) (p:ℕ) : Finset ℕ :=
  (A.filter (fun n=>p∣n)).image (fun n=>n/p)

theorem ordinary_row_image_mem (A:Finset ℕ) (p j:ℕ) (hp:0<p) :
    j∈ordinaryRowCofactors A p ↔ p*j∈A := by
  classical
  constructor
  · intro h
    obtain ⟨n,hn,he⟩ := Finset.mem_image.mp h
    obtain ⟨hnA,hd⟩ := Finset.mem_filter.mp hn
    have hh := Nat.div_mul_cancel hd
    rw [he] at hh
    rw [Nat.mul_comm,hh]
    exact hnA
  · intro h
    exact Finset.mem_image.mpr ⟨p*j,Finset.mem_filter.mpr ⟨h,dvd_mul_right _ _⟩,
      by rw [Nat.mul_comm p j,Nat.mul_div_cancel _ hp]⟩

theorem ordinary_row_cofactor_bounds (A:Finset ℕ) (M p:ℕ) (hp:p.Prime)
    (hh:M<p*p) (hA:∀ n∈A,0<n ∧ n≤M) :
    ∀ j∈ordinaryRowCofactors A p,0<j ∧ j≤M/p ∧ j.Coprime p := by
  intro j hj
  have hn := hA _ ((ordinary_row_image_mem A p j hp.pos).mp hj)
  have hj0 : 0<j := by
    by_contra! h
    have hz : j=0 := by omega
    rw [hz,mul_zero] at hn
    omega
  have hbound : j≤M/p := (Nat.le_div_iff_mul_le hp.pos).2 (by simpa [Nat.mul_comm] using hn.2)
  have hjp : j<p := by
    by_contra! h
    have h' := Nat.mul_le_mul_left p h
    omega
  refine ⟨hj0,hbound,?_⟩
  exact hp.coprime_iff_not_dvd.mpr (fun h=>by have hh:=Nat.le_of_dvd hj0 h;omega) |>.symm

/-- The sum of cleared weights on any mask reduces to a common
    unit times the inverse-cofactor row sum. -/
theorem ordinary_row_sum (A:Finset ℕ) (D M p:ℕ) [Fact p.Prime]
    (hpD:p∣D) (hh:M<p*p) (hA:∀ n∈A,0<n ∧ n≤M ∧ n∣D) :
    (∑ n∈A,((D/n:ℕ):ZMod p))=
      ((D/p:ℕ):ZMod p)*(∑ j∈ordinaryRowCofactors A p,(j:ZMod p)⁻¹) := by
  classical
  let F := A.filter (fun n=>p∣n)
  have hp : p.Prime := Fact.out
  have hsplit := Finset.sum_filter_add_sum_filter_not A (fun n=>p∣n) (fun n=>((D/n:ℕ):ZMod p))
  have hz : ∑ n∈A.filter (fun n=>¬p∣n),((D/n:ℕ):ZMod p)=0 := by
    apply Finset.sum_eq_zero
    intro n hn
    exact high_weight_zero D p n hpD (hA n (Finset.mem_filter.mp hn).1).1
      (hA n (Finset.mem_filter.mp hn).1).2.2 (Finset.mem_filter.mp hn).2
  rw [hz,add_zero] at hsplit
  rw [←hsplit,Finset.mul_sum]
  have hmap : Set.InjOn (fun n:ℕ=>n/p) F := by
    intro a ha b hb he
    have ha' := Nat.div_mul_cancel (Finset.mem_filter.mp ha).2
    have hb' := Nat.div_mul_cancel (Finset.mem_filter.mp hb).2
    change a/p=b/p at he
    rw [he] at ha'
    exact ha'.symm.trans hb'
  change (∑ n∈F,((D/n:ℕ):ZMod p))=
    ∑ j∈F.image (fun n=>n/p),((D/p:ℕ):ZMod p)*(j:ZMod p)⁻¹
  rw [Finset.sum_image hmap]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hnA,hnd⟩ := Finset.mem_filter.mp hn
  have hdiv := Nat.div_mul_cancel hnd
  have hj : 0<n/p := by
    by_contra! h
    have h0 : n/p=0 := Nat.eq_zero_of_le_zero h
    rw [h0,zero_mul] at hdiv
    have := (hA n hnA).1
    omega
  have hjp : n/p<p := by
    by_contra! h
    have hh' := Nat.mul_le_mul_right p h
    have hnM := (hA n hnA).2.1
    omega
  have he : p*(n/p)=n := by simpa [Nat.mul_comm] using hdiv
  have h := high_weight_inverse D p (n/p) hpD hj hjp (by rw [he]; exact (hA n hnA).2.2)
  rwa [he] at h

/-- Equal passing cleared sums yield an actual inverse-row equality
    on the signed difference, with no assumed weight normalization. -/
theorem ordinary_row_signed_transfer (A B:Finset ℕ) (M p K:ℕ) [Fact p.Prime]
    (hpM:p≤M) (hh:M<p*p) (hpK:p∣K)
    (hA:∀ n∈A,0<n ∧ n≤M) (hB:∀ n∈B,0<n ∧ n≤M)
    (hpass:(∑ n∈A,Nat.lcmUpto M/n)%K=(∑ n∈B,Nat.lcmUpto M/n)%K) :
    (∑ j∈ordinaryRowCofactors (B\A) p,(j:ZMod p)⁻¹)=
    (∑ j∈ordinaryRowCofactors (A\B) p,(j:ZMod p)⁻¹) := by
  classical
  let D := Nat.lcmUpto M
  have hp : p.Prime := Fact.out
  obtain ⟨hpD,hunit⟩ := high_prime_lcm_complement M p hp hpM hh
  have hunit' : ((D/p:ℕ):ZMod p)≠0 := fun h=>hunit ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hmod : (∑ n∈A,D/n) ≡ (∑ n∈B,D/n) [MOD p] := Nat.ModEq.of_dvd hpK hpass
  have hcast : (∑ n∈A,((D/n:ℕ):ZMod p))=(∑ n∈B,((D/n:ℕ):ZMod p)) := by
    rw [←Nat.cast_sum,←Nat.cast_sum]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod
  have hab : A∩B⊆A := Finset.inter_subset_left
  have hba : A∩B⊆B := Finset.inter_subset_right
  have ha := Finset.sum_sdiff (f:=fun n=>((D/n:ℕ):ZMod p)) hab
  have hb := Finset.sum_sdiff (f:=fun n=>((D/n:ℕ):ZMod p)) hba
  have heA : A\(A∩B)=A\B := by ext n; simp
  have heB : B\(A∩B)=B\A := by ext n; simp
  rw [heA] at ha
  rw [heB] at hb
  have hdiff : ∑ n∈B\A,((D/n:ℕ):ZMod p)=∑ n∈A\B,((D/n:ℕ):ZMod p) := by
    apply add_right_cancel (b:=∑ n∈A∩B,((D/n:ℕ):ZMod p))
    exact hb.trans (hcast.symm.trans ha.symm)
  have hd (n:ℕ) (hn:0<n ∧ n≤M) : n∣D :=
    Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hn.1,hn.2⟩)
  rw [ordinary_row_sum (B\A) D M p hpD hh (fun n hn=>⟨(hB n (Finset.mem_sdiff.mp hn).1).1,
      (hB n (Finset.mem_sdiff.mp hn).1).2,hd n (hB n (Finset.mem_sdiff.mp hn).1)⟩),
    ordinary_row_sum (A\B) D M p hpD hh (fun n hn=>⟨(hA n (Finset.mem_sdiff.mp hn).1).1,
      (hA n (Finset.mem_sdiff.mp hn).1).2,hd n (hA n (Finset.mem_sdiff.mp hn).1)⟩)] at hdiff
  exact mul_left_cancel₀ hunit' hdiff
#print axioms ordinary_row_image_mem
#print axioms ordinary_row_cofactor_bounds
#print axioms ordinary_row_sum
#print axioms ordinary_row_signed_transfer
end Erdos287
