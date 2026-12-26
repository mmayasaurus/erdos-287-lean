import Mathlib.Tactic
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.Data.Nat.Factorial.BigOperators
open scoped BigOperators
namespace Erdos287

def natDistance (x y:ℕ) : ℕ := (x-y)+(y-x)

/-- For arbitrary distinct positive sites, only the maximum prime valuation
is needed in the LCM. Every other valuation can be charged to its
distance from a site attaining that maximum. -/
theorem product_dvd_lcm_distance (S:Finset ℕ) (hS:∀ n∈S,0<n) :
    (∏ n∈S,n)∣S.lcm id * S.lcm (fun x=>∏ y∈S.erase x,natDistance x y) := by
  classical
  by_cases h0:S=∅
  · simp [h0]
  have hP:∀ x∈S,x≠0:=fun x hx=>(hS x hx).ne'
  have hd:∀ x∈S,∀ y∈S.erase x,natDistance x y≠0:=by
    intro x hx y hy
    have hn: y≠x:=(Finset.mem_erase.mp hy).1
    unfold natDistance
    omega
  have hprod:∀ x∈S,(∏ y∈S.erase x,natDistance x y)≠0:=fun x hx=>Finset.prod_ne_zero_iff.mpr (hd x hx)
  have hL:S.lcm id≠0:=Finset.lcm_ne_zero_iff.mpr hP
  have hR:S.lcm (fun x=>∏ y∈S.erase x,natDistance x y)≠0:=Finset.lcm_ne_zero_iff.mpr hprod
  apply (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr hP) (Nat.mul_ne_zero hL hR)).mp
  intro p
  rw [Nat.factorization_mul hL hR, Finsupp.add_apply]
  change (∏ x∈S, (fun n:ℕ=>n) x).factorization p ≤ (S.lcm (fun n:ℕ=>n)).factorization p + _
  rw [Finset.factorization_lcm hP,Finset.factorization_lcm hprod,Nat.factorization_prod_apply hP]
  by_cases hp:p.Prime
  · obtain ⟨x,hx,hmax⟩:=Finset.exists_max_image S (fun n=>n.factorization p) (Finset.nonempty_iff_ne_empty.mpr h0)
    have hle:∀ y∈S.erase x,y.factorization p≤(natDistance x y).factorization p:=by
      intro y hy
      have hyS: y∈S:=(Finset.mem_erase.mp hy).2
      have hpx:p^y.factorization p∣x:=(hp.pow_dvd_iff_le_factorization (hP x hx)).mpr (hmax y hyS)
      have hpy:p^y.factorization p∣y:=(hp.pow_dvd_iff_le_factorization (hP y hyS)).mpr le_rfl
      have hdiv:p^y.factorization p∣natDistance x y:=by
        unfold natDistance
        exact dvd_add (Nat.dvd_sub hpx hpy) (Nat.dvd_sub hpy hpx)
      exact (hp.pow_dvd_iff_le_factorization (hd x hx y hy)).mp hdiv
    have hs:=Finset.sum_le_sum hle
    rw [←Nat.factorization_prod_apply (hd x hx)] at hs
    rw [←Finset.sum_erase_add _ _ hx]
    exact (Nat.add_le_add hs le_rfl).trans (by
      rw [add_comm]
      exact Nat.add_le_add (Finset.le_sup (f:=fun n=>n.factorization p) hx) (Finset.le_sup (f:=fun z=>(∏ y∈S.erase z,natDistance z y).factorization p) hx))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
/-- A set of distinct distances bounded by k has product dividing k!. -/
theorem bounded_distance_product_dvd (S:Finset ℕ) (k:ℕ)
    (hS:∀ n∈S,0<n ∧ n≤k) : (∏ n∈S,n)∣k.factorial := by
  have hsub:S⊆(Finset.range k).image (fun i=>i+1):=by
    intro n hn
    obtain ⟨h1,h2⟩:=hS n hn
    exact Finset.mem_image.mpr ⟨n-1,Finset.mem_range.mpr (by omega),by omega⟩
  have h:=Finset.prod_dvd_prod_of_subset S ((Finset.range k).image (fun i=>i+1)) id hsub
  rw [Finset.prod_image (by intro a ha b hb he; change a+1=b+1 at he; omega)] at h
  simpa [Finset.prod_range_add_one_eq_factorial] using h

theorem distance_product_dvd_factorial (S:Finset ℕ) (a b x:ℕ)
    (hS:S⊆Finset.Icc a b) (hx:x∈S) :
    (∏ y∈S.erase x,natDistance x y)∣(b-a).factorial := by
  classical
  let L:=(S.erase x).filter (fun y=>y<x)
  let R:=(S.erase x).filter (fun y=>x<y)
  obtain ⟨hax,hxb⟩:=Finset.mem_Icc.mp (hS hx)
  have hpart:L∪R=S.erase x:=by
    ext y
    simp only [L,R,Finset.mem_union,Finset.mem_filter,Finset.mem_erase]
    constructor
    · tauto
    · rintro ⟨hne,hy⟩
      rcases lt_or_gt_of_ne hne with h|h
      · exact Or.inl ⟨⟨hne,hy⟩,h⟩
      · exact Or.inr ⟨⟨hne,hy⟩,h⟩
  have hdis:Disjoint L R:=Finset.disjoint_left.mpr (by
    intro y hy hy'
    have h1: y<x:=(Finset.mem_filter.mp hy).2
    have h2:x<y:=(Finset.mem_filter.mp hy').2
    omega)
  have h₁:(∏ y∈L,natDistance x y)∣(x-a).factorial:=by
    have hi:Set.InjOn (fun y=>natDistance x y) L:=by
      intro y hy z hz hh
      have h1: y<x:=(Finset.mem_filter.mp hy).2
      have h2: z<x:=(Finset.mem_filter.mp hz).2
      change natDistance x y=natDistance x z at hh
      unfold natDistance at hh; omega
    have hh:=bounded_distance_product_dvd (L.image (fun y=>natDistance x y)) (x-a) (by
      intro d hd
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hd
      have hyS:y∈S:=(Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).2
      have hyx:y<x:=(Finset.mem_filter.mp hy).2
      have hay:a≤y:=(Finset.mem_Icc.mp (hS hyS)).1
      unfold natDistance; omega)
    rw [Finset.prod_image hi] at hh
    exact hh
  have h₂:(∏ y∈R,natDistance x y)∣(b-x).factorial:=by
    have hi:Set.InjOn (fun y=>natDistance x y) R:=by
      intro y hy z hz hh
      have h1: x<y:=(Finset.mem_filter.mp hy).2
      have h2: x<z:=(Finset.mem_filter.mp hz).2
      change natDistance x y=natDistance x z at hh
      unfold natDistance at hh; omega
    have hh:=bounded_distance_product_dvd (R.image (fun y=>natDistance x y)) (b-x) (by
      intro d hd
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hd
      have hyS:y∈S:=(Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).2
      have hxy:x<y:=(Finset.mem_filter.mp hy).2
      have hyb:y≤b:=(Finset.mem_Icc.mp (hS hyS)).2
      unfold natDistance; omega)
    rw [Finset.prod_image hi] at hh
    exact hh
  rw [←hpart,Finset.prod_union hdis]
  have he:x-a+(b-x)=b-a:=by omega
  exact (Nat.mul_dvd_mul h₁ h₂).trans (by rw [←he]; exact Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem interval_product_dvd_lcm_factorial (S:Finset ℕ) (a b:ℕ)
    (ha:0<a) (hs:S⊆Finset.Icc a b) :
    (∏ n∈S,n)∣S.lcm id*(b-a).factorial := by
  have h:=product_dvd_lcm_distance S (fun n hn=>ha.trans_le (Finset.mem_Icc.mp (hs hn)).1)
  exact h.trans (Nat.mul_dvd_mul_left _ (Finset.lcm_dvd (fun x hx=>distance_product_dvd_factorial S a b x hs hx)))

#print axioms product_dvd_lcm_distance
#print axioms bounded_distance_product_dvd
#print axioms distance_product_dvd_factorial
#print axioms interval_product_dvd_lcm_factorial
end Erdos287
