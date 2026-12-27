import IntrinsicIntegerLattice
open scoped BigOperators
namespace Erdos287
variable {ι:Type*} [DecidableEq ι]

def integerEnvelopePrune (J:Finset ι) (m:ι→Finset ℤ) (r lo hi:ι→ℤ) (t:ℤ) (i:ι) : Finset ℤ :=
  (integerLatticePrune J m r t i).filter (fun x=>
    (∑ j∈J.erase i,lo j)≤t-x ∧ t-x≤∑ j∈J.erase i,hi j)

theorem integer_envelope_safe (J:Finset ι) (m:ι→Finset ℤ) (r x lo hi:ι→ℤ) (t:ℤ)
    (hx:∀ j∈J,x j∈m j) (hs:∑ j∈J,x j=t)
    (hl:∀ j∈J,∀ z∈m j,lo j≤z) (hu:∀ j∈J,∀ z∈m j,z≤hi j)
    (i:ι) (hiJ:i∈J) : x i∈integerEnvelopePrune J m r lo hi t i := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨integer_lattice_safe J m r x t hx hs i hiJ,?_⟩
  have h:=Finset.add_sum_erase J x hiJ
  have he:t-x i=∑ j∈J.erase i,x j:=by linarith
  rw [he]
  exact ⟨Finset.sum_le_sum (fun j hj=>hl j (Finset.mem_of_mem_erase hj) _ (hx j (Finset.mem_of_mem_erase hj))),
     Finset.sum_le_sum (fun j hj=>hu j (Finset.mem_of_mem_erase hj) _ (hx j (Finset.mem_of_mem_erase hj)))⟩

/-- A grid step g larger than the residual interval width allows at most
one possible integer value, even when g is zero (fixed complement). -/
theorem integer_lattice_unique (x y r:ℤ) (g:ℕ)
    (hx:(g:ℤ)∣x-r) (hy:(g:ℤ)∣y-r)
    (hsmall:|x-y|<(g:ℤ)) : x=y := by
  obtain ⟨u,hu⟩:=hx
  obtain ⟨v,hv⟩:=hy
  have he:x-y=(g:ℤ)*(u-v):=by linarith
  rw [he,abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤g)] at hsmall
  by_contra hne
  have huv:u-v≠0:=by intro h;apply hne;rw [h,mul_zero] at he;omega
  have habs:1≤|u-v|:=by rw [le_abs];omega
  nlinarith

#print axioms integer_envelope_safe
#print axioms integer_lattice_unique
end Erdos287
