import AffineMassFixedPoint
open scoped BigOperators
namespace Erdos287

/-- Integer lattice of a row's mass differences after clearing a shared
denominator; unlike a denominator-only grid this detects steps >1. -/
def integerDifferenceStep (m:Finset ℤ) (r:ℤ) : ℕ :=
    m.gcd (fun x=>(x-r).natAbs)

theorem int_step_difference_dvd (m:Finset ℤ) (r x:ℤ) (hx:x∈m) :
    (integerDifferenceStep m r:ℤ)∣x-r := by
  have h:integerDifferenceStep m r∣(x-r).natAbs:=Finset.gcd_dvd hx
  exact Int.natCast_dvd.mpr h

theorem int_step_rebase_dvd (m:Finset ℤ) (r s:ℤ) (hs:s∈m):
    integerDifferenceStep m r∣integerDifferenceStep m s := by
  unfold integerDifferenceStep
  apply Finset.dvd_gcd
  intro x hx
  have ha:=int_step_difference_dvd m r x hx
  have hb:=int_step_difference_dvd m r s hs
  have he:x-s=(x-r)-(s-r):=by ring
  have h:=dvd_sub ha hb
  rw [←he] at h
  exact Int.natCast_dvd.mp h

theorem int_step_ref_invariant (m:Finset ℤ) (r s:ℤ) (hr:r∈m) (hs:s∈m):
    integerDifferenceStep m r=integerDifferenceStep m s :=
  Nat.dvd_antisymm (int_step_rebase_dvd m r s hs) (int_step_rebase_dvd m s r hr)

theorem int_step_restrict (m n:Finset ℤ) (r s:ℤ) (hn:n⊆m) (hs:s∈n) :
    integerDifferenceStep m r∣integerDifferenceStep n s := by
  exact (int_step_rebase_dvd m r s (hn hs)).trans
    (by unfold integerDifferenceStep
        exact Finset.gcd_mono hn)
variable {ι:Type*} [DecidableEq ι]

def complementaryStep (J:Finset ι) (m:ι→Finset ℤ) (r:ι→ℤ) (i:ι) : ℕ :=
    (J.erase i).gcd (fun j=>integerDifferenceStep (m j) (r j))

def integerLatticePrune (J:Finset ι) (m:ι→Finset ℤ) (r:ι→ℤ) (t:ℤ) (i:ι) : Finset ℤ :=
    (m i).filter (fun x=>(complementaryStep J m r i:ℤ)∣t-x-∑ j∈J.erase i,r j)

theorem integer_lattice_safe (J:Finset ι) (m:ι→Finset ℤ) (r x:ι→ℤ) (t:ℤ)
    (hx:∀ j∈J,x j∈m j) (hs:∑ j∈J,x j=t) (i:ι) (hi:i∈J):
    x i∈integerLatticePrune J m r t i := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨hx i hi,?_⟩
  have he:t-x i-(∑ j∈J.erase i,r j)=∑ j∈J.erase i,(x j-r j):=by
    rw [Finset.sum_sub_distrib]
    have h:=Finset.add_sum_erase J x hi
    linarith
  rw [he]
  apply Finset.dvd_sum
  intro j hj
  have hd:complementaryStep J m r i∣integerDifferenceStep (m j) (r j):=Finset.gcd_dvd hj
  exact (Int.natCast_dvd_natCast.mpr hd).trans (int_step_difference_dvd _ _ _ (hx j (Finset.mem_of_mem_erase hj)))

theorem integer_lattice_mono (J:Finset ι) (m n:ι→Finset ℤ) (r:ι→ℤ) (t:ℤ) (i:ι)
    (h:∀ j∈J,n j⊆m j) (hi:i∈J):
    integerLatticePrune J n r t i⊆integerLatticePrune J m r t i := by
  intro x hx
  have hh:=Finset.mem_filter.mp hx
  apply Finset.mem_filter.mpr
  refine ⟨h i hi hh.1,?_⟩
  have hD:complementaryStep J m r i∣complementaryStep J n r i:=by
    unfold complementaryStep
    apply Finset.dvd_gcd
    intro j hj
    exact (Finset.gcd_dvd (f:=fun j=>integerDifferenceStep (m j) (r j)) hj).trans
      (Finset.gcd_mono (h j (Finset.mem_of_mem_erase hj)))
  exact (Int.natCast_dvd_natCast.mpr hD).trans hh.2

#print axioms int_step_ref_invariant
#print axioms int_step_restrict
#print axioms integer_lattice_safe
#print axioms integer_lattice_mono
end Erdos287
