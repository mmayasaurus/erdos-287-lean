import IntegerLatticeRationalBridge
open scoped BigOperators
namespace Erdos287
variable {ι:Type*} [DecidableEq ι]

def integerLatticeStep (J:Finset ι) (r lo hi:ι→ℤ) (t:ℤ) (m:ι→Finset ℤ) (i:ι) : ι→Finset ℤ :=
    fun j=>if j=i then integerEnvelopePrune J m r lo hi t i else m j
def integerLatticeSweep (J:Finset ι) (r lo hi:ι→ℤ) (t:ℤ) (m:ι→Finset ℤ) (rows:List ι) : ι→Finset ℤ :=
    rows.foldl (integerLatticeStep J r lo hi t) m

theorem integer_lattice_step_shrinks (J:Finset ι) (r lo hi:ι→ℤ) (t:ℤ) (m:ι→Finset ℤ) (i:ι) :
    ∀ j,integerLatticeStep J r lo hi t m i j⊆m j := by
  intro j
  by_cases he:j=i
  · subst j
    simp only [integerLatticeStep,if_pos rfl]
    exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  · simp [integerLatticeStep,he]

theorem integer_lattice_sweep_shrinks (J:Finset ι) (r lo hi:ι→ℤ) (t:ℤ) (m:ι→Finset ℤ) (rows:List ι) :
    ∀ j,integerLatticeSweep J r lo hi t m rows j⊆m j := by
  induction rows generalizing m with
  | nil=>intro j;exact Finset.Subset.refl _
  | cons i rows ih=>intro j;exact (ih _ j).trans (integer_lattice_step_shrinks J r lo hi t m i j)

theorem integer_lattice_sweep_safe (J:Finset ι) (r x lo hi:ι→ℤ) (t:ℤ) (m:ι→Finset ℤ) (rows:List ι)
    (hx:∀ j∈J,x j∈m j) (hs:∑ j∈J,x j=t)
    (hl:∀ j∈J,∀ z∈m j,lo j≤z) (hu:∀ j∈J,∀ z∈m j,z≤hi j):
    ∀ j∈J,x j∈integerLatticeSweep J r lo hi t m rows j := by
  induction rows generalizing m with
  | nil=>exact hx
  | cons i rows ih=>
    let n:=integerLatticeStep J r lo hi t m i
    have hn:∀ j∈J,x j∈n j:=by
      intro j hj
      by_cases he:j=i
      · subst j
        simpa [n,integerLatticeStep] using integer_envelope_safe J m r x lo hi t hx hs hl hu i hj
      · simpa [n,integerLatticeStep,he] using hx j hj
    have hsub:∀ j,n j⊆m j:=integer_lattice_step_shrinks J r lo hi t m i
    exact ih n hn (fun j hj z hz=>hl j hj z (hsub j hz))
      (fun j hj z hz=>hu j hj z (hsub j hz))

#print axioms integer_lattice_sweep_shrinks
#print axioms integer_lattice_sweep_safe
end Erdos287
