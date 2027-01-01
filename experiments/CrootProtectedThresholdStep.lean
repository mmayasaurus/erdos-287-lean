import CrootProtectedRowPeeling
namespace Erdos287
open scoped BigOperators
noncomputable section
/-- Protected Croot-style trimming must pay an explicit local cost:
if only one neighbor of a removed site is missing, the row-removal
operation cannot preserve the gap rule. -/
theorem croot_row_deletion_closes_neighbor (A D:Finset ℕ) (a M n:ℕ)
    (hA:gapSafe A a M) (hn:n∈D) (hN:a<n∧n<M)
    (hg:gapSafe (A\D) a M):
    n-1∈A\D∧n+1∈A\D:=by
  have hno:n∉A\D:=fun h=>(Finset.mem_sdiff.mp h).2 hn
  have hleft:=hg.2.2 (n-1) (by omega) (by omega)
  have hr:=hg.2.2 n (by omega) hN.2
  have he:n-1+1=n:=by omega
  rw [he] at hleft
  exact ⟨hleft.resolve_right hno,hr.resolve_left hno⟩
/-- For interior-only deletions the protected-neighbor condition is
not just sufficient: it is precisely equivalent to preservation. -/
theorem croot_gap_trim_iff (A D:Finset ℕ) (a M:ℕ)
    (hg:gapSafe A a M) (hD:D⊆A)
    (ha:a∉D) (hM:M∉D) (hint:∀ n∈D,a<n∧n<M):
    gapSafe (A\D) a M ↔ ∀ n∈D,n-1∈A\D∧n+1∈A\D:=by
  constructor
  · intro hh n hn
    exact croot_row_deletion_closes_neighbor A D a M n hg hn (hint n hn) hh
  · intro hh
    exact croot_protected_union_deletion A D a M hg hD ha hM
      (fun n hn=>⟨(hint n hn).1,(hint n hn).2,(hh n hn).1,(hh n hn).2⟩)
#print axioms croot_row_deletion_closes_neighbor
#print axioms croot_gap_trim_iff
end
end Erdos287
