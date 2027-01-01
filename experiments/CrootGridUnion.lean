import CrootIndependentRowUnion
import SharedGridFamilyPeeling
namespace Erdos287
open scoped BigOperators
noncomputable section
def crootMass (A:Finset ℕ):ℚ:=∑ n∈A,(1:ℚ)/n

theorem croot_grid_add {x y:ℚ} {K:ℕ} (hx:x.den∣K) (hy:y.den∣K):
    (x+y).den∣K:=(Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd hx hy)
theorem croot_grid_sub {x y:ℚ} {K:ℕ} (hx:x.den∣K) (hy:y.den∣K):
    (x-y).den∣K:=(Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd hx hy)

/-- Individually neutral deletions can have nonneutral overlap.
The overlap is exactly the obstruction to union neutrality. -/
theorem croot_union_grid_iff (A B:Finset ℕ) (K:ℕ)
    (hA:(crootMass A).den∣K) (hB:(crootMass B).den∣K):
    (crootMass (A∪B)).den∣K ↔ (crootMass (A∩B)).den∣K:=by
  have h:crootMass (A∪B)+crootMass (A∩B)=crootMass A+crootMass B:=by
    unfold crootMass
    exact Finset.sum_union_inter
  have hs:=croot_grid_add hA hB
  constructor
  · intro hu
    have he:crootMass (A∩B)=crootMass A+crootMass B-crootMass (A∪B):=by linarith
    rw [he]
    exact croot_grid_sub hs hu
  · intro hi
    have he:crootMass (A∪B)=crootMass A+crootMass B-crootMass (A∩B):=by linarith
    rw [he]
    exact croot_grid_sub hs hi

/-- Correct sequential accounting: only newly deleted sites are charged
against the common arithmetic grid. -/
theorem croot_new_sites_grid (A B:Finset ℕ) (K:ℕ)
    (hA:(crootMass A).den∣K) (hB:(crootMass (B\A)).den∣K):
    (crootMass (A∪B)).den∣K:=by
  have hd:Disjoint A (B\A):=Finset.disjoint_left.mpr (fun n hn hm=>(Finset.mem_sdiff.mp hm).2 hn)
  have he:A∪(B\A)=A∪B:=by ext n; simp
  have h:crootMass (A∪B)=crootMass A+crootMass (B\A):=by
    unfold crootMass
    rw [←he,Finset.sum_union hd]
  rw [h]
  exact croot_grid_add hA hB

/-- A union of protected row deletions preserves both geometry and the
desired reduced denominator grid if each newly removed portion does. -/
theorem croot_remove_two_grid_rows (S A B:Finset ℕ) (a M K:ℕ)
    (hg:gapSafe S a M) (hsub:A∪B⊆S)
    (hprotect:∀ n∈A∪B,a<n∧n<M∧n-1∈S\(A∪B)∧n+1∈S\(A∪B))
    (hS:(crootMass S).den∣K) (hA:(crootMass A).den∣K)
    (hB:(crootMass (B\A)).den∣K):
    gapSafe (S\(A∪B)) a M ∧ (crootMass (S\(A∪B))).den∣K:=by
  refine ⟨croot_protected_union_deletion S (A∪B) a M hg hsub
    (fun h=>lt_irrefl _ (hprotect a h).1)
    (fun h=>lt_irrefl _ (hprotect M h).2.1) hprotect,?_⟩
  have he:crootMass (S\(A∪B))=crootMass S-crootMass (A∪B):=
    croot_protected_union_mass S (A∪B) hsub
  rw [he]
  exact croot_grid_sub hS (croot_new_sites_grid A B K hA hB)
#print axioms croot_union_grid_iff
#print axioms croot_new_sites_grid
#print axioms croot_remove_two_grid_rows
end
end Erdos287
