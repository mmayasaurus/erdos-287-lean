import CrootHighRowGridUnion
namespace Erdos287
open scoped BigOperators
noncomputable section
def crootDeleteUnion : List (Finset ℕ) → Finset ℕ
  | [] => ∅
  | A::L => A∪crootDeleteUnion L

/-- A recursively checkable certificate charges the genuinely new part
of each row relative to the already-certified suffix. -/
def crootGridTrace (K:ℕ) : List (Finset ℕ) → Prop
  | [] => True
  | A::L => (crootMass (A\crootDeleteUnion L)).den∣K ∧ crootGridTrace K L

theorem croot_grid_trace_sound (K:ℕ) (L:List (Finset ℕ))
    (h:crootGridTrace K L):(crootMass (crootDeleteUnion L)).den∣K:=by
  induction L with
  | nil => simp [crootDeleteUnion,crootMass]
  | cons A L ih =>
    have hh:(crootMass (crootDeleteUnion L∪A)).den∣K:=
      croot_new_sites_grid (crootDeleteUnion L) A K (ih h.2) h.1
    simpa [crootDeleteUnion,Finset.union_comm] using hh
theorem croot_grid_trace_remove (S:Finset ℕ) (L:List (Finset ℕ)) (a M K:ℕ)
    (hg:gapSafe S a M) (hsub:crootDeleteUnion L⊆S)
    (hprotect:∀ n∈crootDeleteUnion L,a<n∧n<M∧n-1∈S\crootDeleteUnion L∧n+1∈S\crootDeleteUnion L)
    (hS:(crootMass S).den∣K) (h:crootGridTrace K L):
    gapSafe (S\crootDeleteUnion L) a M ∧ (crootMass (S\crootDeleteUnion L)).den∣K:=by
  refine ⟨croot_protected_union_deletion S (crootDeleteUnion L) a M hg hsub
    (fun hn=>lt_irrefl _ (hprotect a hn).1)
    (fun hn=>lt_irrefl _ (hprotect M hn).2.1) hprotect,?_⟩
  have he:crootMass (S\crootDeleteUnion L)=crootMass S-crootMass (crootDeleteUnion L):=
    croot_protected_union_mass S (crootDeleteUnion L) hsub
  rw [he]
  exact croot_grid_sub hS (croot_grid_trace_sound K L h)
#print axioms croot_grid_trace_sound
#print axioms croot_grid_trace_remove
end
end Erdos287
