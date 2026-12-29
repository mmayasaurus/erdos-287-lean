import CompactProtectedGeometry
namespace Erdos287
/-- A finite grid condition which excludes two consecutive sites
cannot hold for any gap-safe selection spanning those sites.
This reduces combining row obstructions to elementary geometry. -/
theorem grid_contact_logic (S:Finset ℕ) (a M x:ℕ) (P:Prop)
    (hg:compactGapSafe S a M) (hx:a≤x ∧ x<M)
    (h1:P→x∉S) (h2:P→x+1∉S) : ¬P := by
  intro h
  exact (hg.2.2 x hx.1 hx.2).elim (h1 h) (h2 h)
#print axioms grid_contact_logic
end Erdos287
