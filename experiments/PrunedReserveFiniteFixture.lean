import SparseHaloCapacity
open scoped BigOperators
namespace Erdos287

/-- Example of the actual terminal-grid obstruction: with K=2,
p=101 and M=300, a half-integral reciprocal sum cannot retain
202. A complete reserve of all even sites cannot pass. -/
theorem reserve202_forbidden (S:Finset ℕ)
    (hS:∀ n∈S,0<n∧n≤300) (hg:(gridMass S).den∣2):
    202∉S:=by
  exact complete_reserve_grid_obstruction S 100 300 2 101 (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide +kernel) hS hg

theorem reserve202_neighbors (S:Finset ℕ) (hS:∀ n∈S,0<n∧n≤300)
    (hg:(gridMass S).den∣2) (hgap:gapSafe S 100 300):
    201∈S∧203∈S:=by
  have h:=reserve202_forbidden S hS hg
  exact ⟨(hgap.2.2 201 (by decide) (by decide)).resolve_right h,
    (hgap.2.2 202 (by decide) (by decide)).resolve_left h⟩

/-- The same actual grid forces many omissions at neighboring
prime rows: a collision can exclude a terminal-grid baseline
independently of whether its target equals one. -/
theorem terminal_grid_gap_fixture (S:Finset ℕ)
    (hS:∀ n∈S,0<n∧n≤300) (hg:(gridMass S).den∣2)
    (hgap:gapSafe S 100 300):False:=by
  have h201:201∈S:=(reserve202_neighbors S hS hg hgap).1
  have h67:=actual_prime_pole_target S 300 67 4 2 (by decide +kernel) (by decide) (by decide) (by decide +kernel) hS hg 201 h201
  exact h67 (by decide)

#print axioms reserve202_forbidden
#print axioms reserve202_neighbors
#print axioms terminal_grid_gap_fixture
end Erdos287
