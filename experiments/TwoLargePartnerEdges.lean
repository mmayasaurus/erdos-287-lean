import InverseHarmonicTransfer
namespace Erdos287

/-- At most one largest-partner dependency is possible in a monotone
reverse chain: two doublings up to error one exceed the singleton
span when M/a≤7.4 and a≥100. -/
theorem two_largest_partner_edges_impossible (a M x y z : ℚ)
    (ha : 100≤a) (hM : M≤(74/10)*a)
    (hx : a≤x) (hz : 2*z<M)
    (hxy : 2*x-1≤y) (hyz : 2*y-1≤z) : False := by
  linarith

/-- An upper bound on one-minority component layer counts from
two exits, four entrances, and at most one largest-partner edge.
The 79-block consequence is conditional on these graph counts. -/
theorem minority_layer_budget (N : Fin 6→ℕ)
    (h : ∀ j, N j≤min (2*2^j.val*(j.val+1)) (4*(2^(6-j.val)-1))) :
    (∑ j,N j)≤78 := by
  have hh := Finset.sum_le_sum (fun j (_:j∈(Finset.univ:Finset (Fin 6)))=>h j)
  have he : (∑ j : Fin 6,min (2*2^j.val*(j.val+1)) (4*(2^(6-j.val)-1)))=78 := by decide
  exact hh.trans_eq he

#print axioms two_largest_partner_edges_impossible
#print axioms minority_layer_budget
end Erdos287
