import HarmonicParitySCC
namespace Erdos287
open scoped BigOperators

theorem parity_even_singleton_layer_budget (N : Fin 6→ℕ)
    (h : ∀ j,N j≤min (2*2^j.val) (4*(2^(6-j.val)-1))) :
    (∑ j,N j)≤46 := by
  have hh := Finset.sum_le_sum (fun j (_:j∈(Finset.univ:Finset (Fin 6)))=>h j)
  have he : (∑ j : Fin 6,min (2*2^j.val) (4*(2^(6-j.val)-1)))=46 := by decide
  exact hh.trans_eq he

theorem parity_odd_singleton_layer_budget (N : Fin 6→ℕ)
    (h : ∀ j,N j≤min (2*2^j.val*(j.val+1)) (2*(2^(6-j.val)-1))) :
    (∑ j,N j)≤56 := by
  have hh := Finset.sum_le_sum (fun j (_:j∈(Finset.univ:Finset (Fin 6)))=>h j)
  have he : (∑ j : Fin 6,min (2*2^j.val*(j.val+1)) (2*(2^(6-j.val)-1)))=56 := by decide
  exact hh.trans_eq he

#print axioms parity_even_singleton_layer_budget
#print axioms parity_odd_singleton_layer_budget
end Erdos287
