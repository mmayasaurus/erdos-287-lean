import InverseCofactorCompact
open scoped BigOperators
namespace Erdos287

/-- Build a compact residue-complete reserve and refine a grid
using its bounded mass cost after any allowed blocked set.
The compact pool is independent of the requested digit. -/
theorem compact_digit_refinement (C D F:Finset ℕ) (w:ℕ→ℕ) (a b p n k H:ℕ)
    (hp:p.Prime) (hd:Disjoint C D)
    (hscale:∀ i∈C,p∣w i) (hold:attainsInterval C (fun i=>w i/p) a b)
    (hn:0<n) (hsize:2*k+F.card<D.card)
    (hcap:p≤1+n*(D.card-F.card-2*k))
    (hpow:p*(2*n)^k<2*(2*n+1)^k)
    (hinj:Set.InjOn (fun i:ℕ=>(w i:ZMod p)) D)
    (hnz:∀ i∈D,(w i:ZMod p)≠0)
    (hH:∀ i∈D,w i≤H) :
    ∃ R⊆D\F,R.card≤2*k ∧ attainsInterval (C∪R) w (p*a+2*k*H) (p*b) := by
  obtain ⟨R,hR,hcard,h⟩:=blocked_compact_digit_pool p hp D F w n k H hn hsize hcap hpow hinj hnz hH
  exact ⟨R,hR,hcard,bounded_digit_refine C R w a b p _ hp.pos
    (hd.mono_right (hR.trans Finset.sdiff_subset)) hscale hold h⟩
#print axioms compact_digit_refinement
end Erdos287
