import PengFiniteEdgeGeneric
import Mathlib.NumberTheory.Chebyshev
namespace Erdos287
/-- Bounded edge differences give an LCM period bounded by the
LCM of the height, independent of the number or multiplicities
of edges. This is an exact classical bound, not a sieve result. -/
theorem peng_edge_period_height_generic {ι:Type*} [DecidableEq ι] (E:Finset ι) (d:ι→ℕ) (H:ℕ)
    (hD:∀ i∈E,0<d i∧d i≤H):
    E.lcm d∣Nat.lcmUpto H := by
  apply Finset.lcm_dvd
  intro i hi
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨(hD i hi).1,(hD i hi).2⟩)

theorem peng_finite_edge_height_generic {ι:Type*} [DecidableEq ι] (E:Finset ι) (a d:ι→ℕ) (H:ℕ)
    (hD:∀ i∈E,0<d i∧d i≤H)
    (hpair:∀ i∈E,∀ j∈E,a i≡a j [MOD Nat.gcd (d i) (d j)]):
    ∃ u:ℕ,0<u∧u≤Nat.lcmUpto H∧∀ i∈E,d i∣u+a i := by
  obtain ⟨u,hu,hL,huD⟩:=(peng_finite_edge_translation_generic E a d (fun i hi=>(hD i hi).1)).mpr hpair
  exact ⟨u,hu,hL.trans (Nat.le_of_dvd (Nat.lcmUpto_pos H) (peng_edge_period_height_generic E d H hD)),huD⟩
#print axioms peng_edge_period_height_generic
#print axioms peng_finite_edge_height_generic
end Erdos287
