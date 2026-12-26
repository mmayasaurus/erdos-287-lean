import WeightedDistanceBarrier
open scoped BigOperators
namespace Erdos287

/-- In a finite distance graph with D<3d, even weighting vertices
arbitrarily cannot make every independent set carry less than
one quarter of total weight. This is a combinatorial obstruction
to reaching a fourfold second-moment ratio solely by changing
spacing or weights. -/
theorem weighted_fourfold_geometry_barrier (V:Finset ℕ) (pos:ℕ→ℕ) (w:ℕ→ℚ)
    (d D:ℕ) (hd:0<d) (hD:d≤D) (h3:D<3*d)
    (hw:∀ v∈V,0≤w v) (htotal:0<∑ v∈V,w v) :
    ∃ S⊆V, (∑ v∈V,w v)<4*(∑ v∈S,w v) ∧
      ∀ x∈S,∀ y∈S,pos x≤pos y→¬(d≤pos y-pos x ∧ pos y-pos x≤D) := by
  obtain ⟨S,hS,hh,hind⟩:=weighted_periodic_independence V pos w d D hd hD
  have hd':(0:ℚ)<d:=by exact_mod_cast hd
  have hp:0<∑ v∈S,w v:=by
    by_contra! h
    have hc:=mul_nonpos_of_nonneg_of_nonpos (show 0≤((d+D:ℕ):ℚ) by positivity) h
    have hpos:=mul_pos hd' htotal
    linarith
  have hlt:((d+D:ℕ):ℚ)<4*(d:ℚ):=by exact_mod_cast (show d+D<4*d by omega)
  have hb:=mul_lt_mul_of_pos_right hlt hp
  have he:(d:ℚ)*(∑ v∈V,w v)<(d:ℚ)*(4*(∑ v∈S,w v)):=by linarith
  refine ⟨S,hS,?_,hind⟩
  by_contra! hn
  exact (not_le_of_gt he) (mul_le_mul_of_nonneg_left hn hd'.le)
#print axioms weighted_fourfold_geometry_barrier
end Erdos287
