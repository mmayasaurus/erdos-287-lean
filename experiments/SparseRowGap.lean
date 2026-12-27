import ResidualMassGap
import LocalSignedGrid
open scoped BigOperators
namespace Erdos287
/-- A signed reciprocal sum on at most s cofactors bounded by H
lies on their product grid, so a nonzero gap is at least H^-s. -/
theorem sparse_signed_mass_gap (S:Finset ℕ) (pos:ℕ→Bool) (H s:ℕ)
    (hH:0<H) (hS:∀ n∈S,0<n∧n≤H) (hc:S.card≤s)
    (hne:signedGridMass S pos≠0):
    1/((H:ℚ)^s)≤|signedGridMass S pos|:=by
  let D:ℕ:=∏ n∈S,n
  have hD:0<D:=Finset.prod_pos (fun n hn=>(hS n hn).1)
  have hd:(signedGridMass S pos).den∣D:=by
    apply sum_den_dvd_common
    intro n hn
    rw [signed_site_den n (pos n) (hS n hn).1]
    exact Finset.dvd_prod_of_mem id hn
  have hDle:D≤H^s:=by
    calc
      _≤∏ _n∈S,H:=Finset.prod_le_prod' (fun n hn=>(hS n hn).2)
      _=H^S.card:=by simp
      _≤_:=Nat.pow_le_pow_right hH hc
  have hDr:(0:ℚ)<D:=by exact_mod_cast hD
  have hHr:(0:ℚ)<(H:ℚ)^s:=by positivity
  have hh:(D:ℚ)≤(H:ℚ)^s:=by exact_mod_cast hDle
  exact ((div_le_div_iff_of_pos_left (by norm_num) hHr hDr).mpr hh).trans (grid_nonzero_gap _ D hD hd hne)
#print axioms sparse_signed_mass_gap
end Erdos287
