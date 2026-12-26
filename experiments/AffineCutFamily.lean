import AffineCutGrid
open scoped BigOperators
namespace Erdos287
/-- For any partition of rows, a pair of LCM grids gives an exact
    affine constraint on the sum over the chosen subset. -/
theorem affine_cut_family {I:Type*} [DecidableEq I]
    (S U:Finset I) (x:I→ℚ) (C:I→ℕ) (T:ℚ)
    (g c d:ℕ) (n:ℤ) (hU:U⊆S)
    (hC:∀ i∈S,(x i).den∣C i)
    (hS:∑ i∈S,x i=T)
    (hleft:U.lcm C∣g*c) (hright:(S\U).lcm C∣g*d)
    (hg:0<g) (hc:0<c) (hd:0<d) (hn:T=(n:ℚ)/((g:ℚ)*c*d)) :
    ∃ t:ℤ,(∑ i∈U,x i)=(t:ℚ)/((g:ℚ)*c) ∧ (c:ℤ)∣n-(d:ℤ)*t := by
  have h1 := sum_den_dvd_common U x (g*c) (fun i hi=>
    (hC i (hU hi)).trans ((Finset.dvd_lcm hi).trans hleft))
  have h2 := sum_den_dvd_common (S\U) x (g*d) (fun i hi=>
    (hC i (Finset.mem_sdiff.mp hi).1).trans ((Finset.dvd_lcm hi).trans hright))
  have he := Finset.sum_sdiff (f:=x) hU
  rw [hS] at he
  have hr : T-(∑ i∈U,x i)=∑ i∈S\U,x i := by linarith
  rw [←hr] at h2
  exact affine_cut_congruence g c d _ T n hg hc hd h1 h2 hn

#print axioms affine_cut_family
end Erdos287
