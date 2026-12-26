import AffineCutGrid
namespace Erdos287

/-- Both isolated grids and the total mass tolerance accept the
    target 1/30, but the affine cut permits only x=-1/6. -/
theorem affine_cut_fixture (x:ℚ)
    (hx:x.den∣6) (hy:((1:ℚ)/30-x).den∣10)
    (h1:|x|≤1/5) (h2:|(1:ℚ)/30-x|≤1/5) :
    x= -1/6 := by
  have h3 := abs_le.mp h1
  have h4 := abs_le.mp h2
  apply affine_cut_unique 2 3 5 1 x (-1/6) (1/30) (-1/6) (1/5)
    (by decide) (by decide) (by decide) (by decide) hx hy
    (by decide +kernel) (by decide +kernel) (by norm_num) (by linarith) h3.2
    (by norm_num) (by norm_num) (by norm_num)

theorem affine_cut_fixture_strict (x:ℚ)
    (hx:x.den∣6) (hy:((1:ℚ)/30-x).den∣10)
    (h1:|x|≤1/5) (h2:|(1:ℚ)/30-x|<1/5) : False := by
  have h := affine_cut_fixture x hx hy h1 h2.le
  rw [h] at h2
  norm_num at h2
#print axioms affine_cut_fixture
#print axioms affine_cut_fixture_strict
end Erdos287
