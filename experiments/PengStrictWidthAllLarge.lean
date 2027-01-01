import PengWidthScaleStrict
namespace Erdos287
/-- The width lower bound is strictly exponential for every
complete compatible template with at least eight labels.
Unlike the earlier height bound, this holds before translation. -/
theorem peng_strict_width_all_large (A:Finset ℕ) (u H:ℕ)
    (hu:0<u) (hH:0<H) (hmax:∀ a∈A,a≤H)
    (hcard:8≤A.card)
    (hdiv:∀ a∈A,∀ b∈A,a<b→b-a∣u+a):
    2^(A.card-2)<H := by
  have h:=peng_width_clique_exponential A u H hu hmax hdiv hH
  by_contra hn
  have he:H=2^(A.card-2):=by omega
  have hmax':∀ a∈A,a≤2^(A.card-2):=by simpa [he] using hmax
  exact peng_power_width_strict A u (A.card-2) hu (by omega) hmax' (by omega) hdiv
#print axioms peng_strict_width_all_large
end Erdos287
