import PengWidthSparseExponential
open scoped BigOperators
namespace Erdos287
/-- Sharper by one valuation level: with H<2^k a complete
contact graph can use at most k low colors plus one tail
site. In particular H must reach 2^(m−2), and if H is one
less than a power of two the bound is attained at m≤k+1. -/
theorem peng_width_clique_power_boundary (A:Finset ℕ) (u H k:ℕ)
    (hu:0<u) (hmax:∀ a∈A,a≤H) (hH:H<2^k)
    (hdiv:∀ a∈A,∀ b∈A,a<b→b-a∣u+a):
    A.card≤k+1 := by
  have h:=peng_width_only_color_bound A (fun _ _=>True) u H 1 k hu hmax hH
    (fun a ha b hb h _=>hdiv a ha b hb h)
    (fun _ _ _ _ _=>True.intro)
    (fun S hS hInd=>Finset.card_le_one.mpr (fun a ha b hb=>by
      by_contra hne
      exact hInd a ha b hb hne True.intro))
  have hsum:(∑ c∈Finset.range k,min 1 (H/2^(c+1)+1))≤k:=by
    calc
      _ ≤ ∑ c∈Finset.range k,1 := Finset.sum_le_sum (fun _ _=>min_le_left _ _)
      _ = _ := by simp
  omega
#print axioms peng_width_clique_power_boundary
end Erdos287
