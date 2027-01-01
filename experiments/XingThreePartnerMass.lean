import XingThreePartnerBudget
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- Each frozen-site movement needs two distinct partners in the
short-cofactor regime, imposing a quantitative external mass cost. -/
theorem xing_exchange_two_partner_mass (S T F:Finset ℕ) (pos:ℕ→Bool)
    (a L K M:ℕ) (p e:ℕ→ℕ)
    (hM:0<M) (hT:T⊆S) (hF:F⊆T) (hS:∀ n∈S,0<n∧n≤M)
    (hspan:∀ n∈T,a≤n∧n≤a+L)
    (hP:∀ n∈F,(p n).Prime∧0<e n∧L<(p n)^(e n)∧¬(p n)^(e n)∣K∧(p n)^(e n)∣n)
    (hshort:∀ n∈F,∀ m∈S,(p n)^(e n)∣m→2*(m/(p n)^(e n))<p n)
    (hsep:∀ n∈F,∀ m∈F,n≠m→p n≠p m∧M<(p n)^(e n)*(p m)^(e m))
    (hgrid:(xingSignedGridMass S pos).den∣K):
    2*(F.card:ℚ)/M≤∑ n∈S\T,(1:ℚ)/n ∧ 3*F.card≤S.card := by
  have hc:=xing_exchange_two_partner_budget S T F pos a L K M p e hT hF hS hspan hP hshort hsep hgrid
  have hcQ:2*(F.card:ℚ)≤(S\T).card:=by exact_mod_cast hc
  constructor
  · calc
      _≤((S\T).card:ℚ)/M:=div_le_div_of_nonneg_right hcQ (by positivity)
      _=∑ _n∈S\T,(1:ℚ)/M:=by simp [div_eq_mul_inv]
      _≤_:=Finset.sum_le_sum (fun n hn=>one_div_le_one_div_of_le
        (by exact_mod_cast (hS n (Finset.mem_sdiff.mp hn).1).1)
        (by exact_mod_cast (hS n (Finset.mem_sdiff.mp hn).1).2))
  · have h1:=Finset.card_le_card hF
    rw [Finset.card_sdiff_of_subset hT] at hc
    omega

#print axioms xing_exchange_two_partner_mass
end
end Erdos287
