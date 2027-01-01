import XingExchangePartnerCount
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- Distinct large-factor carriers force disjoint outside partners;
if the partners all lie below M, their total absolute reciprocal
mass is at least the number of carriers divided by M. -/
theorem xing_exchange_partner_mass (S T F:Finset ℕ) (pos:ℕ→Bool)
    (a L K M:ℕ) (p e:ℕ→ℕ)
    (hM:0<M) (hT:T⊆S) (hF:F⊆T) (hS:∀ n∈S,0<n∧n≤M)
    (hspan:∀ n∈T,a≤n∧n≤a+L)
    (hP:∀ n∈F,(p n).Prime∧0<e n∧L<(p n)^(e n)∧¬(p n)^(e n)∣K∧(p n)^(e n)∣n)
    (hsep:∀ n∈F,∀ m∈F,n≠m→p n≠p m∧M<(p n)^(e n)*(p m)^(e m))
    (hgrid:(xingSignedGridMass S pos).den∣K):
    (F.card:ℚ)/M≤∑ n∈S\T,(1:ℚ)/n := by
  have hc:=xing_exchange_partner_count S T F pos a L K M p e hT hF hS hspan hP hsep hgrid
  have hcQ:(F.card:ℚ)≤(S\T).card:=by exact_mod_cast hc
  calc
    _≤((S\T).card:ℚ)/M:=div_le_div_of_nonneg_right hcQ (by positivity)
    _=∑ _n∈S\T,(1:ℚ)/M:=by simp [div_eq_mul_inv]
    _≤_:=Finset.sum_le_sum (fun n hn=>one_div_le_one_div_of_le
      (by exact_mod_cast (hS n (Finset.mem_sdiff.mp hn).1).1)
      (by exact_mod_cast (hS n (Finset.mem_sdiff.mp hn).1).2))

/-- A grid-preserving modification cannot be concentrated in one
short block when more than half of its changed sites carry
pairwise incompatible large factors. -/
theorem xing_exchange_partner_total_count (S T F:Finset ℕ) (pos:ℕ→Bool)
    (a L K M:ℕ) (p e:ℕ→ℕ)
    (hT:T⊆S) (hF:F⊆T) (hS:∀ n∈S,0<n∧n≤M)
    (hspan:∀ n∈T,a≤n∧n≤a+L)
    (hP:∀ n∈F,(p n).Prime∧0<e n∧L<(p n)^(e n)∧¬(p n)^(e n)∣K∧(p n)^(e n)∣n)
    (hsep:∀ n∈F,∀ m∈F,n≠m→p n≠p m∧M<(p n)^(e n)*(p m)^(e m))
    (hgrid:(xingSignedGridMass S pos).den∣K):
    2*F.card≤S.card := by
  have h1:=xing_exchange_partner_count S T F pos a L K M p e hT hF hS hspan hP hsep hgrid
  have h2:=Finset.card_le_card hF
  rw [Finset.card_sdiff_of_subset hT] at h1
  omega

#print axioms xing_exchange_partner_mass
#print axioms xing_exchange_partner_total_count
end
end Erdos287
