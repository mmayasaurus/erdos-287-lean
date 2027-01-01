import XingShortExchangeDifference
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- At least the frozen reciprocal mass is unavailable to local
corrections. This bounds the entire change, not just its cardinality. -/
theorem xing_short_exchange_mass_budget (S U F:Finset ℕ) (a L K Y:ℕ)
    (ha:0<a) (hS:S⊆U) (hU:∀ n∈U,0<n∧a≤n∧n≤a+L)
    (hF:F⊆U) (hKY:∀ p:ℕ,p.Prime→Y<p→¬p∣K)
    (hFactor:∀ n∈F,∃ p:ℕ,p.Prime∧L<p∧Y<p∧p∣n)
    (pos:ℕ→Bool) (hgrid:(xingSignedGridMass S pos).den∣K):
    |xingSignedGridMass S pos|≤(∑ n∈U\F,(1:ℚ)/n) ∧
      |xingSignedGridMass S pos|≤((U\F).card:ℚ)/a := by
  have hsub:S⊆U\F:=by
    intro n hn
    refine Finset.mem_sdiff.mpr ⟨hS hn,?_⟩
    intro hf
    obtain ⟨p,hp,hL,hY,hd⟩:=hFactor n hf
    exact xing_short_exchange_no_large_power S a L K p 1 n hp (by decide)
      (by simpa using hL) (by simpa using hKY p hp hY)
      (fun m hm=>hU m (hS hm)) (by simpa using hd) pos hgrid hn
  have h1:|xingSignedGridMass S pos|≤∑ n∈S,(1:ℚ)/n:=by
    unfold xingSignedGridMass
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun n hn=>by
      cases h:pos n <;> simp [h,neg_div]))
  have h2:∑ n∈S,(1:ℚ)/n≤∑ n∈U\F,(1:ℚ)/n:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _=>by positivity)
  have h3:∑ n∈U\F,(1:ℚ)/n≤((U\F).card:ℚ)/a:=by
    calc
      _≤∑ _n∈U\F,(1:ℚ)/a:=Finset.sum_le_sum (fun n hn=>one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast (hU n (Finset.mem_sdiff.mp hn).1).2.1))
      _=_:=by simp [div_eq_mul_inv]
  exact ⟨h1.trans h2,(h1.trans h2).trans h3⟩

#print axioms xing_short_exchange_mass_budget
end
end Erdos287
