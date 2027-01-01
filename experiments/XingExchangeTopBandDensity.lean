import XingOddShortPartnerMass
import XingShortExchangeDifference
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section

/-- Unlike the local-span obstruction, this global bound freezes
every changed denominator carrying a sufficiently short high prime
power, even when modifications are spread across the whole interval. -/
theorem xing_exchange_global_top_band_agree (A B U F:Finset ℕ) (M K:ℕ)
    (hA:A⊆U) (hB:B⊆U) (hU:∀ n∈U,0<n∧n≤M)
    (hFactor:∀ n∈F,∃ p e:ℕ,p.Prime∧4<p∧0<e∧M<3*p^e∧¬p^e∣K∧p^e∣n)
    (hgrid:((∑ n∈A,(1:ℚ)/n)-(∑ n∈B,(1:ℚ)/n)).den∣K):
    ∀ n∈F,n∈A↔n∈B := by
  let S:=(A\B)∪(B\A)
  have hS:S⊆U:=Finset.union_subset (Finset.sdiff_subset.trans hA) (Finset.sdiff_subset.trans hB)
  have hh:(xingSignedGridMass S (fun n=>decide (n∈A))).den∣K:=by
    rw [xing_signed_symmdiff_mass]
    exact hgrid
  intro n hn
  obtain ⟨p,e,hp,hp4,he,hbig,hK,hd⟩:=hFactor n hn
  have hnot:=xing_exchange_top_third_exclusion S (fun n=>decide (n∈A)) M K p e hp he
    (fun m hm=>hU m (hS hm)) hK hbig hp4 hh
  constructor
  · intro hna
    by_contra hnb
    exact hnot n (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hna,hnb⟩)) hd
  · intro hnb
    by_contra hna
    exact hnot n (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hnb,hna⟩)) hd

#print axioms xing_exchange_global_top_band_agree
end
end Erdos287
