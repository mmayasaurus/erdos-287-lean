import ActualMultiBandDensity
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 1000000
/-- In the intermediate polynomial-height range, any cardinality
maximal passing mask must select a fixed positive proportion of
the entire cofactor scale from the specified high row. -/
theorem eventual_actual_multiband_selected (k:ℕ) (hk:0<k):
    ∀ᶠ n:ℕ in atTop,∀ M B a p j:ℕ,
      B≤M→M≤B*B→p.Prime→B<p^j→j≤Nat.log p M→5*a≤2*M→
      200*n^7≤M/p^j→M/p^j<(n^5)^(k+1)→
      2*n^7≤p^(Nat.log p M-Nat.log p B)→
      Real.log (2*((p^(Nat.log p M-Nat.log p B):ℕ):ℝ))≤n→
      ∀ A:Finset ℕ,A⊆Finset.Icc a M→compactGapSafe A a M→
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)→
      (∀ S⊆Finset.Icc a M,compactGapSafe S a M→
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)→S.card≤A.card)→
      (M:ℝ)/(25600*(p^j:ℕ))≤(k:ℝ)*(A.filter (fun d=>p^j∣d)).card := by
  filter_upwards [eventual_actual_multiband_density 2 k (by decide) hk] with n hn
  intro M B a p j hb hsq hp hj hje ha hwidth hh hQ hlog A hA hg hpass hmax
  obtain ⟨S,hsize,hsite,hsmall⟩:=hn M B a p j hb hsq hp hj hje ha hwidth hh hQ hlog A hA hg hpass hmax
  have hsplit:S∩(Finset.Icc a M\A)=S\A:=by
    ext d
    simp only [Finset.mem_inter,Finset.mem_sdiff]
    constructor
    · aesop
    · intro h
      exact ⟨h.1,(hsite d h.1).1,h.2⟩
  rw [hsplit] at hsmall
  norm_num at hsmall
  have hpartition:S.card=(S\A).card+(S∩A).card:=by
    exact (Finset.card_sdiff_add_card_inter S A).symm
  have hsub:S∩A⊆A.filter (fun d=>p^j∣d):=by
    intro d hd
    exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hd).2,(hsite d (Finset.mem_inter.mp hd).1).2⟩
  have hcnt:((S∩A).card:ℝ)≤(A.filter (fun d=>p^j∣d)).card:=by exact_mod_cast Finset.card_le_card hsub
  have hpR:0<(p^j:ℕ):=(pow_pos hp.pos _)
  have hpartR:(S.card:ℝ)=((S\A).card:ℝ)+((S∩A).card:ℝ):=by exact_mod_cast hpartition
  have hhalf:(S.card:ℝ)/2≤(A.filter (fun d=>p^j∣d)).card:=by linarith
  have hK:0≤(k:ℝ):=by positivity
  have hmul:=mul_le_mul_of_nonneg_left hhalf hK
  calc
    _=((M:ℝ)/(12800*(p^j:ℕ)))/2:=by ring
    _≤(k:ℝ)*S.card/2:=by linarith
    _≤_:=by linarith
#print axioms eventual_actual_multiband_selected
end Erdos287
