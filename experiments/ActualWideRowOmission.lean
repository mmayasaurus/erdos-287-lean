import WideBandOmissionCount
open Filter
open scoped Topology
namespace Erdos287
set_option maxHeartbeats 2000000
/-- Full, not just band-rich, omissions in a high prime-power row
at exact valuation j. For a desired saving choose fixed t large
enough that avoiding the band is rare. Then all omitted carriers
are sparse when both the row height and quotient precision exceed
the stated polynomial cutoffs. -/
theorem eventual_full_high_row_omission (R:ℕ) (hR:0<R):
    ∃ t:ℕ,6≤t ∧ ∀ᶠ n:ℕ in atTop,∀ M B a p j:ℕ,
      B≤M→M≤B*B→p.Prime→B<p^j→j≤Nat.log p M→
      4*n^t≤M/p^j→2*n^t≤p^(Nat.log p M-Nat.log p B)→
      Real.log (2*((p^(Nat.log p M-Nat.log p B):ℕ):ℝ))≤n→
      ∀ A:Finset ℕ,A⊆Finset.Icc a M→compactGapSafe A a M→
      (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈A,Nat.lcmUpto M/d)→
      (∀ S⊆Finset.Icc a M,compactGapSafe S a M→
        (Nat.lcmUpto M/Nat.lcmUpto B∣∑ d∈S,Nat.lcmUpto M/d)→S.card≤A.card)→
      let H:=(Finset.Icc a M\A).filter (fun d=>p^j∣d ∧ (d/p^j).Coprime p ∧ 0<d)
      (R:ℝ)*(H.card:ℝ)≤(M:ℝ)/(p^j:ℕ) := by
  obtain ⟨t,ht,havoid⟩:=eventual_wide_band_avoidance (2*R) (by omega)
  refine ⟨t,ht,?_⟩
  filter_upwards [havoid,eventual_wide_band_omission_count (2*R) t (by omega) ht,eventually_ge_atTop (64:ℕ)] with n havo homb hn
  intro M B a p j hB hBsq hp hj hje hheight hQ hlog A hA hg hpass hmax H
  let P:=wideBandPrimes n t p
  let I:=wideBandIndices n t
  let J:=protectedHalfColumns p
  let G:=(Finset.Icc 1 (M/p^j)).filter (fun d=>∀ q∈P,¬q∣d)
  let F:=fun W=>((Finset.Icc 1 (M/p^j/W)).filter (fun s=>s.Coprime p)).biUnion
    (fun s=>((J W).filter (fun q=>p^j*(s*q)∈Finset.Icc a M\A)).image (fun q=>p^j*(s*q)))
  have havo':(2*(R:ℝ))*(G.card:ℝ)≤(M/p^j:ℕ):=by
    exact_mod_cast havo (M/p^j) p hheight
  have homb':(2*(R:ℝ))*((I.biUnion F).card:ℝ)≤(M:ℝ)/(p^j:ℕ):=by
    exact_mod_cast homb M B a p j hB hBsq hp hj hje hQ hlog A hA hg hpass hmax
  have hsub:H⊆(I.biUnion F)∪G.image (fun s=>p^j*s):=by
    intro d hd
    obtain ⟨hdH,hddiv,hdco,hdpos⟩:=Finset.mem_filter.mp hd
    have hdM: d≤M:=(Finset.mem_Icc.mp (Finset.mem_sdiff.mp hdH).1).2
    obtain ⟨m,he⟩:=hddiv
    have hdEq:d/p^j=m:=by rw [he,Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
    have hm0:0<m:=by
      by_contra! hh
      have hm:m=0:=by omega
      simp [hm] at he
      omega
    have hmhi:m≤M/p^j:=(Nat.le_div_iff_mul_le (pow_pos hp.pos _)).2 (by simpa [he,mul_comm] using hdM)
    have hmco:m.Coprime p:=by simpa [hdEq] using hdco
    by_cases hr:∀ q∈P,¬q∣m
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm0,hmhi⟩,hr⟩,he.symm⟩)
    · push_neg at hr
      obtain ⟨q,hq,hqdiv⟩:=hr
      obtain ⟨W,hW,hqJ⟩:=Finset.mem_biUnion.mp hq
      obtain ⟨hpr,_,hne,hlo,hhi⟩:=protected_half_columns_geometry p W ((wide_band_geometry n t p hn).1 W hW).2.2 q hqJ
      obtain ⟨s,hsEq⟩:=hqdiv
      have hs0:0<s:=by
        by_contra! h
        have hh:s=0:=by omega
        simp [hh] at hsEq
        omega
      have hsco:s.Coprime p:=hmco.coprime_dvd_left (by rw [hsEq];exact dvd_mul_left _ _)
      have hsbound:s≤M/p^j/W:=by
        apply (Nat.le_div_iff_mul_le (show 0<W by have :=((wide_band_geometry n t p hn).1 W hW).2.2;omega)).2
        have h:=Nat.mul_le_mul_left s hlo.le
        nlinarith only [hsEq,hmhi,h]
      have hsite:p^j*(s*q)=d:=by rw [he,hsEq,mul_comm q s]
      apply Finset.mem_union_left
      apply Finset.mem_biUnion.mpr
      refine ⟨W,hW,Finset.mem_biUnion.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs0,hsbound⟩,hsco⟩,?_⟩⟩
      exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hqJ,by simpa [hsite] using hdH⟩,hsite⟩
  have hcnt:H.card≤(I.biUnion F).card+G.card:=(Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
  have hcntR:(H.card:ℝ)≤((I.biUnion F).card:ℝ)+G.card:=by exact_mod_cast hcnt
  have hHdiv:((M/p^j:ℕ):ℝ)≤(M:ℝ)/(p^j:ℕ):=(natDiv_real_bounds M (p^j) (pow_pos hp.pos _)).2
  nlinarith only [havo'.trans hHdiv,homb',mul_le_mul_of_nonneg_left hcntR (show 0≤(R:ℝ) by positivity)]
#print axioms eventual_full_high_row_omission
end Erdos287
