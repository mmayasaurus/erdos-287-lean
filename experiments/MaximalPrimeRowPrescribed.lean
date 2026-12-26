import TerminalTopRowCoverage
import ActualFullDyadicRepair
open Filter
open scoped Topology BigOperators
namespace Erdos287

/-- At sufficient height, the highest-power row can include any
prescribed terminal cofactor subset of size at most one quarter
of the row, while making the actual cleared row sum zero. -/
theorem eventually_prescribed_maximal_row (t:ℕ) (ht:0<t) :
    ∀ᶠ k:ℕ in atTop,∀ M B:ℕ,M<2^(B+1)→B<t*(k+1)→
      ∀ a p:ℕ,0<a→2*a≤M→p.Prime→p≤M→2^k≤M/p^Nat.log p M→
      ∀ F⊆maximalRowPool a M p,4*F.card≤M/p^Nat.log p M→
      ∃ A⊆Finset.Icc a M,(F.image (fun c=>p^Nat.log p M*c))⊆A ∧
        (∑ n∈A,((Nat.lcmUpto M/n:ℕ):ZMod p))=0 := by
  classical
  filter_upwards [eventually_maximal_row_targets t ht] with k hk
  intro M B hM hB a p ha half hp hpM hheight F hF hcard
  let Q:=p^Nat.log p M
  let D:=Nat.lcmUpto M
  letI:Fact p.Prime:=⟨hp⟩
  obtain ⟨S,hS,hs⟩:=hk M B hM hB a p ha half hp hpM hheight F hcard (-(∑ c∈F,(c:ZMod p)⁻¹))
  let T:=F∪S
  have hT:T⊆maximalRowPool a M p:=Finset.union_subset hF (hS.trans Finset.sdiff_subset)
  have hd:Disjoint F S:=Finset.disjoint_left.mpr (fun c hc h=> (Finset.mem_sdiff.mp (hS h)).2 hc)
  have ht0:(∑ c∈T,(c:ZMod p)⁻¹)=0:=by rw [Finset.sum_union hd,hs,add_neg_cancel]
  refine ⟨T.image (fun c=>Q*c),?_,Finset.image_subset_image Finset.subset_union_left,?_⟩
  · intro n hn
    obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨_,_,_,hl,hu⟩:=maximal_row_pool_bounds a M p hp ha c (hT hc)
    exact Finset.mem_Icc.mpr ⟨hl,hu⟩
  · have hQ:0<Q:=pow_pos hp.pos _
    rw [Finset.sum_image (by intro x hx y hy h; exact Nat.eq_of_mul_eq_mul_left hQ h)]
    have hh:∀ c∈T,((D/(Q*c):ℕ):ZMod p)=((D/Q:ℕ):ZMod p)*(c:ZMod p)⁻¹:=by
      intro c hc
      obtain ⟨hc0,_,hcop,_,hmax⟩:=maximal_row_pool_bounds a M p hp ha c (hT hc)
      have hnD:Q*c∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨Nat.mul_pos hQ hc0,hmax⟩)
      have hnorm:=(power_layer_normalized D p (Nat.log p M) (Nat.log p M) c le_rfl
        (power_layer_lcm_unit M p).1 hc0 hcop hnD).2
      simpa [Q] using hnorm
    rw [show (∑ c∈T,((Nat.lcmUpto M/(Q*c):ℕ):ZMod p))=∑ c∈T,((D/Q:ℕ):ZMod p)*(c:ZMod p)⁻¹ from Finset.sum_congr rfl hh,
      ←Finset.mul_sum,ht0,mul_zero]

/-- If a site lies below the maximal p-adic layer, it already
contributes zero to the mod-p test. -/
theorem nonmaximal_row_weight_zero (M p n:ℕ) (hp:p.Prime) (hn:0<n ∧ n≤M)
    (hv:n.factorization p<Nat.log p M) :
    ((Nat.lcmUpto M/n:ℕ):ZMod p)=0 := by
  have hd:n∣Nat.lcmUpto M:=Finset.dvd_lcm (Finset.mem_Icc.mpr hn)
  have hw:0<Nat.lcmUpto M/n:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hd) hn.1
  have h:=congrArg (fun k:ℕ=>k.factorization p) (Nat.div_mul_cancel hd)
  rw [Nat.factorization_mul hw.ne' hn.1.ne',Finsupp.add_apply,Nat.factorization_lcmUpto M hp] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mpr ((hp.dvd_iff_one_le_factorization hw.ne').mpr (by omega))
#print axioms eventually_prescribed_maximal_row
#print axioms nonmaximal_row_weight_zero
end Erdos287
