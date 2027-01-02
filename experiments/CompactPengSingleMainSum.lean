import CompactPengSingleFinsupp
import CompactPengCappedMainSum
import CompactPengZeroMainSum
namespace Erdos287.CompactPole
noncomputable section
open Set
set_option maxHeartbeats 1500000
local instance (p:Prop):Decidable p:=Classical.propDecidable p
theorem compact_single_main_sum (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ) (W:ℕ) (i:Fin (n+2))
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0) (hW:0<W):
    let lam:=compactSingleFinsupp n u h δ N W hh hcap hN he i
    ((W.totient:ℂ)*((∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W d f:ℝ):ℂ))=
      ∑ d∈(compactTupleBox (n+2) ⌈N⌉₊).filter (fun d=>(compactTupleAllowed W d ∧ d.1 i=1 ∧ d.2 i=1)),compactSingleTupleWeight n u h δ N d:=by
  classical
  let lam:=compactSingleFinsupp n u h δ N W hh hcap hN he i
  let B:Finset (Fin (n+2)→ℕ):=Finset.univ.image (fun d:Fin (n+2)→Fin ⌈N⌉₊=>fun i=>(d i:ℕ))
  have hB(d:Fin (n+2)→ℕ):d∈B↔∀ i,d i<⌈N⌉₊:=by
    constructor
    · intro hd;obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hd;exact fun i=>(x i).isLt
    · intro hd;exact Finset.mem_image.mpr ⟨fun i=>⟨d i,hd i⟩,Finset.mem_univ _,rfl⟩
  have hsub:lam.support⊆B:=by
    intro d hd
    apply (hB d).mpr
    intro j
    by_contra! hn
    have hz:=compact_joint_coefficient_supported n u h δ N hh hcap hN he d j ((Nat.le_ceil N).trans (by exact_mod_cast hn))
    exact (compact_single_finsupp_shape n u h δ N W hh hcap hN he i d hd).2.2.2.1 hz
  have hS(d f:Fin (n+2)→ℕ):
      (lam d*lam f*compactPrimeDensity W d f:ℝ)=
      if (compactTupleAllowed W (d,f) ∧ d i=1 ∧ f i=1) then
        (compactJointRealCoefficient n u h δ N d)*(compactJointRealCoefficient n u h δ N f)/
        ((W.totient:ℝ)*∏ j,((Nat.lcm (d j) (f j)).totient:ℝ))
      else 0:=by
    by_cases hA:(compactTupleAllowed W (d,f) ∧ d i=1 ∧ f i=1)
    · obtain ⟨hd,hf⟩:=compact_zero_coeff_admissible n u h δ N W (d,f) hA.1
      have hd' : lam d=compactJointRealCoefficient n u h δ N d:=by
        unfold lam compactSingleFinsupp
        rw [Finsupp.filter_apply,if_pos hA.2.1]
        exact hd
      have hf' : lam f=compactJointRealCoefficient n u h δ N f:=by
        unfold lam compactSingleFinsupp
        rw [Finsupp.filter_apply,if_pos hA.2.2]
        exact hf
      rw [if_pos hA,hd',hf']
      simp [compactPrimeDensity,hA.1,div_eq_mul_inv,mul_assoc]
    · rw [if_neg hA]
      by_cases hd:d∈lam.support
      · by_cases hf:f∈lam.support
        · have hd':=compact_single_finsupp_shape n u h δ N W hh hcap hN he i d hd
          have hf':=compact_single_finsupp_shape n u h δ N W hh hcap hN he i f hf
          have hbad:¬compactTupleAllowed W (d,f):=fun H=>hA ⟨H,hd'.2.2.2.2.1,hf'.2.2.2.2.1⟩
          simp [compactPrimeDensity,hbad]
        · rw [Finsupp.notMem_support_iff.mp hf];simp
      · rw [Finsupp.notMem_support_iff.mp hd];simp
  have hSum:(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W d f)=
       ∑ d∈B,∑ f∈B,lam d*lam f*compactPrimeDensity W d f:=by
    calc
      _=∑ d∈B,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W d f:=by
        apply Finset.sum_subset hsub
        intro d hd hds
        rw [Finsupp.notMem_support_iff.mp hds]
        simp
      _=_:=by
        apply Finset.sum_congr rfl
        intro d hd
        apply Finset.sum_subset hsub
        intro f hf hfs
        rw [Finsupp.notMem_support_iff.mp hfs]
        simp
  have hBox:B×ˢ B=compactTupleBox (n+2) ⌈N⌉₊:=by ext d;rw [Finset.mem_product,compact_mem_tuple_box,hB,hB]
  change (W.totient:ℂ)*↑(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W d f)=_
  rw [hSum]
  simp_rw [hS]
  push_cast
  let G:((Fin (n+2)→ℕ)×(Fin (n+2)→ℕ))→ℂ:=fun d=>if (compactTupleAllowed W d ∧ d.1 i=1 ∧ d.2 i=1) then
    (compactJointRealCoefficient n u h δ N d.1:ℂ)*(compactJointRealCoefficient n u h δ N d.2:ℂ)/
      ((W.totient:ℂ)*∏ j,((Nat.lcm (d.1 j) (d.2 j)).totient:ℂ)) else 0
  have hG:(∑ x∈B,∑ z∈B,((if (compactTupleAllowed W (x,z) ∧ x i=1 ∧ z i=1) then
      compactJointRealCoefficient n u h δ N x*compactJointRealCoefficient n u h δ N z/
        ((W.totient:ℝ)*∏ j,((Nat.lcm (x j) (z j)).totient:ℝ)) else 0):ℂ))=∑ d∈B×ˢ B,G d:=by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro z hz
    unfold G
    split_ifs <;> push_cast <;> rfl
  have hcast (P:Prop) [Decidable P] (z:ℝ):((if P then z else 0:ℝ):ℂ)=(if P then (z:ℂ) else 0):=by split_ifs <;> simp
  simp only [hcast,Complex.ofReal_zero,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_prod] at hG ⊢
  rw [hG,hBox,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  unfold G
  split_ifs <;> simp [compactSingleTupleWeight,mul_div_assoc,div_eq_mul_inv,mul_inv_rev,Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hW).ne',mul_comm,mul_left_comm,mul_assoc]
#print axioms compact_single_main_sum
end
end Erdos287.CompactPole
