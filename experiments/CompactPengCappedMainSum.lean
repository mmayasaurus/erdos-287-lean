import CompactPengMarkedFinsuppShape
namespace Erdos287.CompactPole
noncomputable section
open Set
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- The finite supported prime main term is precisely the explicit
admissible divisor-tuple main term, including the frozen totient factor. -/
theorem compact_capped_main_sum {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    (u:ℝ→ℝ) (a h N:ℝ) (W y:ℕ) (A:Finset (Fin k→Fin k))
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(k:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0) (hW:0<W):
    let lam:=compactCappedFinsupp e u a h N W y A ha ha' hh hcap hN he
    ((W.totient:ℂ)*(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W d f:ℝ))=
      ∑ d∈(compactTupleBox k ⌈N⌉₊).filter (compactTupleMarked W y (e (.inl 0)) (e (.inl 1))),
        compactMarkedTupleWeight e u a h N A d :=by
  classical
  let lam:=compactCappedFinsupp e u a h N W y A ha ha' hh hcap hN he
  let B:Finset (Fin k→ℕ):=Finset.univ.image (fun d:Fin k→Fin ⌈N⌉₊=>fun i=>(d i:ℕ))
  have hB(d:Fin k→ℕ):d∈B↔∀ i,d i<⌈N⌉₊:=by
    constructor
    · intro hd;obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hd;exact fun i=>(x i).isLt
    · intro hd;exact Finset.mem_image.mpr ⟨fun i=>⟨d i,hd i⟩,Finset.mem_univ _,rfl⟩
  have hsub:lam.support⊆B:=by
    intro d hd
    apply (hB d).mpr
    intro i
    by_contra! hn
    have hz:=compact_marked_real_supported e u a h N A ha ha' hh hcap hN he d i ((Nat.le_ceil N).trans (by exact_mod_cast hn))
    have hnz:=Finsupp.mem_support_iff.mp hd
    change compactCappedCoeff e u a h N W y A d≠0 at hnz
    unfold compactCappedCoeff at hnz
    split_ifs at hnz <;> simp_all
  have hS(d f:Fin k→ℕ):
      (lam d*lam f*compactPrimeDensity W d f:ℝ)=
      if compactTupleMarked W y (e (.inl 0)) (e (.inl 1)) (d,f) then
        (compactMarkedRealCoefficient e u a h N A d)*(compactMarkedRealCoefficient e u a h N A f)/
        ((W.totient:ℝ)*∏ j,((Nat.lcm (d j) (f j)).totient:ℝ))
      else 0:=by
    by_cases hA:compactTupleMarked W y (e (.inl 0)) (e (.inl 1)) (d,f)
    · obtain ⟨hd,hf⟩:=compact_capped_coeff_admissible e u a h N W y A (d,f) hA
      change compactCappedCoeff _ _ _ _ _ _ _ _ d*compactCappedCoeff _ _ _ _ _ _ _ _ f*compactPrimeDensity W d f=_
      rw [if_pos hA,hd,hf]
      simp [compactPrimeDensity,hA.1,div_eq_mul_inv,mul_assoc]
    · rw [if_neg hA]
      by_cases hd:d∈lam.support
      · by_cases hf:f∈lam.support
        · have hd':=compact_capped_support_shape e u a h N W y A ha ha' hh hcap hN he d hd
          have hf':=compact_capped_support_shape e u a h N W y A ha ha' hh hcap hN he f hf
          have hbad:¬compactTupleAllowed W (d,f):=by
            intro H
            apply hA
            exact ⟨H,⟨hd'.2.1,hf'.2.1⟩,fun p hp h=>h.elim (hd'.2.2.2 p hp) (hf'.2.2.2 p hp)⟩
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
  have hBox:B×ˢ B=compactTupleBox k ⌈N⌉₊:=by
    ext d
    rw [Finset.mem_product,compact_mem_tuple_box,hB,hB]
  change (W.totient:ℂ)*↑(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W d f)=_
  rw [hSum]
  simp_rw [hS]
  push_cast
  let G : ((Fin k→ℕ)×(Fin k→ℕ))→ℂ:=fun d=>if compactTupleMarked W y (e (.inl 0)) (e (.inl 1)) d then
    (compactMarkedRealCoefficient e u a h N A d.1:ℂ)*(compactMarkedRealCoefficient e u a h N A d.2:ℂ)/
      ((W.totient:ℂ)*∏ j,((Nat.lcm (d.1 j) (d.2 j)).totient:ℂ)) else 0
  have hG:(∑ x∈B,∑ z∈B,((if compactTupleMarked W y (e (.inl 0)) (e (.inl 1)) (x,z) then
      compactMarkedRealCoefficient e u a h N A x*compactMarkedRealCoefficient e u a h N A z/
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
  rw [hG]
  rw [hBox,Finset.sum_filter]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  unfold G
  by_cases H:compactTupleMarked W y (e (.inl 0)) (e (.inl 1)) d
  · rw [if_pos H]
    unfold compactMarkedTupleWeight
    push_cast
    have hW0:(W.totient:ℂ)≠0:=by exact_mod_cast (Nat.totient_pos.mpr hW).ne'
    field_simp [hW0]
    simp [H]
  · simp [H]
#print axioms compact_capped_main_sum
end
end Erdos287.CompactPole
