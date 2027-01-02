import CompactPengConcreteZeroCountError
import CompactPengMarkedFullTupleSum
namespace Erdos287.CompactPole
noncomputable section
open Set
local instance (p:Prop):Decidable p:=Classical.propDecidable p
set_option maxHeartbeats 1000000

def compactZeroTupleWeight (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ) (d:(Fin (n+2)→ℕ)×(Fin (n+2)→ℕ)):ℂ:=
  (compactJointRealCoefficient n u h δ N d.1:ℂ)*(compactJointRealCoefficient n u h δ N d.2:ℂ)/
    ∏ j,(Nat.lcm (d.1 j) (d.2 j):ℂ)

theorem compact_zero_decoration_sum (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ)
    (W:ℕ) (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0):
    (∑' p:PrimeDecoration (n+2) W,compactZeroTupleWeight n u h δ N (assemble p))=
      ∑ d∈(compactTupleBox (n+2) ⌈N⌉₊).filter (compactTupleAllowed W),compactZeroTupleWeight n u h δ N d:=by
  classical
  let T:Finset ((Fin (n+2)→ℕ)×(Fin (n+2)→ℕ)):=(compactTupleBox (n+2) ⌈N⌉₊).filter (compactTupleAllowed W)
  have hf:((assemble (k:=n+2) (W:=W)) ⁻¹' (T:Set ((Fin (n+2)→ℕ)×(Fin (n+2)→ℕ)))).Finite:=T.finite_toSet.preimage assemble_injective.injOn
  let S:=hf.toFinset
  have hS(p:PrimeDecoration (n+2) W):p∈S↔assemble p∈T:=hf.mem_toFinset
  have hs0 (p:PrimeDecoration (n+2) W)(hp:p∉S):compactZeroTupleWeight n u h δ N (assemble p)=0:=by
    have hT:assemble p∉T:=fun ht=>hp ((hS p).mpr ht)
    have hB:assemble p∉compactTupleBox (n+2) ⌈N⌉₊:=fun hb=>hT (Finset.mem_filter.mpr ⟨hb,compact_assemble_allowed p⟩)
    rw [compact_mem_tuple_box] at hB
    push_neg at hB
    unfold compactZeroTupleWeight
    by_cases hL:∀ i,(assemble p).1 i<⌈N⌉₊
    · obtain ⟨i,hi⟩:=hB hL
      rw [compact_joint_coefficient_supported n u h δ N hh hcap hN he (assemble p).2 i ((Nat.le_ceil N).trans (by exact_mod_cast hi))]
      simp
    · push_neg at hL
      obtain ⟨i,hi⟩:=hL
      rw [compact_joint_coefficient_supported n u h δ N hh hcap hN he (assemble p).1 i ((Nat.le_ceil N).trans (by exact_mod_cast hi))]
      simp
  rw [tsum_eq_sum (s:=S) hs0]
  have hImage:S.image assemble=T:=by
    ext d
    constructor
    · intro hd;obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hd;exact (hS p).mp hp
    · intro hd
      obtain ⟨p,hp⟩:=compact_assemble_surjective d (Finset.mem_filter.mp hd).2
      exact Finset.mem_image.mpr ⟨p,(hS p).mpr (hp.symm ▸ hd),hp⟩
  change (∑ p∈S,compactZeroTupleWeight n u h δ N (assemble p))=∑ d∈T,compactZeroTupleWeight n u h δ N d
  rw [←hImage,Finset.sum_image (fun _ _ _ _ h=>assemble_injective h)]

theorem compact_zero_coeff_admissible (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ) (W:ℕ)
    (d:(Fin (n+2)→ℕ)×(Fin (n+2)→ℕ)) (hd:compactTupleAllowed W d):
    compactZeroCoeff n u h δ N W d.1=compactJointRealCoefficient n u h δ N d.1∧
    compactZeroCoeff n u h δ N W d.2=compactJointRealCoefficient n u h δ N d.2:=by
  constructor
  · unfold compactZeroCoeff
    rw [if_pos ⟨fun i=>Nat.pos_of_ne_zero (hd.1 i).1.ne_zero,fun i=>(hd.2.1 i).1⟩]
  · unfold compactZeroCoeff
    rw [if_pos ⟨fun i=>Nat.pos_of_ne_zero (hd.1 i).2.ne_zero,fun i=>(hd.2.1 i).2⟩]

theorem compact_zero_main_sum (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ) (W:ℕ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0) (hW:0<W):
    let lam:=compactZeroFinsupp n u h δ N W hh hcap hN he
    ((W:ℂ)*((∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactZeroDensity W d f:ℝ):ℂ))=
      ∑ d∈(compactTupleBox (n+2) ⌈N⌉₊).filter (compactTupleAllowed W),compactZeroTupleWeight n u h δ N d:=by
  classical
  let lam:=compactZeroFinsupp n u h δ N W hh hcap hN he
  let B:Finset (Fin (n+2)→ℕ):=Finset.univ.image (fun d:Fin (n+2)→Fin ⌈N⌉₊=>fun i=>(d i:ℕ))
  have hB(d:Fin (n+2)→ℕ):d∈B↔∀ i,d i<⌈N⌉₊:=by
    constructor
    · intro hd;obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hd;exact fun i=>(x i).isLt
    · intro hd;exact Finset.mem_image.mpr ⟨fun i=>⟨d i,hd i⟩,Finset.mem_univ _,rfl⟩
  have hsub:lam.support⊆B:=by
    intro d hd
    apply (hB d).mpr
    intro i
    by_contra! hn
    have hz:=compact_joint_coefficient_supported n u h δ N hh hcap hN he d i ((Nat.le_ceil N).trans (by exact_mod_cast hn))
    exact (compact_zero_finsupp_shape n u h δ N W hh hcap hN he d hd).2.2.2.1 hz
  have hS(d f:Fin (n+2)→ℕ):
      (lam d*lam f*compactZeroDensity W d f:ℝ)=
      if compactTupleAllowed W (d,f) then
        (compactJointRealCoefficient n u h δ N d)*(compactJointRealCoefficient n u h δ N f)/
        ((W:ℝ)*∏ j,(Nat.lcm (d j) (f j):ℝ))
      else 0:=by
    by_cases hA:compactTupleAllowed W (d,f)
    · obtain ⟨hd,hf⟩:=compact_zero_coeff_admissible n u h δ N W (d,f) hA
      change compactZeroCoeff _ _ _ _ _ _ d*compactZeroCoeff _ _ _ _ _ _ f*compactZeroDensity W d f=_
      rw [if_pos hA,hd,hf]
      simp [compactZeroDensity,hA,div_eq_mul_inv,mul_assoc]
    · simp [compactZeroDensity,hA]
  have hSum:(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactZeroDensity W d f)=
       ∑ d∈B,∑ f∈B,lam d*lam f*compactZeroDensity W d f:=by
    calc
      _=∑ d∈B,∑ f∈lam.support,lam d*lam f*compactZeroDensity W d f:=by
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
  change (W:ℂ)*↑(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactZeroDensity W d f)=_
  rw [hSum]
  simp_rw [hS]
  push_cast
  let G:((Fin (n+2)→ℕ)×(Fin (n+2)→ℕ))→ℂ:=fun d=>if compactTupleAllowed W d then
    (compactJointRealCoefficient n u h δ N d.1:ℂ)*(compactJointRealCoefficient n u h δ N d.2:ℂ)/
      ((W:ℂ)*∏ j,(Nat.lcm (d.1 j) (d.2 j):ℂ)) else 0
  have hG:(∑ x∈B,∑ z∈B,((if compactTupleAllowed W (x,z) then
      compactJointRealCoefficient n u h δ N x*compactJointRealCoefficient n u h δ N z/
        ((W:ℝ)*∏ j,(Nat.lcm (x j) (z j):ℝ)) else 0):ℂ))=∑ d∈B×ˢ B,G d:=by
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
  split_ifs <;> simp [compactZeroTupleWeight,mul_div_assoc,div_eq_mul_inv,mul_inv_rev,Nat.cast_ne_zero.mpr hW.ne',mul_comm,mul_left_comm,mul_assoc]
#print axioms compact_zero_decoration_sum
#print axioms compact_zero_main_sum
end
end Erdos287.CompactPole
