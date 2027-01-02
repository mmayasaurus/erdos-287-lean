import CompactPengMarkedTupleSum
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory Erdos287.ZeroMomentMellin Erdos287.SinglePrimeMoment Erdos287.BFMCoefficients Erdos287.EulerFactors
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def compactTupleBox (k B:ℕ):Finset ((Fin k→ℕ)×(Fin k→ℕ)):=
  (Finset.univ : Finset ((Fin k→Fin B)×(Fin k→Fin B))).image
    (fun d=>((fun i=>(d.1 i:ℕ)),(fun i=>(d.2 i:ℕ))))

theorem compact_mem_tuple_box {k B:ℕ} (d:(Fin k→ℕ)×(Fin k→ℕ)):
    d∈compactTupleBox k B ↔ (∀ i,d.1 i<B)∧(∀ i,d.2 i<B):=by
  constructor
  · intro hd
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hd
    exact ⟨fun i=>(x.1 i).isLt,fun i=>(x.2 i).isLt⟩
  · intro ⟨hl,hr⟩
    apply Finset.mem_image.mpr
    exact ⟨(fun i=>⟨d.1 i,hl i⟩,fun i=>⟨d.2 i,hr i⟩),Finset.mem_univ _,rfl⟩

theorem compact_tuple_weight_zero_outside {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    (u:ℝ→ℝ) (a h N:ℝ) (A:Finset (Fin k→Fin k))
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(k:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0)
    (d:(Fin k→ℕ)×(Fin k→ℕ)) (hd:d∉compactTupleBox k ⌈N⌉₊):
    compactMarkedTupleWeight e u a h N A d=0:=by
  rw [compact_mem_tuple_box] at hd
  push_neg at hd
  unfold compactMarkedTupleWeight
  by_cases hL:∀ i,d.1 i<⌈N⌉₊
  · obtain ⟨i,hi⟩:=hd hL
    have hNa:N≤(d.2 i:ℝ):=(Nat.le_ceil N).trans (by exact_mod_cast hi)
    rw [compact_marked_real_supported e u a h N A ha ha' hh hcap hN he d.2 i hNa]
    simp
  · push_neg at hL
    obtain ⟨i,hi⟩:=hL
    have hNa:N≤(d.1 i:ℝ):=(Nat.le_ceil N).trans (by exact_mod_cast hi)
    rw [compact_marked_real_supported e u a h N A ha ha' hh hcap hN he d.1 i hNa]
    simp

/-- Exact sum over the entire explicit finite tuple box, rather than
an existential subcollection of allowed tuples. -/
theorem compact_marked_full_tuple_sum {k n W:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    (u:ℝ→ℝ) (a h N:ℝ) (y:ℕ) (A:Finset (Fin k→Fin k))
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(k:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0) :
    (∑' p:PrimeDecoration k W,compactFiniteMarkedState e u a h N y A p)=
      ∑ d∈(compactTupleBox k ⌈N⌉₊).filter (compactTupleMarked W y (e (.inl 0)) (e (.inl 1))),
        compactMarkedTupleWeight e u a h N A d :=by
  classical
  let H:=compactFiniteMarkedState (W:=W) e u a h N y A
  let T:Finset ((Fin k→ℕ)×(Fin k→ℕ)):=(compactTupleBox k ⌈N⌉₊).filter (compactTupleMarked W y (e (.inl 0)) (e (.inl 1)))
  have hf:((assemble (k:=k) (W:=W)) ⁻¹' (T:Set ((Fin k→ℕ)×(Fin k→ℕ)))).Finite:=T.finite_toSet.preimage assemble_injective.injOn
  let S:=hf.toFinset
  have hS(p:PrimeDecoration k W):p∈S↔assemble p∈T:=hf.mem_toFinset
  have hs0 (p:PrimeDecoration k W)(hp:p∉S):H p=0:=by
    unfold H compactFiniteMarkedState
    by_cases hA:compactCappedAllowed y (e (.inl 0)) (e (.inl 1)) p
    · rw [if_pos hA]
      have hT:assemble p∉T:=fun ht=>hp ((hS p).mpr ht)
      have hB:assemble p∉compactTupleBox k ⌈N⌉₊:=fun hb=>hT (Finset.mem_filter.mpr ⟨hb,(compact_capped_allowed_iff y _ _ p).mp hA⟩)
      exact compact_tuple_weight_zero_outside e u a h N A ha ha' hh hcap hN he (assemble p) hB
    · simp [hA]
  change (∑' p,H p)=∑ d∈T,_
  rw [tsum_eq_sum (s:=S) hs0]
  have hImage:S.image assemble=T:=by
    ext d
    constructor
    · intro hd
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hd
      exact (hS p).mp hp
    · intro hd
      obtain ⟨p,hp⟩:=compact_assemble_surjective d (Finset.mem_filter.mp hd).2.1
      apply Finset.mem_image.mpr
      exact ⟨p,(hS p).mpr (hp.symm ▸ hd),hp⟩
  rw [←hImage,Finset.sum_image (fun _ _ _ _ h=>assemble_injective h)]
  apply Finset.sum_congr rfl
  intro p hp
  have hA:compactCappedAllowed y (e (.inl 0)) (e (.inl 1)) p:=
    (compact_capped_allowed_iff y _ _ p).mpr (Finset.mem_filter.mp ((hS p).mp hp)).2
  simp [H,compactFiniteMarkedState,compactMarkedTupleWeight,hA]
#print axioms compact_mem_tuple_box
#print axioms compact_tuple_weight_zero_outside
#print axioms compact_marked_full_tuple_sum
end
end Erdos287.CompactPole
