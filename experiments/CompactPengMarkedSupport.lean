import CompactPengMarkedCoeffReal
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- Physical inverse coefficient with the two marked coordinates pinned. -/
def compactMarkedRealCoefficient {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    (u:ℝ→ℝ) (a h N:ℝ) (A:Finset (Fin k→Fin k)) (d:Fin k→ℕ):ℝ :=
    if d (e (.inl 0))=1 then
    ((ArithmeticFunction.moebius (d (e (.inl 1))):ℝ)*compactSmallProfile u a (Real.log (d (e (.inl 1)))/Real.log N))*
      ∑ j∈A,∏ i, if i=e (.inl 0)∨i=e (.inl 1) then
        kernelExtPrimitive (compactPhysicalCell u h (j i)) u h 1 0
      else (ArithmeticFunction.moebius (d i):ℝ)*kernelExtPrimitive
        (compactPhysicalCell u h (j i)) u h 1 (Real.log (d i)/Real.log N)
    else 0

theorem compact_small_profile_zero_above (u:ℝ→ℝ) (a t:ℝ)
    (ha:0<a) (ha':a≤1/2) (ht:1≤t) (he:∀ x≥1,u x=0) :
    compactSmallProfile u a t=0:=by
  unfold compactSmallProfile
  rw [he (t/a-1) (by have hh:2≤t/a:=(le_div_iff₀ ha).2 (by linarith); linarith),mul_zero]

theorem compact_marked_real_supported {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    (u:ℝ→ℝ) (a h N:ℝ) (A:Finset (Fin k→Fin k))
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(k:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0)
    (d:Fin k→ℕ) (i:Fin k) (hd:N≤(d i:ℝ)) :
    compactMarkedRealCoefficient e u a h N A d=0:=by
  classical
  have hlog:Real.log N≤Real.log (d i):=Real.log_le_log (by linarith) hd
  have ht:1≤Real.log (d i)/Real.log N:=(le_div_iff₀ (Real.log_pos hN)).2 (by simpa using hlog)
  unfold compactMarkedRealCoefficient
  split_ifs with h1
  · by_cases hi:i=e (.inl 0)
    · subst i
      rw [h1] at hd
      norm_num at hd
      linarith
    · by_cases hj:i=e (.inl 1)
      · subst i
        rw [compact_small_profile_zero_above u a _ ha ha' ht he,mul_zero,zero_mul]
      · have hs:(∑ j∈A,∏ l, if l=e (.inl 0)∨l=e (.inl 1) then
          kernelExtPrimitive (compactPhysicalCell u h (j l)) u h 1 0
          else (ArithmeticFunction.moebius (d l):ℝ)*kernelExtPrimitive
          (compactPhysicalCell u h (j l)) u h 1 (Real.log (d l)/Real.log N))=0:=by
          apply Finset.sum_eq_zero
          intro j hj'
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          rw [if_neg (not_or.mpr ⟨hi,hj⟩)]
          have hEnd:=compact_safe_cell_end u h (compactCellA (j i)) (compactCellC (j i)) 1 hh he
            (compact_cell_shifts_endpoint k h hh (j i) hcap).1
            (compact_cell_shifts_endpoint k h hh (j i) hcap).2
          have hInt:(∫ x in (Real.log (d i)/Real.log N)..1,compactPhysicalCell u h (j i) x)=∫ x in (Real.log (d i)/Real.log N)..1,(0:ℝ):=by
            apply intervalIntegral.integral_congr
            intro x hx
            rw [Set.uIcc_of_ge ht] at hx
            exact hEnd x hx.1
          simp [kernelExtPrimitive,hInt]
        rw [hs,mul_zero]
  · rfl

theorem compact_marked_real_finite {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    (u:ℝ→ℝ) (a h N:ℝ) (A:Finset (Fin k→Fin k))
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(k:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0) :
    (Function.support (compactMarkedRealCoefficient e u a h N A)).Finite :=by
  classical
  let B:ℕ:=⌈N⌉₊
  let S:Finset (Fin k→ℕ):=Finset.univ.image (fun d:Fin k→Fin B=>fun i=>(d i:ℕ))
  apply S.finite_toSet.subset
  intro d hd
  have hB (i:Fin k):d i<B:=by
    by_contra! hb
    have hNa:N≤(d i:ℝ):=(Nat.le_ceil N).trans (by exact_mod_cast hb)
    exact hd (compact_marked_real_supported e u a h N A ha ha' hh hcap hN he d i hNa)
  apply Finset.mem_image.mpr
  exact ⟨fun i=>⟨d i,hB i⟩,Finset.mem_univ _,rfl⟩
#print axioms compact_small_profile_zero_above
#print axioms compact_marked_real_supported
#print axioms compact_marked_real_finite
end
end Erdos287.CompactPole
