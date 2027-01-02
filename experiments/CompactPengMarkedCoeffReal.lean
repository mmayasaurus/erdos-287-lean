import CompactPengMarkedCoeffInversion
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform
set_option maxHeartbeats 1000000

theorem compact_capped_mark_one {k W:ℕ} (y:ℕ) (i j:Fin k) (a:PrimeDecoration k W)
    (ha:compactCappedAllowed y i j a) : (assemble a).1 i=1 ∧ (assemble a).2 i=1 :=by
  unfold assemble
  constructor
  · have he:leftPrimes a i=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hm,h⟩:=Finset.mem_filter.mp hp
      have hh:stateAllowed i (a p):=(ha p hm).1
      rcases h with h|h <;> simp [h,stateAllowed] at hh
    simp [he]
  · have he:rightPrimes a i=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hm,h⟩:=Finset.mem_filter.mp hp
      have hh:stateAllowed i (a p):=(ha p hm).1
      rcases h with h|h <;> simp [h,stateAllowed] at hh
    simp [he]

theorem compact_capped_mark_small {k W:ℕ} (y:ℕ) (i j:Fin k) (a:PrimeDecoration k W)
    (ha:compactCappedAllowed y i j a) (p:OutsidePrime W) :
    ((p:ℕ)∣(assemble a).1 j ∨ (p:ℕ)∣(assemble a).2 j) → (p:ℕ)≤y :=by
  intro h
  rw [prime_dvd_assemble_left,prime_dvd_assemble_right] at h
  have hm:p∈a.support:=by
    rw [Finsupp.mem_support_iff]
    rcases h with (h|h)|(h|h) <;> rw [h] <;> change _≠PrimeState.absent <;> intro hz <;> cases hz
  rcases (ha p hm).2 with hp|hp
  · exact hp
  · rcases h with (h|h)|(h|h) <;> simp [h,stateAllowed] at hp

theorem compact_small_mellin_coefficient (u:ℝ→ℝ) (a N:ℝ) (d:ℕ)
    (hc:Continuous (fun t:ℝ=>((Real.exp t*compactSmallProfile u a t:ℝ):ℂ)))
    (hi:Integrable (fun t:ℝ=>((Real.exp t*compactSmallProfile u a t:ℝ):ℂ)))
    (hFI:Integrable (𝓕 (fun t:ℝ=>((Real.exp t*compactSmallProfile u a t:ℝ):ℂ)))) :
    (∫ s,compactSmallMellin u a s*oneDivisorFactor N d s)=
      (ArithmeticFunction.moebius d:ℂ)*(compactSmallProfile u a (Real.log d/Real.log N):ℝ) :=by
  let P:ℝ→ℂ:=fun t=>compactSmallProfile u a t
  have hEq:compactSmallMellin u a=compactPrimitiveMellin P:=by
    funext s
    unfold compactSmallMellin compactPrimitiveMellin P
    simp only [Complex.ofReal_mul]
  rw [hEq]
  apply compact_primitive_divisor_coeff P N d <;> simpa only [P,←Complex.ofReal_mul] 
    using (by assumption)

theorem compact_marked_exact_inverse {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    (N:ℝ) (f P:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (g:ℝ→ℂ)
    (Q:ℝ→ℂ) (d:Fin k→ℕ)
    (hd:d (e (.inl 0))=1)
    (hI:∀ i j,Integrable (fun s=>f i j s*if i=e (.inl 0) ∨ i=e (.inl 1) then 1 else oneDivisorFactor N (d i) s))
    (hP:∀ i j,(∫ s,f i j s)=P i j 0)
    (hR:∀ i j,(∫ s,f i j s*oneDivisorFactor N (d i) s)=(ArithmeticFunction.moebius (d i):ℂ)*P i j (Real.log (d i)/Real.log N))
    (hQ:(∫ s,g s*oneDivisorFactor N (d (e (.inl 1))) s)=
      (ArithmeticFunction.moebius (d (e (.inl 1))):ℂ)*Q (Real.log (d (e (.inl 1)))/Real.log N)) :
    compactMarkedCoeff e N f A g d =
      ((ArithmeticFunction.moebius (d (e (.inl 1))):ℂ)*Q (Real.log (d (e (.inl 1)))/Real.log N))*
      ∑ j∈A,∏ i, if i=e (.inl 0)∨i=e (.inl 1) then P i (j i) 0
      else (ArithmeticFunction.moebius (d i):ℂ)*P i (j i) (Real.log (d i)/Real.log N) :=by
  classical
  rw [compact_marked_coefficient_factor e N f A g d hI,hQ]
  have h1:oneDivisorFactor N (d (e (.inl 0))) 0=1:=by
    rw [hd]
    simp [oneDivisorFactor,mellinExponential]
  rw [h1,one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.prod_congr rfl
  intro i hi
  split_ifs with h
  · simpa [h] using hP i (j i)
  · simpa [h] using hR i (j i)

#print axioms compact_capped_mark_one
#print axioms compact_capped_mark_small
#print axioms compact_small_mellin_coefficient
#print axioms compact_marked_exact_inverse
end
end Erdos287.CompactPole
