import CompactPengActualPairError
namespace Erdos287.CompactPole
noncomputable section
open Set
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

theorem compact_marked_coeff_squarefree {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    (u:ℝ→ℝ) (a h N:ℝ) (A:Finset (Fin k→Fin k)) (d:Fin k→ℕ)
    (hd:compactMarkedRealCoefficient e u a h N A d≠0):
    (∀ i,Squarefree (d i)) ∧ d (e (.inl 0))=1:=by
  classical
  have hfirst:d (e (.inl 0))=1:=by
    by_contra h; exact hd (by unfold compactMarkedRealCoefficient; rw [if_neg h])
  refine ⟨?_,hfirst⟩
  intro i
  by_cases hi:i=e (.inl 0)
  · rw [hi,hfirst]; simp
  · by_cases hj:i=e (.inl 1)
    · subst i
      by_contra hb
      apply hd
      unfold compactMarkedRealCoefficient
      rw [if_pos hfirst,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hb]
      simp
    · by_contra hb
      apply hd
      unfold compactMarkedRealCoefficient
      rw [if_pos hfirst]
      have hz:(∑ j∈A,∏ l,if l=e (.inl 0)∨l=e (.inl 1) then
        kernelExtPrimitive (compactPhysicalCell u h (j l)) u h 1 0 else
        (ArithmeticFunction.moebius (d l):ℝ)*kernelExtPrimitive (compactPhysicalCell u h (j l)) u h 1 (Real.log (d l)/Real.log N))=0:=by
        apply Finset.sum_eq_zero
        intro j hj'
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [if_neg (not_or.mpr ⟨hi,hj⟩),ArithmeticFunction.moebius_eq_zero_of_not_squarefree hb]
        simp
      rw [hz,mul_zero]

theorem compact_capped_support_shape {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    (u:ℝ→ℝ) (a h N:ℝ) (W y:ℕ) (A:Finset (Fin k→Fin k))
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(k:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0)
    (d:Fin k→ℕ)
    (hd:d∈(compactCappedFinsupp e u a h N W y A ha ha' hh hcap hN he).support):
    (∀ i,Squarefree (d i)) ∧ d (e (.inl 0))=1 ∧
      (∀ i,(d i).Coprime W) ∧ (∀ p:ℕ,p.Prime→p∣d (e (.inl 1))→p≤y) :=by
  have hn:=Finsupp.mem_support_iff.mp hd
  change compactCappedCoeff e u a h N W y A d≠0 at hn
  unfold compactCappedCoeff at hn
  split_ifs at hn with H
  · obtain ⟨hs,hf⟩:=compact_marked_coeff_squarefree e u a h N A d hn
    exact ⟨hs,hf,H.2.1,H.2.2⟩
  · exact (hn rfl).elim
#print axioms compact_marked_coeff_squarefree
#print axioms compact_capped_support_shape
end
end Erdos287.CompactPole
