import CompactPengMarkedSupport
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin Erdos287.SinglePrimeMoment Erdos287.BFMCoefficients Erdos287.EulerFactors
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- A finite arithmetic state weight using the actual compact physical coefficients. -/
def compactFiniteMarkedState {k n W:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    (u:ℝ→ℝ) (a h N:ℝ) (y:ℕ) (A:Finset (Fin k→Fin k)) (p:PrimeDecoration k W):ℂ :=
    if compactCappedAllowed y (e (.inl 0)) (e (.inl 1)) p then
      (compactMarkedRealCoefficient e u a h N A (assemble p).1:ℂ)*
      (compactMarkedRealCoefficient e u a h N A (assemble p).2:ℂ) /
      ∏ i, ((Nat.lcm ((assemble p).1 i) ((assemble p).2 i)).totient:ℂ)
    else 0

theorem compact_finite_marked_state_support {k n W:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    (u:ℝ→ℝ) (a h N:ℝ) (y:ℕ) (A:Finset (Fin k→Fin k))
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(k:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0) :
    (Function.support (compactFiniteMarkedState (W:=W) e u a h N y A)).Finite :=by
  let S:=Function.support (compactMarkedRealCoefficient e u a h N A)
  have hs:S.Finite:=compact_marked_real_finite e u a h N A ha ha' hh hcap hN he
  apply ((hs.prod hs).preimage assemble_injective.injOn).subset
  intro p hp
  change compactFiniteMarkedState e u a h N y A p≠0 at hp
  change assemble p∈S×ˢ S
  unfold compactFiniteMarkedState at hp
  split_ifs at hp with h'
  · constructor
    · intro hz
      change compactMarkedRealCoefficient e u a h N A (assemble p).1=0 at hz
      simp [hz] at hp
    · intro hz
      change compactMarkedRealCoefficient e u a h N A (assemble p).2=0 at hz
      simp [hz] at hp
  · exact False.elim (hp rfl)

/-- The infinite expansion of the joint marked moment is exactly a finite
sum once the inverse coefficients are supported. -/
theorem compact_joint_finite_state_sum {k n U D y:ℕ} (e:(Fin 2⊕Fin n)≃Fin k) {N:ℝ} (hN:1<N)
    (f:Fin k→Fin k→ℝ→ℂ) (A:Finset (Fin k→Fin k)) (g:ℝ→ℂ)
    (u:ℝ→ℝ) (a h:ℝ)
    (hK:Integrable (compactAugPairDensity k f A g))
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(k:ℝ)*h≤1) (he:∀ t≥1,u t=0)
    (hc:∀ d:Fin k→ℕ,d (e (.inl 0))=1→compactMarkedCoeff e N f A g d=(compactMarkedRealCoefficient e u a h N A d:ℂ)) :
    ∃ S:Finset (PrimeDecoration k (preSieveModulus U D)),
      (∫ z,compactJointEulerIntegrand e U D y N f A g z) =
        ((preSievedPrimeProduct y (preSieveModulus U D):ℂ)⁻¹*frozenPrimeProduct U D^n*(Real.log N:ℂ)^n)*
        ∑ p∈S,compactFiniteMarkedState e u a h N y A p :=by
  let W:=preSieveModulus U D
  let H:=compactFiniteMarkedState (W:=W) e u a h N y A
  have hs:(Function.support H).Finite:=compact_finite_marked_state_support e u a h N y A ha ha' hh hcap hN he
  refine ⟨hs.toFinset,?_⟩
  rw [compact_joint_state_integral e hN f A g hK]
  congr 1
  have hEval(p:PrimeDecoration k W):
      (∫ z:CompactAugCoord k,compactAugPairDensity k f A g z *
        decorationProduct (fun (q:OutsidePrime W) v=>markedCappedStateWeight N y (e (.inl 0)) (e (.inl 1)) q v
          (compactExpandedFrequency e z.1.1 z.2.1) (compactExpandedFrequency e z.1.2 z.2.2)) p)=H p:=by
    rw [compact_capped_integrand_factor e N y f A g p]
    unfold H compactFiniteMarkedState
    split_ifs with hp
    · obtain ⟨h1,h2⟩:=compact_capped_mark_one y _ _ p hp
      rw [hc _ h1,hc _ h2]
    · rfl
  change (∑' p:PrimeDecoration k W, _) = ∑ p∈hs.toFinset,H p
  apply Eq.trans (tsum_congr hEval)
  apply tsum_eq_sum
  intro p hp
  by_contra hn
  exact hp (hs.mem_toFinset.mpr hn)
#print axioms compact_finite_marked_state_support
#print axioms compact_joint_finite_state_sum
end
end Erdos287.CompactPole
