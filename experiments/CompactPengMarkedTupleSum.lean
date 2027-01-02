import CompactPengDecorationMarkedEquiv
import CompactPengConcreteFiniteMoment
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory Erdos287.ZeroMomentMellin Erdos287.SinglePrimeMoment Erdos287.BFMCoefficients Erdos287.EulerFactors
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def compactMarkedTupleWeight {k n:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    (u:ℝ→ℝ) (a h N:ℝ) (A:Finset (Fin k→Fin k)) (d:(Fin k→ℕ)×(Fin k→ℕ)):ℂ :=
    (compactMarkedRealCoefficient e u a h N A d.1:ℂ)*
    (compactMarkedRealCoefficient e u a h N A d.2:ℂ)/
    ∏ i, ((Nat.lcm (d.1 i) (d.2 i)).totient:ℂ)

theorem compact_marked_finite_reindex {k n W:ℕ} (e:(Fin 2⊕Fin n)≃Fin k)
    (u:ℝ→ℝ) (a h N:ℝ) (y:ℕ) (A:Finset (Fin k→Fin k)) (S:Finset (PrimeDecoration k W)):
    ∃ T:Finset ((Fin k→ℕ)×(Fin k→ℕ)),
      (∀ d∈T,compactTupleMarked W y (e (.inl 0)) (e (.inl 1)) d) ∧
      (∑ p∈S,compactFiniteMarkedState e u a h N y A p)=
      ∑ d∈T,compactMarkedTupleWeight e u a h N A d :=by
  classical
  let P:PrimeDecoration k W→Prop:=compactCappedAllowed y (e (.inl 0)) (e (.inl 1))
  let T:Finset ((Fin k→ℕ)×(Fin k→ℕ)) :=(S.filter P).image assemble
  refine ⟨T,?_,?_⟩
  · intro d hd
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hd
    exact (compact_capped_allowed_iff y _ _ p).mp (Finset.mem_filter.mp hp).2
  · unfold T
    rw [Finset.sum_image (fun _ _ _ _ h=>assemble_injective h)]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    unfold P compactFiniteMarkedState compactMarkedTupleWeight
    rfl

/-- A finite, explicit arithmetic divisor-tuple moment is close to the
physical moment; no Euler integral or state enumeration occurs in the statement. -/
theorem compact_concrete_tuple_moment (n D y:ℕ) (hn:1998≤n)
    (hk:10^20≤(n+2:ℝ)) (hl:8000000<Real.log (n+2:ℝ))
    (δ a:ℝ) (hd:1/1000000≤δ) (hd1:δ≤1) (ha:0<a) (ha':a≤1/2)
    (haLow:1/a≤(n+2:ℝ)^3) (hD:0<D) (hDb:D≤2^((n+2)^10))
    {N:ℝ} (hN:1<N) (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (hy:2≤y) (hylog:80≤Real.log y) (hyupper:Real.log y≤(Real.log N)^(1/3:ℝ)) :
    let h:ℝ:=(99/100)*δ/((n+2:ℝ)*Real.log (n+2:ℝ))
    let U:ℕ:=2^(2*(n+2)^6)
    let e:=compactJointOrder n
    ∃ u:ℝ→ℝ,∃ T:Finset ((Fin (n+2)→ℕ)×(Fin (n+2)→ℕ)),
      (∀ d∈T,compactTupleMarked (preSieveModulus U D) y (e (.inl 0)) (e (.inl 1)) d) ∧
      Antitone u ∧ (∀ t,0≤u t) ∧ (∀ t,u t≤1) ∧ (∀ t≤0,u t=1) ∧ (∀ t≥1,u t=0) ∧
    ‖((preSievedPrimeProduct y (preSieveModulus U D):ℂ)⁻¹*frozenPrimeProduct U D^n*(Real.log N:ℂ)^n)*
      (∑ d∈T,compactMarkedTupleWeight e u a h N (compactJointAdmissible n h δ) d)-
      ((h^(n+4)*fullMoment n 2 (n+1) u h δ:ℝ):ℂ)‖≤(1/10000000000:ℝ)/((n+2:ℝ)^(4*(n+2))) :=by
  let h:ℝ:=(99/100)*δ/((n+2:ℝ)*Real.log (n+2:ℝ))
  obtain ⟨u,S,hanti,h0,h1,hs,he,hB⟩:=compact_concrete_finite_moment n D y hn hk hl δ a hd hd1 ha ha' haLow hD hDb hN hscale hy hylog hyupper
  obtain ⟨T,hT,hEq⟩:=compact_marked_finite_reindex (compactJointOrder n) u a h N y (compactJointAdmissible n h δ) S
  refine ⟨u,T,hT,hanti,h0,h1,hs,he,?_⟩
  rw [←hEq]
  exact hB
#print axioms compact_marked_finite_reindex
#print axioms compact_concrete_tuple_moment
end
end Erdos287.CompactPole
