import CompactPengActualPairSource
import CompactPengPairDispersionIdentity
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 2000000
theorem compact_concrete_pair_count_conditional (n D:ℕ) (hn:1998≤n)
    (hk:10^20≤(n+2:ℝ)) (hl:8000000<Real.log (n+2:ℝ))
    (δ a:ℝ) (hd:1/1000000≤δ) (hd1:δ≤1) (ha:0<a) (ha':a≤1/2)
    (haLow:1/a≤(n+2:ℝ)^3) (hD:0<D) (hDb:D≤2^((n+2)^10))
    {N:ℝ} (hN:1<N) (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (L R:ℕ) (aSlope:Fin (n+2)→ℕ) (E:ℝ)
    (haD:∀ i,aSlope i≤D) (hR:(R:ℝ)≤40*N)
    (hδ:δ+2*a≤1/1000) (hNL:N≤L) (hLR:L≤R) (hwindow:N/1000≤(R:ℝ)-L)
    (hA:compactSlopeConditions aSlope (preSieveModulus (2^(2*(n+2)^6)) D))
    (hT:∀ r∈({L,R}:Finset ℕ), (aSlope (compactJointOrder n (.inl 0))*r+1:ℕ)≤N^(1001/1000:ℝ))
    (hE:0≤E)
    (hEb:E≤(10000000000000:ℝ)*((aSlope (compactJointOrder n (.inl 0))*L+1:ℕ):ℝ)^(31/32:ℝ)*(1+Real.log (aSlope (compactJointOrder n (.inl 0))*L+1:ℕ))^2+
           (10000000000000:ℝ)*((aSlope (compactJointOrder n (.inl 0))*R+1:ℕ):ℝ)^(31/32:ℝ)*(1+Real.log (aSlope (compactJointOrder n (.inl 0))*R+1:ℕ))^2)
    (hTh:compactThetaBound (aSlope (compactJointOrder n (.inl 0))*L+1) (aSlope (compactJointOrder n (.inl 0))*R+1) E)
    (u:ℝ→ℝ) (hu:ContDiff ℝ (60*(n+2)+60:ℕ) u) (hanti:Antitone u) (h0:∀ t,0≤u t)
    (h1:∀ t,u t≤1) (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (hD':∀ j≤60*(n+2)+60,∀ x:ℝ,|iteratedDeriv j u x|≤(2*(60*(n+2)+61:ℕ):ℝ)^j)
    (hgb:∀ s,4*((1+|s|)^(60*(n+2)+60)*‖compactSmallMellin u a s‖)≤(2:ℝ)^((n+2)^3))
    (hg:(∫ s,compactSmallMellin u a s)=1) 
    (h:ℝ) (hh:0<h) (hcap:(n+2:ℝ)*h≤1)
    (hdef:h=(99/100)*δ/((n+2:ℝ)*Real.log (n+2:ℝ)))
    (c:ℕ→₀ℝ) (density:ℕ→ℝ)
    (hg0:∀ m,0≤compactDivisorUpper c m)
    (hmajor:∀ m:ℕ,m.Prime→N≤(m:ℝ)→1≤compactDivisorUpper c m)
    (hmain:compactPairMain c density≤compactPairSurvivalProduct (compactRhoCutoff N) (compactLastSiftingPrime N)*compactPairFactor)
    (hdist:
      let U:ℕ:=2^(2*(n+2)^6)
      let W:=preSieveModulus U D
      let y:=compactRhoCutoff N
      let i:=compactJointOrder n (.inl 0)
      let j:=compactJointOrder n (.inl 1)
      let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he
      let I:=h^(n+4)*fullMoment n 2 (n+1) u h δ
      |compactPairD1 aSlope W L R i j lam c density|≤(1/100000:ℝ)*(((R:ℝ)-L)*I/compactZeroNormalization (n+2) U D N)):
    let U:ℕ:=2^(2*(n+2)^6)
    let W:=preSieveModulus U D
    let i:=compactJointOrder n (.inl 0)
    let j:=compactJointOrder n (.inl 1)
    let z:=compactZeroFinsupp n u h δ N W hh hcap hN he
    let I:=h^(n+4)*fullMoment n 2 (n+1) u h δ
    compactOrdinaryPairCount aSlope W L R i j z≤
      (2/(10767/20000)+3/10000+1/100000:ℝ)*(((R:ℝ)-L)*I/compactZeroNormalization (n+2) U D N) :=by
  let k:=n+2
  let U:ℕ:=2^(2*k^6)
  let W:=preSieveModulus U D
  let y:=compactRhoCutoff N
  let Q:=compactLastSiftingPrime N
  let i:=compactJointOrder n (.inl 0)
  let j:=compactJointOrder n (.inl 1)
  let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he
  let z:=compactZeroFinsupp n u h δ N W hh hcap hN he
  let I:=h^(n+4)*fullMoment n 2 (n+1) u h δ
  let X:ℝ:=(R:ℝ)-L
  let Z:=compactMarkedNormalization n U D y N
  let Zref:=X*I/compactZeroNormalization k U D N
  let S:=compactOrdinaryPrimeCount aSlope W L R i lam
  obtain ⟨hI,hS0,hS⟩:=compact_concrete_pair_source_upper n D hn hk hl δ a hd hd1 ha ha' haLow hD hDb hN hscale L R aSlope E haD hR hδ hNL hLR hwindow hA hT hE hEb hTh u hu hanti h0 h1 hs he hD' hgb hg h hh hcap hdef
  have hkN:10^4≤k:=by exact_mod_cast (show (10^4:ℝ)≤(n+2:ℝ) by linarith)
  have hX:0≤X:=by unfold X;linarith
  have hRef:=compact_pair_reference_two_stage n D N X I hkN hD hDb hN hscale hX hI.le
  have hV:0≤compactPairSurvivalProduct y Q:=(compact_pair_survival_le y Q).1
  have hSM: S*compactPairMain c density≤(2/(10767/20000)+3/10000:ℝ)*Zref:=by
    calc
      _≤S*(compactPairSurvivalProduct y Q*compactPairFactor):=mul_le_mul_of_nonneg_left hmain hS0
      _≤((1+1/100000:ℝ)*(X*I/(Z*Real.log N)))*(compactPairSurvivalProduct y Q*compactPairFactor):=
        mul_le_mul_of_nonneg_right hS (mul_nonneg hV compact_pair_factor_pos.le)
      _≤_ := by convert hRef using 1 <;> ring
  have hMaj:=compact_pair_majorization n u a h δ N W y L R ha ha' hh hcap hN hs he aSlope hA.1 hNL (compactDivisorUpper c) hg0 hmajor
  exact compact_pair_count_of_dispersion aSlope W L R i j z lam c density Zref hMaj hSM hdist
#print axioms compact_concrete_pair_count_conditional
end
end Erdos287.CompactPole
