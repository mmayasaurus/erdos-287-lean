import CompactPengPairSourceUpper
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 1500000
theorem compact_concrete_pair_source_upper (n D:ℕ) (hn:1998≤n)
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
    (hdef:h=(99/100)*δ/((n+2:ℝ)*Real.log (n+2:ℝ))) :
    let U:ℕ:=2^(2*(n+2)^6)
    let W:=preSieveModulus U D
    let y:=compactRhoCutoff N
    let i:=compactJointOrder n (.inl 0)
    let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he
    let I:=h^(n+4)*fullMoment n 2 (n+1) u h δ
    let Z:=compactMarkedNormalization n U D y N
    0<I ∧ 0≤compactOrdinaryPrimeCount aSlope W L R i lam ∧
      compactOrdinaryPrimeCount aSlope W L R i lam≤(1+1/100000:ℝ)*(((R:ℝ)-L)*I/(Z*Real.log N)):=by
  let k:=n+2
  let U:ℕ:=2^(2*k^6)
  let W:=preSieveModulus U D
  let y:=compactRhoCutoff N
  let i:=compactJointOrder n (.inl 0)
  let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he
  let I:=h^(n+4)*fullMoment n 2 (n+1) u h δ
  let Z:=compactMarkedNormalization n U D y N
  let X:ℝ:=(R:ℝ)-L
  obtain ⟨hy,hylog,hyupper,_⟩:=compact_peng_rho_cutoff k N (by omega) hscale
  obtain ⟨hZ,hI,H⟩:=compact_concrete_joint_shared_count n D y hn hk hl δ a hd hd1 ha ha' haLow hD hDb hN hscale hy hylog hyupper L R aSlope E hδ hNL hLR hwindow hA hT hE hEb hTh u hu hanti h0 h1 hs he hD' hgb hg h hh hcap hdef
  have hkN:10^6≤k:=by
    exact_mod_cast (show (10^6:ℝ)≤(n+2:ℝ) by linarith)
  have hX:0<X:=by unfold X;linarith
  have hsand:=compact_log_count_sandwich aSlope W L R i lam N hkN hD hDb hscale (hA.1 i) (haD i) hNL hR
  have hlog:= (compact_single_count_relative Z (compactLogPrimeCount aSlope W L R i lam) I X hZ hI hX H).2
  have hbound:Real.log N*compactOrdinaryPrimeCount aSlope W L R i lam≤(X*I/Z)*(1+2/1000000:ℝ):=by
    exact hsand.1.trans (by linarith [(abs_le.mp hlog).2])
  refine ⟨hI,?_ , compact_pair_source_upper n D N X I _ Z hN hZ hX.le hI.le hbound⟩
  unfold compactOrdinaryPrimeCount
  apply Finset.sum_nonneg
  intro r hr
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl
#print axioms compact_concrete_pair_source_upper
end
end Erdos287.CompactPole
