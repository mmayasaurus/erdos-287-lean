import CompactPengCountSymmetry
import CompactPengSingleSharedCount
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform Nat
set_option maxHeartbeats 1500000
theorem compact_concrete_ordinary_common_count (n D:ℕ) (hn:1998≤n)
    (hk:10^20≤(n+2:ℝ)) (hl:8000000<Real.log (n+2:ℝ))
    (δ a:ℝ) (hd:1/1000000≤δ) (hd1:δ≤1) (ha:0<a) (ha':a≤1/2)
    (haLow:1/a≤(n+2:ℝ)^3) (hD:0<D) (hDb:D≤2^((n+2)^10))
    {N:ℝ} (hN:1<N) (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (L R:ℕ) (aSlope:Fin (n+2)→ℕ) (E:ℝ) (i:Fin (n+2))
    (haD:∀ i,aSlope i≤D) (hR:(R:ℝ)≤40*N)
    (hδ:δ≤1/1000) (hNL:N≤L) (hLR:L≤R) (hwindow:N/1000≤(R:ℝ)-L)
    (hA:compactSlopeConditions aSlope (preSieveModulus (2^(2*(n+2)^6)) D))
    (hT:∀ r∈({L,R}:Finset ℕ), (aSlope i*r+1:ℕ)≤N^(1001/1000:ℝ))
    (hE:0≤E)
    (hEb:E≤(10000000000000:ℝ)*((aSlope i*L+1:ℕ):ℝ)^(31/32:ℝ)*(1+Real.log (aSlope i*L+1:ℕ))^2+
           (10000000000000:ℝ)*((aSlope i*R+1:ℕ):ℝ)^(31/32:ℝ)*(1+Real.log (aSlope i*R+1:ℕ))^2)
    (hTh:compactThetaBound (aSlope i*L+1) (aSlope i*R+1) E)
    (u:ℝ→ℝ) (hu:ContDiff ℝ (60*(n+2)+60:ℕ) u) (hanti:Antitone u) (h0:∀ t,0≤u t)
    (h1:∀ t,u t≤1) (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (hD':∀ j≤60*(n+2)+60,∀ x:ℝ,|iteratedDeriv j u x|≤(2*(60*(n+2)+61:ℕ):ℝ)^j)
    (h:ℝ) (hh:0<h) (hcap:(n+2:ℝ)*h≤1)
    (hdef:h=(99/100)*δ/((n+2:ℝ)*Real.log (n+2:ℝ))) :
    let U:ℕ:=2^(2*(n+2)^6)
    let W:=preSieveModulus U D
    let lam:=compactZeroFinsupp n u h δ N W hh hcap hN he
    let I:=h^(n+3)*fullMoment (n+1) 1 (n+1) u h δ
    let Z:=compactZeroNormalization (n+2) U D N
    let S:=compactOrdinaryPrimeCount aSlope W L R i lam
    let X:=((R:ℝ)-L)*I/Z
    0<X∧(1-1/100000:ℝ)*X≤S∧S≤(1+1/100000:ℝ)*X:=by
  let k:=n+2
  let U:ℕ:=2^(2*k^6)
  let W:=preSieveModulus U D
  let j:=compactSingleOrder n (.inl 0)
  let e:Equiv.Perm (Fin k):=Equiv.swap j i
  let a':=compactReindex e ℕ aSlope
  have ei:e j=i:=Equiv.swap_apply_left _ _
  have ha'i:a' j=aSlope i:=by simp [a',ei]
  have hSlope':compactSlopeConditions a' W:=compact_slope_reindex e aSlope W hA
  have hT':∀ r∈({L,R}:Finset ℕ), (a' j*r+1:ℕ)≤N^(1001/1000:ℝ):=by simpa only [ha'i] using hT
  have hEb':E≤(10000000000000:ℝ)*((a' j*L+1:ℕ):ℝ)^(31/32:ℝ)*(1+Real.log (a' j*L+1:ℕ))^2+
           (10000000000000:ℝ)*((a' j*R+1:ℕ):ℝ)^(31/32:ℝ)*(1+Real.log (a' j*R+1:ℕ))^2:=by simpa only [ha'i] using hEb
  have hTh':compactThetaBound (a' j*L+1) (a' j*R+1) E:=by simpa only [ha'i] using hTh
  obtain ⟨hZ,hI,hmain⟩:=compact_concrete_single_shared_count n D hn hk hl δ a hd hd1 ha ha' haLow hD hDb hN hscale L R a' E hδ hNL hLR hwindow hSlope' hT' hE hEb' hTh' u hu hanti h0 h1 hs he hD' h hh hcap hdef
  let lam:=compactZeroFinsupp n u h δ N W hh hcap hN he
  let I:=h^(n+3)*fullMoment (n+1) 1 (n+1) u h δ
  let Z:=compactSingleNormalization n U D N
  have hmain':|Z*compactLogPrimeCount a' W L R j lam-((R:ℝ)-L)*I|≤(2/1000000:ℝ)*((R:ℝ)-L)*I:=by
    rw [←compact_single_log_count_eq n u h δ N W L R hh hcap hN he a' j (hSlope'.1 j) hNL]
    exact hmain
  rw [compact_log_count_reindex n e u h δ N W L R hh hcap hN he aSlope j,ei] at hmain'
  have hkn:10^6≤k:=by
    have ht:((10^6:ℕ):ℝ)≤k:=by dsimp [k];push_cast;linarith
    exact_mod_cast ht
  have hlogs:=compact_log_count_sandwich aSlope W L R i lam N hkn hD hDb hscale (hA.1 i) (haD i) hNL hR
  have hWin:0<(R:ℝ)-L:=by linarith
  have H:=compact_peng_moment_sandwich Z (Real.log N) ((R:ℝ)-L) I (compactLogPrimeCount aSlope W L R i lam) (compactOrdinaryPrimeCount aSlope W L R i lam) hZ (Real.log_pos hN) hWin hI hmain' hlogs
  have hnorm:compactZeroNormalization k U D N=Z*Real.log N:=by
    have h:=compact_zero_single_normalization_ratio n U D N hN
    change compactZeroNormalization k U D N/Z=Real.log N at h
    exact ((div_eq_iff hZ.ne').mp h).trans (mul_comm _ _)
  change 0<((R:ℝ)-L)*I/compactZeroNormalization k U D N ∧ _
  rw [hnorm]
  exact H
#print axioms compact_concrete_ordinary_common_count
end
end Erdos287.CompactPole
