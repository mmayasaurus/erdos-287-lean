import CompactPengAggregateFirst
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 2000000
theorem compact_concrete_aggregate_first_count (n D:ℕ) (hn:1998≤n)
    (hk:10^20≤(n+2:ℝ)) (hl:8000000<Real.log (n+2:ℝ))
    (δ a:ℝ) (hd:1/1000000≤δ) (hd1:δ≤1) (ha:0<a) (ha':a≤1/2)
    (haLow:1/a≤(n+2:ℝ)^3) (hD:0<D) (hDb:D≤2^((n+2)^10))
    {N:ℝ} (hN:1<N) (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (L R:ℕ) (aSlope:Fin (n+2)→ℕ) (E:Fin (n+2)→ℝ)
    (haD:∀ i,aSlope i≤D) (hR:(R:ℝ)≤40*N)
    (hδ:δ≤1/1000) (hNL:N≤L) (hLR:L≤R) (hwindow:N/1000≤(R:ℝ)-L)
    (hA:compactSlopeConditions aSlope (preSieveModulus (2^(2*(n+2)^6)) D))
    (hT:∀ i,∀ r∈({L,R}:Finset ℕ), (aSlope i*r+1:ℕ)≤N^(1001/1000:ℝ))
    (hE:∀ i,0≤E i)
    (hEb:∀ i,E i≤(10000000000000:ℝ)*((aSlope i*L+1:ℕ):ℝ)^(31/32:ℝ)*(1+Real.log (aSlope i*L+1:ℕ))^2+
           (10000000000000:ℝ)*((aSlope i*R+1:ℕ):ℝ)^(31/32:ℝ)*(1+Real.log (aSlope i*R+1:ℕ))^2)
    (hTh:∀ i,compactThetaBound (aSlope i*L+1) (aSlope i*R+1) (E i))
    (u:ℝ→ℝ) (hu:ContDiff ℝ (60*(n+2)+60:ℕ) u) (hanti:Antitone u) (h0:∀ t,0≤u t)
    (h1:∀ t,u t≤1) (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (hD':∀ j≤60*(n+2)+60,∀ x:ℝ,|iteratedDeriv j u x|≤(2*(60*(n+2)+61:ℕ):ℝ)^j)
    (h:ℝ) (hh:0<h) (hcap:(n+2:ℝ)*h≤1)
    (hdef:h=(99/100)*δ/((n+2:ℝ)*Real.log (n+2:ℝ))) :
    let U:ℕ:=2^(2*(n+2)^6)
    let W:=preSieveModulus U D
    let lam:=compactZeroFinsupp n u h δ N W hh hcap hN he
    let I:=h^(n+2)*fullMoment (n+2) 0 (n+1) u h δ
    let Z:=compactZeroNormalization (n+2) U D N
    let Zref:=((R:ℝ)-L)*I/Z
    let T:=(n+2:ℝ)*h*(Real.log (n+2:ℝ))^2/(1-(n+2:ℝ)⁻¹)
    let S:=∑ i:Fin (n+2),compactOrdinaryPrimeCount aSlope W L R i lam
    0<S ∧ (1-1/100000:ℝ)*(1-1/10000000:ℝ)*T*Zref≤S:=by
  let k:=n+2
  let U:ℕ:=2^(2*k^6)
  let W:=preSieveModulus U D
  let lam:=compactZeroFinsupp n u h δ N W hh hcap hN he
  let I:=h^(n+2)*fullMoment (n+2) 0 (n+1) u h δ
  let J:=h^(n+3)*fullMoment (n+1) 1 (n+1) u h δ
  let Z:=compactZeroNormalization k U D N
  let X:ℝ:=(R:ℝ)-L
  let Zref:=X*I/Z
  let Jref:=X*J/Z
  let T:=(n+2:ℝ)*h*(Real.log (n+2:ℝ))^2/(1-(n+2:ℝ)⁻¹)
  have hZ:0<Z:=(compact_zero_normalization_bounds k U D N hN).1
  have hX:0<X:=by unfold X;linarith
  obtain ⟨hI,hRef⟩:=compact_actual_first_reference n u h δ Z X hk hl (by linarith) hanti h0 h1 hs he hdef hZ hX
  have hT0:0<T:=by
    have hq:0<1-(n+2:ℝ)⁻¹:=by rw [sub_pos,inv_lt_one₀ (by positivity)];linarith
    have hlog:0<Real.log (n+2:ℝ):=Real.log_pos (by linarith)
    unfold T
    positivity
  have hZref:0<Zref:=by unfold Zref;positivity
  have hFirst(i:Fin (n+2)):(1-1/100000:ℝ)*Jref≤compactOrdinaryPrimeCount aSlope W L R i lam:=by
    have HC:=compact_concrete_ordinary_common_count n D hn hk hl δ a hd hd1 ha ha' haLow hD hDb hN hscale L R aSlope (E i) i haD hR hδ hNL hLR hwindow hA (hT i) (hE i) (hEb i) (hTh i) u hu hanti h0 h1 hs he hD' h hh hcap hdef
    exact HC.2.1
  change 0<(∑ i:Fin k,compactOrdinaryPrimeCount aSlope W L R i lam) ∧ (1-1/100000:ℝ)*(1-1/10000000:ℝ)*T*Zref≤∑ i:Fin k,compactOrdinaryPrimeCount aSlope W L R i lam
  exact compact_aggregate_first_lower k (fun i=>compactOrdinaryPrimeCount aSlope W L R i lam) Jref Zref T hZref hT0 (by simpa only [k,T,Zref,Jref,I,J,Nat.cast_add,Nat.cast_ofNat] using hRef) hFirst
#print axioms compact_concrete_aggregate_first_count
end
end Erdos287.CompactPole
