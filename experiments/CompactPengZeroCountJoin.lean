import CompactPengZeroMomentJoin
import CompactPengMomentArithmeticJoin
namespace Erdos287.CompactPole
noncomputable section
open MeasureTheory Set Filter Erdos287.ZeroMomentMellin
open scoped FourierTransform Nat
set_option maxHeartbeats 2000000
theorem compact_concrete_zero_normalized_count (n D:ℕ) (hn:1998≤n)
    (hk:10^20≤(n+2:ℝ)) (hl:8000000<Real.log (n+2:ℝ))
    (δ a:ℝ) (hd:1/1000000≤δ) (hd1:δ≤1) (ha:0<a) (ha':a≤1/2)
    (haLow:1/a≤(n+2:ℝ)^3) (hD:0<D) (hDb:D≤2^((n+2)^10))
    {N:ℝ} (hN:1<N) (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (L R:ℕ) (aSlope:Fin (n+2)→ℕ) (hδ:δ≤1/1000) (hLR:L≤R) (hwindow:N/1000≤(R:ℝ)-L)
    (hA:compactSlopeConditions aSlope (preSieveModulus (2^(2*(n+2)^6)) D))
    (u:ℝ→ℝ) (hu:ContDiff ℝ (60*(n+2)+60:ℕ) u) (hanti:Antitone u) (h0:∀ t,0≤u t)
    (h1:∀ t,u t≤1) (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (hD':∀ j≤60*(n+2)+60,∀ x:ℝ,|iteratedDeriv j u x|≤(2*(60*(n+2)+61:ℕ):ℝ)^j)
    (h:ℝ) (hh:0<h) (hcap:(n+2:ℝ)*h≤1) 
    (hdef:h=(99/100)*δ/((n+2:ℝ)*Real.log (n+2:ℝ))):
    let U:ℕ:=2^(2*(n+2)^6)
    let W:=preSieveModulus U D
    let lam:=compactZeroFinsupp n u h δ N W hh hcap hN he
    let I:=h^(n+2)*fullMoment (n+2) 0 (n+1) u h δ
    let Z:=compactZeroNormalization (n+2) U D N
    0<((R:ℝ)-L)*I/Z ∧
    |compactZeroCount aSlope W L R lam-((R:ℝ)-L)*I/Z|≤(1/100000:ℝ)*(((R:ℝ)-L)*I/Z) ∧
    0<compactZeroCount aSlope W L R lam:=by
  let k:=n+2
  let U:ℕ:=2^(2*k^6)
  let W:=preSieveModulus U D
  let lam:=compactZeroFinsupp n u h δ N W hh hcap hN he
  let M:ℝ:=∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactZeroDensity W d f
  let I:=h^(n+2)*fullMoment (n+2) 0 (n+1) u h δ
  let Z:=compactZeroNormalization k U D N
  have hkn:10^6≤k:=by
    have ht:((10^6:ℕ):ℝ)≤k:=by dsimp [k];push_cast;linarith
    exact_mod_cast ht
  obtain ⟨hI,hM⟩:=compact_concrete_zero_moment n D hn hk hl δ a hd hd1 ha ha' haLow hD hDb hN hscale u hu hanti h0 h1 hs he hD' h hh hcap hdef
  obtain ⟨hZ,hZb⟩:=compact_zero_normalization_bounds k U D N hN
  have hcount:=compact_concrete_zero_count_error n u h δ N W L R aSlope hkn hscale hh hcap hN hanti h0 h1 hs he hu.continuous hδ (preSieveModulus_pos U D) hA hLR
  have hcount':|compactZeroCount aSlope W L R lam-((R:ℝ)-L)*M|≤N^(1/100:ℝ):=
    hcount.trans (Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num))
  exact compact_peng_zero_moment_relative k D N ((R:ℝ)-L) I Z (compactZeroCount aSlope W L R lam) M hkn hD hDb hscale hwindow hZ hZb (by simpa only [k,I,Nat.cast_add,Nat.cast_ofNat] using hI) hcount' hM
#print axioms compact_concrete_zero_normalized_count
end
end Erdos287.CompactPole
