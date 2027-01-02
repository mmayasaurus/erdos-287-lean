import CompactPengConcreteJointCountJoin
import CompactPengPrimeLogWindow
import CompactPengConcreteThetaInput
namespace Erdos287.CompactPole
noncomputable section
open Erdos287.ZeroMomentMellin Erdos287.SinglePrimeMoment Erdos287.BFMCoefficients Erdos287.EulerFactors
set_option maxHeartbeats 1500000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- Unweighted marked prime count at the same cutoff, with precisely
the explicit one-endpoint prime progression hypothesis. -/
theorem compact_concrete_joint_unweighted_count (n D y:ℕ) (hn:1998≤n)
    (hk:10^20≤(n+2:ℝ)) (hl:8000000<Real.log (n+2:ℝ))
    (δ a:ℝ) (hd:1/1000000≤δ) (hd1:δ≤1) (ha:0<a) (ha':a≤1/2)
    (haLow:1/a≤(n+2:ℝ)^3) (hD:0<D) (hDb:D≤2^((n+2)^10))
    {N:ℝ} (hN:1<N) (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (hy:2≤y) (hylog:80≤Real.log y) (hyupper:Real.log y≤(Real.log N)^(1/3:ℝ))
    (L R:ℕ) (aSlope:Fin (n+2)→ℕ)
    (hδ:δ+2*a≤1/1000) (hNL:N≤L) (hLR:L≤R) (hRN:(R:ℝ)≤40*N)
    (hwindow:N/1000≤(R:ℝ)-L)
    (hPos:∀ i,0<aSlope i) (hDiv:∀ i,aSlope i∣D)
    (hDiff:∀ i j,i≠j→∀ p:ℕ,p.Prime→(aSlope i:ℤ)≡aSlope j [ZMOD p]→p∣D)
    (hTheta:∀ T∈({aSlope (compactJointOrder n (.inl 0))*L+1,
              aSlope (compactJointOrder n (.inl 0))*R+1}:Finset ℕ),∀ q b:ℕ,0<q→q≤T→b.Coprime q→
      |compactThetaPrefix q b T-(T:ℝ)/q.totient|≤compactThetaError T) :
    let h:ℝ:=(99/100)*δ/((n+2:ℝ)*Real.log (n+2:ℝ))
    let U:ℕ:=2^(2*(n+2)^6)
    ∃ u:ℝ→ℝ,∃ hs:∀ t≥1,u t=0,∃ hh:0<h,∃ hcap:(n+2:ℝ)*h≤1,
    let W:=preSieveModulus U D
    let i:=compactJointOrder n (.inl 0)
    let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN hs
    let I:=h^(n+4)*fullMoment n 2 (n+1) u h δ
    let Z:=compactMarkedNormalization n U D y N
    let S:=compactUnweightedPrimeCount aSlope W L R i lam
    (1-2/1000000)*((R:ℝ)-L)*I/(Z*(1+1/100000000)*Real.log N)≤S ∧
    S≤(1+2/1000000)*((R:ℝ)-L)*I/(Z*Real.log N) ∧ 0<S :=by
  let k:=n+2
  let i:=compactJointOrder n (.inl 0)
  let X:=aSlope i*L+1
  let Y:=aSlope i*R+1
  let E:=compactThetaError X+compactThetaError Y
  have hkn:10^6≤k:=by
    have ht:((10^6:ℕ):ℝ)≤k:=by dsimp [k];push_cast;linarith
    exact_mod_cast ht
  have hA:=compact_slope_conditions_of_modulus aSlope (2^(2*k^6)) D hD hPos hDiv hDiff
  have hAi:aSlope i≤D:=Nat.le_of_dvd hD (hDiv i)
  have hT:∀ r∈({L,R}:Finset ℕ), ((aSlope i*r+1:ℕ):ℝ)≤N^(1001/1000:ℝ):=by
    intro r hr
    apply compact_prime_form_endpoint_bound k D N _ _ hkn hD hDb hN hscale hAi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with hr|hr
    · rw [hr]; exact (by exact_mod_cast hLR : (L:ℝ)≤R).trans hRN
    · rw [hr]; exact hRN
  have hXY:X≤Y:=by dsimp [X,Y];gcongr
  have hTh:compactThetaBound X Y E:=compact_theta_input_of_prefix X Y hXY (hTheta X (by simp [X,i])) (hTheta Y (by simp [Y,i]))
  have hE:0≤E:=by unfold E compactThetaError;positivity
  obtain ⟨u,hs,hh,hcap,hZ,hI,hmain⟩:=compact_concrete_joint_normalized_count n D y hn hk hl δ a hd hd1 ha ha' haLow hD hDb hN hscale hy hylog hyupper L R aSlope E hδ hNL hLR hwindow hA hT hE (by rfl) hTh
  refine ⟨u,hs,hh,hcap,?_⟩
  dsimp only
  apply compact_normalized_unweighted_positive _ _ _ _ _ _ _ _ hZ hI (by linarith) (Real.log_pos hN)
  · norm_num
  · norm_num
  · norm_num
  · exact hmain
  · apply compact_log_count_sandwich
    intro r hr
    exact compact_prime_log_window k D L R (aSlope i) r N hkn hD hDb hN hscale (hPos i) hAi hNL hRN hr
#print axioms compact_concrete_joint_unweighted_count
end
end Erdos287.CompactPole
