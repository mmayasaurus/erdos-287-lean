import CompactPengPairShortRoots
import CompactPengCappedPrimeErrorPayment
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory Finset
set_option maxHeartbeats 1000000
theorem compact_short_root_paid_error (n D L R:ℕ) (A:Fin (n+2)→ℕ)
    (u:ℝ→ℝ) (a h δ N E:ℝ) (W y q:ℕ)
    (hk:10^6≤n+2) (hD:0<D) (hDb:D≤2^((n+2)^10))
    (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (hN:1<N) (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(n+2:ℝ)*h≤1)
    (hu:Antitone u) (h0:∀ x,0≤u x) (h1:∀ x,u x≤1) (hc:Continuous u)
    (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0) (hδ:δ+2*a≤1/1000)
    (hW:0<W) (hWb:(W:ℝ)≤N^(1/1000:ℝ)) (hA:compactSlopeConditions A W)
    (hNL:N≤L) (hLR:L≤R) (hq:Squarefree q) (hqN:(q:ℝ)≤N^(1/2:ℝ))
    (hT:∀ r∈({L,R}:Finset ℕ), (A (compactJointOrder n (.inl 0))*r+1:ℕ)≤N^(1001/1000:ℝ))
    (hEb:E≤(10000000000000:ℝ)*((A (compactJointOrder n (.inl 0))*L+1:ℕ):ℝ)^(31/32:ℝ)*(1+Real.log (A (compactJointOrder n (.inl 0))*L+1:ℕ))^2+
      (10000000000000:ℝ)*((A (compactJointOrder n (.inl 0))*R+1:ℕ):ℝ)^(31/32:ℝ)*(1+Real.log (A (compactJointOrder n (.inl 0))*R+1:ℕ))^2)
    (hE:0≤E) (hTh:compactThetaBound (A (compactJointOrder n (.inl 0))*L+1) (A (compactJointOrder n (.inl 0))*R+1) E):
    let i:=compactJointOrder n (.inl 0)
    let j:=compactJointOrder n (.inl 1)
    let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he
    |compactPairLogRootMass A W L R i j lam q-((R:ℝ)-L)*
      (∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W (compactRootAugment d j q) f)|≤
      N^(976/1000:ℝ):=by
  let i:=compactJointOrder n (.inl 0)
  let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he
  have H:=compact_short_root_progression_error n D L R A u a h δ N E W y q hk hD hDb hscale hN ha ha' hh hcap hs he hδ hW hWb hA hNL hLR hq hqN hE hTh
  dsimp only at H ⊢
  apply H.trans
  apply compact_capped_prime_error_payment n D u a h δ N (A i*L+1:ℕ) (A i*R+1:ℕ) (E*(∑ d∈lam.support,|lam d|)^2) W y hk hD hDb hscale hN ha ha' hh hcap hu h0 h1 hs he hc hδ
  · exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  · exact hT L (by simp)
  · exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  · exact hT R (by simp)
  · exact mul_le_mul_of_nonneg_right hEb (sq_nonneg _)
#print axioms compact_short_root_paid_error
end
end Erdos287.CompactPole
