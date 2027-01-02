import CompactPengSinglePrimePayment
import CompactPengConcreteCountError
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 1500000
theorem compact_single_actual_count_error (n D L R:ℕ) (aSlope:Fin (n+2)→ℕ)
    (u:ℝ→ℝ) (h δ N E:ℝ) (W:ℕ) (i:Fin (n+2))
    (hk:10^6≤n+2) (hD:0<D) (hDb:D≤2^((n+2)^10))
    (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (hN:1<N) (hh:0<h) (hcap:(n+2:ℝ)*h≤1)
    (hu:Antitone u) (h0:∀ x,0≤u x) (h1:∀ x,u x≤1) (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0) (hc:Continuous u)
    (hδ:δ≤1/1000)
    (hW:0<W) (hWb:(W:ℝ)≤N^(1/1000:ℝ)) (hA:compactSlopeConditions aSlope W)
    (hNL:N≤L) (hLR:L≤R)
    (hT:∀ r∈({L,R}:Finset ℕ), (aSlope i*r+1:ℕ)≤N^(1001/1000:ℝ))
    (hE:0≤E)
    (hEb:E≤(10000000000000:ℝ)*((aSlope i*L+1:ℕ):ℝ)^(31/32:ℝ)*(1+Real.log (aSlope i*L+1:ℕ))^2+
           (10000000000000:ℝ)*((aSlope i*R+1:ℕ):ℝ)^(31/32:ℝ)*(1+Real.log (aSlope i*R+1:ℕ))^2)
    (hTh:compactThetaBound (aSlope i*L+1) (aSlope i*R+1) E):
    let lam:=compactSingleFinsupp n u h δ N W hh hcap hN he i
    |compactLogPrimeCount aSlope W L R i lam-((R:ℝ)-L)*(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W d f)|≤N^(976/1000:ℝ):=by
  let lam:=compactSingleFinsupp n u h δ N W hh hcap hN he i
  have hcap':((n+2:ℕ):ℝ)*h≤1:=by simpa [Nat.cast_add] using hcap
  have hsupp(d:Fin (n+2)→ℕ)(hd:d∈lam.support): (∀ j,Squarefree (d j))∧d i=1:=
    let h:=compact_single_finsupp_shape n u h δ N W hh hcap hN he i d hd
    ⟨h.2.2.1,h.2.2.2.2.1⟩
  have hprod(d:Fin (n+2)→ℕ)(hd:d∈lam.support):((∏ j,d j:ℕ):ℝ)≤N^(1/1000:ℝ):=by
    obtain ⟨hp,_,_,hn,_,_⟩:=compact_single_finsupp_shape n u h δ N W hh hcap hN he i d hd
    exact (compact_zero_product_support n u h δ N hh hcap hN hs he d hp hn).trans (Real.rpow_le_rpow_of_exponent_le hN.le hδ)
  have hQ(d f:Fin (n+2)→ℕ)(hd:d∈lam.support)(hf:f∈lam.support):aSlope i*W*(∏ j,Nat.lcm (d j) (f j))≤aSlope i*L+1:=by
    have hq:((W*(∏ j,Nat.lcm (d j) (f j)):ℕ):ℝ)≤N:=by
      rw [Nat.cast_mul]
      calc
        _≤N^(1/1000:ℝ)*(N^(1/1000:ℝ)*N^(1/1000:ℝ)):=mul_le_mul hWb
          ((by exact_mod_cast compact_lcm_product_le d f : ((∏ j,Nat.lcm (d j) (f j):ℕ):ℝ)≤((∏ j,d j:ℕ):ℝ)*((∏ j,f j:ℕ):ℝ)).trans (mul_le_mul (hprod d hd) (hprod f hf) (by positivity) (by positivity))) (by positivity) (by positivity)
        _≤N:=by rw [←Real.rpow_add (by linarith:0<N),←Real.rpow_add (by linarith:0<N)];exact (Real.rpow_le_rpow_of_exponent_le hN.le (by norm_num)).trans_eq (Real.rpow_one _)
    have hn:W*(∏ j,Nat.lcm (d j) (f j))≤L:=by exact_mod_cast hq.trans hNL
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ hn).trans (Nat.le_succ _)
  have hpair(d f:Fin (n+2)→ℕ)(hd:d∈lam.support)(hf:f∈lam.support):
      |compactPrimePairCount aSlope W L R i d f-((R:ℝ)-L)*compactPrimeDensity W d f|≤E:=
    compact_pair_theta_error aSlope W L R i d f hW hA (hsupp d hd).1 (hsupp f hf).1 (hsupp d hd).2 (hsupp f hf).2 hLR (hQ d f hd hf) E hE hTh
  have hcount:=compact_log_prime_count_error aSlope W L R i lam (compactPrimeDensity W) E (fun d hd f hf=>hpair d f hd hf)
  apply hcount.trans
  apply compact_single_prime_error_payment n D u h δ N (aSlope i*L+1:ℕ) (aSlope i*R+1:ℕ) (E*(∑ d∈lam.support,|lam d|)^2) W i hk hD hDb hscale hN hh hcap hu h0 h1 hs he hc hδ
  · exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  · exact hT L (by simp)
  · exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  · exact hT R (by simp)
  · exact mul_le_mul_of_nonneg_right hEb (sq_nonneg _)
#print axioms compact_single_actual_count_error
end
end Erdos287.CompactPole
