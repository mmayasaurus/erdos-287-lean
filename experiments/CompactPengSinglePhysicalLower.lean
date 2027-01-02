import CompactPengMarkedNormalization
namespace Erdos287.CompactPole
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 50000
theorem compact_single_physical_lower (n:ℕ) (u:ℝ→ℝ) (δ:ℝ)
    (hk:10^20≤(n+2:ℝ)) (hd:1/1000000≤δ) (hl:8000000<Real.log (n+2:ℝ))
    (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1)
    (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0):
    let h:ℝ:=(99/100)*δ/((n+2:ℝ)*Real.log (n+2:ℝ))
    1/(n+2:ℝ)^(4*(n+2))≤h^(n+3)*fullMoment (n+1) 1 (n+1) u h δ:=by
  let h:ℝ:=(99/100)*δ/((n+2:ℝ)*Real.log (n+2:ℝ))
  have hh:0<h:=by positivity
  have heq:(n+1+1:ℕ)=n+2:=by omega
  have hk' : 10^20≤(n+1+1:ℝ):=by linarith only [hk]
  have hl' : 8000000<Real.log (n+1+1:ℝ):=by rw [show (n:ℝ)+1+1=n+2 by ring];exact hl
  have hb:=tightened_abs_all (n+1) 1 (n+1) u δ (by simpa only [Nat.cast_add,Nat.cast_one] using hk') hd (by simpa only [Nat.cast_add,Nat.cast_one] using hl') (by norm_num) (by omega) hu h0 h1 hs he
  have hscl:scaledMoment (n+1) 1 (n+1) u h δ=h^((n+1)+2*1)*fullMoment (n+1) 1 (n+1) u h δ:=actual_scaled_moment_eq (n+1) 1 (n+1) u h δ hh.le
  have hb':(((n+2:ℝ)^(n+2))⁻¹)^4<scaledMoment (n+1) 1 (n+1) u h δ:=by
    simpa only [Nat.cast_add,Nat.cast_one,show (n:ℝ)+1+1=n+2 by ring,heq] using hb
  rw [hscl] at hb'
  have hExp:(n+1)+2*1=n+3:=by omega
  rw [hExp] at hb'
  have hL:1/(n+2:ℝ)^(4*(n+2))=(((n+2:ℝ)^(n+2))⁻¹)^4:=by rw [←inv_pow,←pow_mul,Nat.mul_comm];simp [one_div]
  rw [hL]
  exact hb'.le
#print axioms compact_single_physical_lower
end
end Erdos287.CompactPole
