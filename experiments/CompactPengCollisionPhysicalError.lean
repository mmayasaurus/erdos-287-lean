import CompactPengCollisionConcreteSum
import CompactPengCollisionNormalized
import CompactPengJointPhysicalLower
namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

theorem compact_collision_scale_algebra (Z B C M K E W Q:ℝ)
    (hZ:0<Z) (hW:0<W) (hQ:0<Q) (hK:0<K)
    (he:|B-C/Q|≤E/(W*Q))
    (hp:E*Z/W≤1/(10^10*K)) (hm:1/K≤M):
    |Z*B-Z*C/Q|≤M/(10^10*Q):=by
  rw [mul_div_assoc,←mul_sub,abs_mul,abs_of_pos hZ]
  apply (mul_le_mul_of_nonneg_left he hZ.le).trans
  rw [show Z*(E/(W*Q))=(E*Z/W)/Q by ring]
  apply (div_le_div_of_nonneg_right hp hQ.le).trans
  have H := div_le_div_of_nonneg_right hm (show 0≤(10:ℝ)^10*Q by positivity)
  convert H using 1 <;> ring

/-- Normalized collision error for the actual capped joint coefficient source,
relative to the physical moment, uniformly over large squarefree root moduli. -/
theorem compact_capped_root_physical_error (n U D:ℕ) (u:ℝ→ℝ) (a δ N:ℝ) (q:ℕ)
    (hk:10^20≤(n+2:ℝ)) (hd:1/1000000≤δ) (hl:8000000<log (n+2:ℝ))
    (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (hN:2≤N) (hq:Squarefree q) (hqN:(q:ℝ)≤N) (hqW:q.Coprime (preSieveModulus U D))
    (hlarge:∀ p:ℕ,p.Prime→p∣q→compactRhoCutoff N<p)
    (ha:0<a) (ha':a≤1/2)
    (hcap:(n+2:ℝ)*((99/100)*δ/((n+2:ℝ)*log (n+2:ℝ)))≤1)
    (hu:Antitone u) (h0:∀ x,0≤u x) (h1:∀ x,u x≤1)
    (hs:∀ x≤0,u x=1) (he:∀ x≥1,u x=0) (hc:Continuous u)
    (hδ:δ+2*a≤1/1000):
    let h:ℝ:=(99/100)*δ/((n+2:ℝ)*log (n+2:ℝ))
    let W:=preSieveModulus U D
    let y:=compactRhoCutoff N
    let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' (by positivity) (by simpa [Nat.cast_add] using hcap) (by linarith) he
    let j:=compactJointOrder n (.inl 1)
    let Z:=compactMarkedNormalization n U D y N
    |Z*(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W (compactRootAugment d j q) f)-
     Z*(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W d f)/(q.totient:ℝ)|≤
      (h^(n+4)*fullMoment n 2 (n+1) u h δ)/(10^10*(q.totient:ℝ)):=by
  let h:ℝ:=(99/100)*δ/((n+2:ℝ)*log (n+2:ℝ))
  let W:=preSieveModulus U D
  let y:=compactRhoCutoff N
  have hh:0<h:=by positivity
  have hk':26≤n+2:=by exact_mod_cast (show (26:ℝ)≤n+2 by linarith)
  have hW:0<W:=preSieveModulus_pos U D
  have hqphi:0<(q.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq.ne_zero)
  obtain ⟨hy,hylog,hyupper,_⟩:=compact_peng_rho_cutoff (n+2) N hk' hscale
  have hv:16≤log N:=(by norm_num:(16:ℝ)≤2^1000).trans (compact_peng_log_ge_thousand (n+2) N (by omega) hscale)
  have hZ:0<compactMarkedNormalization n U D y N:=(compact_marked_normalization_bounds n U D y N hy hylog hv hyupper).1
  have HE:=compact_capped_root_density_error n u a h δ N W q hk' hscale hN hW hq hqW hlarge ha ha' hh hcap hu h0 h1 hs he hc hδ
  have HP:=compact_normalized_collision_payment n U D N q hk' hscale hq hqN
  have HL:=compact_joint_physical_lower n u δ hk hd hl hu h0 h1 hs he
  dsimp only at HE HL ⊢
  exact compact_collision_scale_algebra _ _ _ _ _ _ _ _ hZ
    (by exact_mod_cast Nat.totient_pos.mpr hW) hqphi (by positivity) HE HP HL
#print axioms compact_capped_root_physical_error
end
end Erdos287.CompactPole
