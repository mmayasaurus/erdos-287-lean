import CompactPengCollisionAggregate
namespace Erdos287.CompactPole
noncomputable section
open Finset Real
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

theorem compact_collision_primeSet_bound (W:ℕ) (N:ℝ) (p:OutsidePrime W)
    (hp:p∈compactCollisionPrimeSet W N):(p:ℝ)≤N:=by
  unfold compactCollisionPrimeSet at hp
  obtain ⟨r,hr,hpr⟩:=mem_map.mp hp
  have H:r.val=p.val:=congrArg (fun x:OutsidePrime W=>x.val) hpr
  have hrN:r.val≤⌊N⌋₊:=(mem_Ioc.mp (mem_filter.mp r.property).1).2
  rw [H] at hrN
  have hN0:0≤N:=by
    by_contra! h
    rw [Nat.floor_eq_zero.mpr (by linarith)] at hrN
    exact (not_le_of_gt p.property.1.pos) hrN
  exact (show (p:ℝ)≤(⌊N⌋₊:ℝ) by exact_mod_cast hrN).trans (Nat.floor_le hN0)

theorem compact_capped_coeff_abs_bound (n:ℕ) (u:ℝ→ℝ) (a h δ N:ℝ) (W y:ℕ)
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N)
    (hu:Antitone u) (h0:∀ x,0≤u x) (h1:∀ x,u x≤1)
    (hs:∀ x≤0,u x=1) (he:∀ x≥1,u x=0) (hc:Continuous u):
    let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN he
    ∀ d∈lam.support,|lam d|≤1:=by
  dsimp only
  intro d hd
  have hn:=Finsupp.mem_support_iff.mp hd
  change compactCappedCoeff (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) d≠0 at hn
  unfold compactCappedCoeff at hn
  split_ifs at hn with H
  · change |compactCappedCoeff _ _ _ _ _ _ _ _ d|≤1
    unfold compactCappedCoeff
    rw [if_pos H]
    exact compact_marked_coefficient_abs_le_one n u a h δ N ha hh hcap hN hu h0 h1 hs he hc d H.1
  · exact False.elim (hn rfl)

/-- Exact unnormalized density discrepancy for the actual capped source.
The error decreases exponentially in the cube root of log N, apart
from the explicit count of prime factors and φ(q), φ(W). -/
theorem compact_capped_root_density_error (n:ℕ) (u:ℝ→ℝ) (a h δ N:ℝ) (W q:ℕ)
    (hk:26≤n+2) (hscale:((2:ℝ)^(2^(1024*(n+2)^8):ℕ))^(1/4:ℝ)≤N)
    (hN:2≤N) (hW:0<W) (hq:Squarefree q) (hqW:q.Coprime W)
    (hlarge:∀ p:ℕ,p.Prime→p∣q→compactRhoCutoff N<p)
    (ha:0<a) (ha':a≤1/2) (hh:0<h) (hcap:(n+2:ℝ)*h≤1)
    (hu:Antitone u) (h0:∀ x,0≤u x) (h1:∀ x,u x≤1)
    (hs:∀ x≤0,u x=1) (he:∀ x≥1,u x=0) (hc:Continuous u)
    (hδ:δ+2*a≤1/1000):
    let y:=compactRhoCutoff N
    let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) (by linarith) he
    let j:=compactJointOrder n (.inl 1)
    |(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W (compactRootAugment d j q) f)-
      (∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W d f)/(q.totient:ℝ)|≤
      ((q.primeFactors.card:ℝ)*(n+2:ℝ))*exp (-((log N)^(1/3:ℝ))/2)/((W.totient:ℝ)*(q.totient:ℝ)):=by
  let y:=compactRhoCutoff N
  have hN1:1<N:=by linarith
  let lam:=compactCappedFinsupp (compactJointOrder n) u a h N W y (compactJointAdmissible n h δ) ha ha' hh (by simpa [Nat.cast_add] using hcap) hN1 he
  let j:=compactJointOrder n (.inl 1)
  let P:=compactCollisionPrimeSet W N
  have hlog:80≤log N:=(by norm_num: (80:ℝ)≤2^1000).trans (compact_peng_log_ge_thousand (n+2) N (by omega) hscale)
  have hy:0<y:=lt_of_lt_of_le (by norm_num:0<2) (compact_peng_rho_cutoff _ _ hk hscale).1
  have hroot(p:ℕ)(hp:p∈q.primeFactors):y<p∧¬p∣W:=by
    have hP:=Nat.prime_of_mem_primeFactors hp
    have hD:=Nat.dvd_of_mem_primeFactors hp
    exact ⟨hlarge p hP hD,fun h=>hP.not_dvd_one (hqW.gcd_eq_one ▸ Nat.dvd_gcd hD h)⟩
  have hcoef:=compact_capped_coeff_abs_bound n u a h δ N W y ha ha' hh hcap hN1 hu h0 h1 hs he hc
  have hP':=compact_collision_source_supported n u a h δ N W y ha ha' hh hcap hN1 hs he hδ
  have H:=compact_collision_mass_quantitative (k:=n+2) P N q y hN hlog hq.ne_zero hy
    (compact_collision_primeSet_bound W N) hW hroot j lam hcoef hP'
  have H2:=compact_collision_scale_payment (n+2) N hk hscale
  have hden:0<(q.totient:ℝ):=by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq.ne_zero)
  have hmain:=compact_capped_root_main_difference (compactJointOrder n) u a h N W y q (compactJointAdmissible n h δ) ha ha' hh
    (by simpa [Nat.cast_add] using hcap) hN1 he hq hqW hlarge
  dsimp only at hmain
  change |(∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W (compactRootAugment d j q) f)-
    (∑ d∈lam.support,∑ f∈lam.support,lam d*lam f*compactPrimeDensity W d f)/(q.totient:ℝ)|≤_
  rw [hmain,abs_div,abs_neg,abs_of_pos hden]
  apply (div_le_div_of_nonneg_right H hden.le).trans
  rw [div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast
  exact mul_le_mul_of_nonneg_left (by simpa only [y,Nat.cast_add,Nat.cast_ofNat] using H2) (by positivity)
#print axioms compact_capped_root_density_error
end
end Erdos287.CompactPole
