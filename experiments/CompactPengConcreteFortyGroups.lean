import CompactPengGroupPairBound
import CompactPengActualAggregateFirst
namespace Erdos287.CompactPole
noncomputable section
open Finset
set_option maxHeartbeats 1000000

theorem compact_actual_pair_reference (n:ℕ) (u:ℝ→ℝ) (h δ Z X:ℝ)
    (hk:10^20≤(n+2:ℝ)) (hl:8000000<Real.log (n+2:ℝ)) (hd:0<δ)
    (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1)
    (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (hdef:h=(99/100)*δ/((n+2:ℝ)*Real.log (n+2:ℝ))) (hZ:0<Z) (hX:0<X):
    let I:=h^(n+2)*fullMoment (n+2) 0 (n+1) u h δ
    let L:=h^(n+4)*fullMoment n 2 (n+1) u h δ
    let T:=(n+2:ℝ)*h*(Real.log (n+2:ℝ))^2/(1-(n+2:ℝ)⁻¹)
    0<I ∧ X*L/Z≤(1+1/10000000:ℝ)*(T/(n+2:ℝ))^2*(X*I/Z):=by
  let I:=h^(n+2)*fullMoment (n+2) 0 (n+1) u h δ
  let L:=h^(n+4)*fullMoment n 2 (n+1) u h δ
  let T:=(n+2:ℝ)*h*(Real.log (n+2:ℝ))^2/(1-(n+2:ℝ)⁻¹)
  have hh:0<h:=by rw [hdef];positivity
  have hk':10^12≤(n+1+1:ℝ):=by linarith
  have hl':8000000<Real.log (n+1+1:ℝ):=by rw [show (n:ℝ)+1+1=n+2 by ring];exact hl
  obtain ⟨hi,hj,hL⟩:=tightened_kernel_ratios (n+1) u δ
    (by simpa only [Nat.cast_add,Nat.cast_one] using hk') hd
    (by simpa only [Nat.cast_add,Nat.cast_one] using hl') hu h0 h1 hs he
  have hEq:(n:ℝ)+1+1=n+2:=by ring
  simp only [Nat.cast_add,Nat.cast_one,hEq,show n+1-1=n by omega] at hi hL
  rw [←hdef] at hi hL
  have hI:scaledMoment (n+1+1) 0 (n+1) u h δ=I:=by
    unfold scaledMoment;rw [actual_scaled_moment_eq _ _ _ _ _ _ hh.le]
  have hL':scaledMoment n 2 (n+1) u h δ=L:=by
    unfold scaledMoment;rw [actual_scaled_moment_eq _ _ _ _ _ _ hh.le]
  rw [hI] at hi hL
  rw [hL'] at hL
  have hL'':L≤(1+1/10000000:ℝ)*(T/(n+2:ℝ))^2*I:=by
    apply (div_le_iff₀ hi).mp
    simpa only [T,show (10:ℝ)^7=10000000 by norm_num] using hL
  refine ⟨hi,?_⟩
  have H:=mul_le_mul_of_nonneg_right hL'' (div_nonneg hX.le hZ.le)
  convert H using 1 <;> ring

/-- Given the concrete count estimates, the tightened kernel budget
forces forty occupied groups. Prime-distribution and pair-dispersion
inputs remain behind the count estimates; this is a conditional conclusion. -/
theorem compact_actual_forty_from_counts (n D B:ℕ) (N X I T Lref:ℝ)
    (A:Fin (n+2)→ℕ) (group:Fin (n+2)→Fin 145) (lo hi:ℕ)
    (lam:(Fin (n+2)→ℕ)→₀ℝ)
    (hN:1<N) (hX:0<X) (hI:0<I) (hT:58700≤T) (hB:145*B=n+2)
    (hcard:∀ g,(univ.filter (fun i=>group i=g)).card=B)
    (hL:0≤Lref)
    (hLbound:Lref≤(1+1/10000000:ℝ)*(T/(n+2:ℝ))^2*(X*I/compactZeroNormalization (n+2) (2^(2*(n+2)^6)) D N))
    (hzero:compactZeroCount A (preSieveModulus (2^(2*(n+2)^6)) D) lo hi lam≤
      (1+1/100000:ℝ)*(X*I/compactZeroNormalization (n+2) (2^(2*(n+2)^6)) D N))
    (hfirst:(1-1/100000:ℝ)*(1-1/10000000)*T*(X*I/compactZeroNormalization (n+2) (2^(2*(n+2)^6)) D N)≤
      ∑ i,compactOrdinaryPrimeCount A (preSieveModulus (2^(2*(n+2)^6)) D) lo hi i lam)
    (hpair:∀ i j,i≠j→group i=group j→
      compactOrdinaryPairCount A (preSieveModulus (2^(2*(n+2)^6)) D) lo hi i j lam≤
        (2/(10767/20000)+3/10000+1/100000:ℝ)*Lref):
    ∃ r∈Ioc lo hi,40≤(hitGroups (compactGroupedCount A group r)).card:=by
  let k:=n+2
  let U:=2^(2*k^6)
  let W:=preSieveModulus U D
  let Zref:=X*I/compactZeroNormalization k U D N
  let C:ℝ:=2/(10767/20000)+3/10000+1/100000
  have hZ:0<compactZeroNormalization k U D N:=(compact_zero_normalization_bounds _ _ _ _ hN).1
  have hZref:0<Zref:=by unfold Zref;positivity
  have hC:0≤C:=by unfold C;norm_num
  have hE:=compact_group_second_bound A group W lo hi B lam (C*Lref) (mul_nonneg hC hL) hcard hpair
  have hB':145*(B:ℝ)=k:=by exact_mod_cast hB
  have hk:0<(k:ℝ):=by dsimp [k];positivity
  have hEq:(k:ℝ)*B*(C*((1+1/10000000:ℝ)*(T/(k:ℝ))^2*Zref))=C*(1+1/10000000)*T^2*Zref/145:=by
    have hB'':(B:ℝ)=k/145:=by linarith only [hB']
    rw [hB'']
    field_simp
  have hBound:(k:ℝ)*B*(C*Lref)≤C*(1+1/10000000:ℝ)*T^2*Zref/145:=by
    have H:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (show Lref≤(1+1/10000000:ℝ)*(T/(k:ℝ))^2*Zref from by simpa only [k,U,Zref,Nat.cast_add,Nat.cast_ofNat] using hLbound) hC) (by positivity:0≤(k:ℝ)*B)
    exact H.trans_eq hEq
  apply compact_145_exists_forty_groups (Ioc lo hi) (compactCommonWeight A W lam) (compactGroupedCount A group)
    (fun r _=>compact_common_weight_nonneg _ _ _ _) (fun r _ g=>compact_group_count_nonneg _ _ _ _) Zref T hZref hT
  · exact hzero
  · rw [compact_first_aggregation]; exact hfirst
  · exact hE.trans (add_le_add le_rfl hBound)
#print axioms compact_actual_pair_reference
#print axioms compact_actual_forty_from_counts
end
end Erdos287.CompactPole
