import CompactPengOrdinaryCommonCount
import CompactPengKernelRatioFinish
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 1500000
theorem compact_actual_first_reference (n:ℕ) (u:ℝ→ℝ) (h δ Z X:ℝ)
    (hk:10^20≤(n+2:ℝ)) (hl:8000000<Real.log (n+2:ℝ)) (hd:0<δ)
    (hu:Antitone u) (h0:∀ t,0≤u t) (h1:∀ t,u t≤1)
    (hs:∀ t≤0,u t=1) (he:∀ t≥1,u t=0)
    (hdef:h=(99/100)*δ/((n+2:ℝ)*Real.log (n+2:ℝ))) (hZ:0<Z) (hX:0<X):
    let I:=h^(n+2)*fullMoment (n+2) 0 (n+1) u h δ
    let J:=h^(n+3)*fullMoment (n+1) 1 (n+1) u h δ
    let T:=(n+2:ℝ)*h*(Real.log (n+2:ℝ))^2/(1-(n+2:ℝ)⁻¹)
    0<I ∧ (1-1/10000000:ℝ)*T*(X*I/Z)≤(n+2:ℝ)*(X*J/Z):=by
  let I:=h^(n+2)*fullMoment (n+2) 0 (n+1) u h δ
  let J:=h^(n+3)*fullMoment (n+1) 1 (n+1) u h δ
  let T:=(n+2:ℝ)*h*(Real.log (n+2:ℝ))^2/(1-(n+2:ℝ)⁻¹)
  have hh:0<h:=by rw [hdef];positivity
  have hk':10^12≤(n+1+1:ℝ):=by linarith
  have hl':8000000<Real.log (n+1+1:ℝ):=by rw [show (n:ℝ)+1+1=n+2 by ring];exact hl
  obtain ⟨hi,hj,hL⟩:=tightened_kernel_ratios (n+1) u δ (by simpa only [Nat.cast_add,Nat.cast_one] using hk') hd (by simpa only [Nat.cast_add,Nat.cast_one] using hl') hu h0 h1 hs he
  have hEq:(n:ℝ)+1+1=n+2:=by ring
  simp only [Nat.cast_add,Nat.cast_one,hEq,show n+1-1=n by omega] at hi hj
  rw [←hdef] at hi hj
  have hI:scaledMoment (n+1+1) 0 (n+1) u h δ=I:=by
    unfold scaledMoment
    rw [actual_scaled_moment_eq _ _ _ _ _ _ hh.le]
  have hJ:scaledMoment (n+1) 1 (n+1) u h δ=J:=by
    unfold scaledMoment
    rw [actual_scaled_moment_eq _ _ _ _ _ _ hh.le]
  rw [hI] at hi hj
  rw [hJ] at hj
  have hj':(1-1/10000000:ℝ)*T*I≤(n+2:ℝ)*J:=by
    apply (le_div_iff₀ hi).mp
    norm_num only [show (10:ℝ)^7=10000000 by norm_num] at hj
    simpa only [T,show (1-1/10000000:ℝ)=9999999/10000000 by norm_num] using hj
  refine ⟨hi,?_⟩
  have H:=mul_le_mul_of_nonneg_right hj' (div_nonneg hX.le hZ.le)
  convert H using 1 <;> ring

theorem compact_aggregate_first_lower (k:ℕ) (S:Fin k→ℝ) (Jref Zref T:ℝ)
    (hZ:0<Zref) (hT:0<T)
    (hJ:(1-1/10000000:ℝ)*T*Zref≤(k:ℝ)*Jref)
    (hS:∀ i,(1-1/100000:ℝ)*Jref≤S i):
    0<(∑ i,S i) ∧ (1-1/100000:ℝ)*(1-1/10000000:ℝ)*T*Zref≤∑ i,S i:=by
  have hSum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hS i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hSum
  have hmul:=mul_le_mul_of_nonneg_left hJ (by norm_num:0≤(1-1/100000:ℝ))
  have hL:(1-1/100000:ℝ)*(1-1/10000000:ℝ)*T*Zref≤∑ i,S i:=by linarith only [hSum,hmul]
  exact ⟨(by positivity : 0<(1-1/100000:ℝ)*(1-1/10000000:ℝ)*T*Zref).trans_le hL,hL⟩
#print axioms compact_actual_first_reference
#print axioms compact_aggregate_first_lower
end
end Erdos287.CompactPole
