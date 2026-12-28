import TwoBandSmoothSupply
import PowerSmoothBuffer
open Filter
open scoped Topology
namespace Erdos287
/-- A rational lower bound replaces the logarithmic constant,
making transfer to the existing exact rational buffer possible. -/
theorem eventual_twoBand_rational_supply :
    ∀ᶠ n:ℕ in atTop,∀ U V ε p:ℕ,
      0<U→U≤V→V≤2^(12*n)→8*2^(10*n)≤V-U→
      p.Prime→p≠2→ε<2→
      ((V-U:ℕ):ℚ)/2000000≤
      ((@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤2^(6*n))
        (Classical.decPred _) (Finset.Icc U V)).card:ℚ) := by
  filter_upwards [eventual_twoBand_smooth_supply] with n h
  intro U V ε p hU hUV hV hW hp hp2 hε
  have hh:=h U V ε p hU hUV hV hW hp hp2 hε
  have hl:0<Real.log 2:=Real.log_pos (by norm_num)
  have hlog:Real.log 2≤1:=by
    have H:=Real.log_le_sub_one_of_pos (show 0<(2:ℝ) by norm_num)
    norm_num at H
    exact H
  have h1:1/(40:ℝ)≤1/(40*Real.log 2):=one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2:1/(60:ℝ)≤1/(60*Real.log 2):=one_div_le_one_div_of_le (by positivity) (by linarith)
  have h3:=mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4:=mul_le_mul_of_nonneg_left h3 (show 0≤((V-U:ℕ):ℝ)/8 by positivity)
  have hq:((V-U:ℕ):ℝ)/2000000≤
      ((@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤2^(6*n))
        (Classical.decPred _) (Finset.Icc U V)).card:ℝ):=by
    norm_num at hh h4
    nlinarith [show 0≤((V-U:ℕ):ℝ) by positivity]
  apply (div_le_iff₀ (by norm_num : 0<(2000000:ℚ))).2
  have hh:((V-U:ℕ):ℝ)≤((@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤2^(6*n)) (Classical.decPred _) (Finset.Icc U V)).card:ℝ)*2000000:=(div_le_iff₀ (by norm_num)).mp hq
  exact_mod_cast (show V-U≤(@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤2^(6*n)) (Classical.decPred _) (Finset.Icc U V)).card*2000000 by exact_mod_cast hh)

theorem dyadic_smooth_buffer_interval (n U V p ε C:ℕ)
    (hU:0<U) (hUV:U≤V) (hC:0<C) (hwidth:V≤C*(V-U))
    (hsqrt:8000000*C≤(2^(6*n):ℕ).sqrt) (hV: (2^(6*n):ℕ).sqrt≤V)
    (hcount:((V-U:ℕ):ℚ)/2000000≤
      ((@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤2^(6*n))
        (Classical.decPred _) (Finset.Icc U V)).card:ℚ)) :
    ((V-U:ℕ):ℚ)/4000000≤
      ((@Finset.filter ℕ (fun s=>boundedPrimePowers s (2^(6*n))) (Classical.decPred _)
        (@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤2^(6*n))
         (Classical.decPred _) (Finset.Icc U V))).card:ℚ) := by
  classical
  let E:=@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤2^(6*n))
         (Classical.decPred _) (Finset.Icc U V)
  have hE:∀ s∈E,1≤s∧s≤V∧∀ q:ℕ,q.Prime→q∣s→q≤2^(6*n):=by
    intro s hs
    obtain ⟨hi,_,_,hsm⟩:=(@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hs
    exact ⟨by have := (Finset.mem_Icc.mp hi).1;omega,(Finset.mem_Icc.mp hi).2,hsm⟩
  have hh:=ordinary_smooth_buffer_sqrt V (2^(6*n)) (by exact Nat.one_le_pow _ _ (by decide)) hV E hE
  have hsr:0<((2^(6*n):ℕ).sqrt:ℚ):=by exact_mod_cast (show 0<(2^(6*n):ℕ).sqrt by nlinarith)
  have hsq:8000000*(C:ℚ)≤((2^(6*n):ℕ).sqrt:ℚ):=by exact_mod_cast hsqrt
  have hv:(V:ℚ)≤(C:ℚ)*((V-U:ℕ):ℚ):=by exact_mod_cast hwidth
  have hloss:2*(V:ℚ)/((2^(6*n):ℕ).sqrt:ℚ)≤((V-U:ℕ):ℚ)/4000000:=by
    apply (div_le_div_iff₀ hsr (by norm_num)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hsq (show 0≤((V-U:ℕ):ℚ) by positivity)]
  change _≤(E.card:ℚ) at hcount
  change _≤_
  linarith
#print axioms eventual_twoBand_rational_supply
#print axioms dyadic_smooth_buffer_interval
end Erdos287

namespace Erdos287
/-- The dyadic scale can be chosen for every positive V. The lower
sandwich follows from minimality of the ceiling exponent. -/
theorem dyadic_twelve_sandwich (V:ℕ) (hV:1<V) :
    ∃ n:ℕ,0<n∧2^(12*(n-1))<V∧V≤2^(12*n) := by
  have hex:∃ n:ℕ,V≤2^(12*n):=by
    refine ⟨V,?_⟩
    have hh:V≤2^V:=by
      induction V with
      | zero=>simp
      | succ k ih=>
        rw [pow_succ]
        have hp:0<(2:ℕ)^k:=by positivity
        omega
    exact hh.trans (Nat.pow_le_pow_right (by decide) (by omega))
  let n:=Nat.find hex
  have hn:V≤2^(12*n):=Nat.find_spec hex
  have hn0:0<n:=by
    by_contra! ht
    have he:n=0:=by omega
    rw [he] at hn
    norm_num at hn
    omega
  refine ⟨n,hn0,?_,hn⟩
  exact lt_of_not_ge (Nat.find_min hex (by omega : n-1<n))

/-- In the dyadic sandwich, a fixed relative interval width eventually
exceeds the absolute cofactor-floor threshold. -/
theorem dyadic_width_of_relative (n U V C:ℕ)
    (hn:12≤n*2) (hC:0<C) (hsmall:8*C≤2^(2*n-12))
    (hV:2^(12*(n-1))<V) (hwidth:V≤C*(V-U)) :
    8*2^(10*n)≤V-U := by
  have hex:10*n+(2*n-12)=12*(n-1):=by omega
  have he:2^(10*n)*2^(2*n-12)=2^(12*(n-1)):=by rw [←pow_add,hex]
  have hh:=Nat.mul_le_mul_left (2^(10*n)) hsmall
  rw [he] at hh
  have hlt:2^(10*n)*(8*C)<C*(V-U):=lt_of_le_of_lt hh (lt_of_lt_of_le hV hwidth)
  have hlt':C*(8*2^(10*n))<C*(V-U):=by simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hlt
  exact (Nat.lt_of_mul_lt_mul_left hlt').le

#print axioms dyadic_twelve_sandwich
#print axioms dyadic_width_of_relative
end Erdos287

namespace Erdos287
/-- At every sufficiently large upper endpoint, not merely a dyadic
subsequence, each fixed-relative-width interval contains a positive
proportion of parity-compatible, p-free integers with all prime
powers bounded by Y, where Y²≤4096 V. -/
theorem eventual_arbitrary_buffer_supply (C:ℕ) (hC:0<C) :
    ∀ᶠ V:ℕ in atTop,∃ Y:ℕ,Y^2≤4096*V∧
    ∀ U ε p:ℕ,0<U→U≤V→V≤C*(V-U)→p.Prime→p≠2→ε<2→
      ((V-U:ℕ):ℚ)/4000000≤
      ((@Finset.filter ℕ (fun s=>boundedPrimePowers s Y) (Classical.decPred _)
        (@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
         (Classical.decPred _) (Finset.Icc U V))).card:ℚ) := by
  classical
  have hs:=eventual_twoBand_rational_supply
  rw [eventually_atTop] at hs
  obtain ⟨B,hB⟩:=hs
  let N:=max B (max 12 (8000000*C))
  filter_upwards [eventually_gt_atTop (2^(12*N):ℕ)] with V hV
  have hv1:1<V:=lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) hV
  obtain ⟨n,hn0,hnlo,hnhi⟩:=dyadic_twelve_sandwich V hv1
  have hnN:N<n:=by
    by_contra! h
    exact (not_lt_of_ge (hnhi.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)))) hV
  have hN1:B≤N:=le_max_left _ _
  have hN2:12≤N:=(le_max_left _ _).trans (le_max_right _ _)
  have hN3:8000000*C≤N:=(le_max_right _ _).trans (le_max_right _ _)
  have hnB:B≤n:=hN1.trans hnN.le
  have hn12:12≤n:=hN2.trans hnN.le
  have hnC:8000000*C≤n:=hN3.trans hnN.le
  have hp2:∀ k:ℕ,k≤2^k:=by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [pow_succ]
      have hp:0<(2:ℕ)^k:=by positivity
      omega
  have hsqr:(2^(6*n):ℕ).sqrt=2^(3*n):=by
    rw [show 6*n=3*n*2 by omega,pow_mul,Nat.sqrt_eq']
  have hsmall:8*C≤2^(2*n-12):=by
    have hh:8*C≤n:=by omega
    exact hh.trans ((by omega : n≤2*n-12).trans (hp2 _))
  refine ⟨2^(6*n),?_,?_⟩
  · rw [←pow_mul,show 6*n*2=12*n by omega]
    have he:2^(12*n)=4096*2^(12*(n-1)):=by
      rw [show 12*n=12+12*(n-1) by omega,pow_add];norm_num
    rw [he]
    exact Nat.mul_le_mul_left _ hnlo.le
  · intro U ε p hU hUV hwidth hp hpodd he
    have hw:=dyadic_width_of_relative n U V C (by omega) hC hsmall hnlo hwidth
    have hc:=hB n hnB U V ε p hU hUV hnhi hw hp hpodd he
    apply dyadic_smooth_buffer_interval n U V p ε C hU hUV hC hwidth
    · rw [hsqr]
      exact hnC.trans ((by omega : n≤3*n).trans (hp2 _))
    · rw [hsqr]
      exact ((Nat.pow_le_pow_right (by decide) (by omega : 3*n≤12*(n-1))).trans hnlo.le)
    · exact hc

#print axioms eventual_arbitrary_buffer_supply
end Erdos287
