import IndexedBandGeometry
import PowerSmoothBuffer
open Filter
open scoped Topology
namespace Erdos287
theorem eventual_indexed_rational_supply (D:ℕ) (hD:2≤D) :
    ∃ ρ:ℚ,0<ρ∧∀ᶠ n:ℕ in atTop,∀ U V ε p:ℕ,
    0<U→U≤V→V≤2^(D*(4*D*D)*n)→8*2^((D*(4*D*D)-1)*n)≤V-U→
    p.Prime→p≠2→ε<2→
    ρ*((V-U:ℕ):ℚ)≤
      ((@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤2^(4*D*D*n))
        (Classical.decPred _) (Finset.Icc U V)).card:ℚ) := by
  obtain ⟨c,hc,hh⟩:=eventual_indexed_ordinary_supply D hD
  obtain ⟨r,hr,hcr⟩:=exists_rat_btwn hc
  refine ⟨r,by exact_mod_cast hr,?_⟩
  filter_upwards [hh] with n h
  intro U V ε p hU hUV hV hW hp hp2 hε
  have H:=h U V ε p hU hUV hV hW hp hp2 hε
  have hR:= (mul_le_mul_of_nonneg_right hcr.le (show 0≤((V-U:ℕ):ℝ) by positivity)).trans H
  exact_mod_cast hR

theorem general_buffer_interval (Y U V p ε C:ℕ) (ρ:ℚ)
    (hU:0<U) (hUV:U≤V) (hC:0<C) (hwidth:V≤C*(V-U))
    (hY:1≤Y) (hV:Y.sqrt≤V) (hρ:0<ρ)
    (hsqrt:4*(C:ℚ)≤ρ*Y.sqrt)
    (hcount:ρ*((V-U:ℕ):ℚ)≤
      ((@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
        (Classical.decPred _) (Finset.Icc U V)).card:ℚ)) :
    (ρ/2)*((V-U:ℕ):ℚ)≤
      ((@Finset.filter ℕ (fun s=>boundedPrimePowers s Y) (Classical.decPred _)
        (@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
         (Classical.decPred _) (Finset.Icc U V))).card:ℚ) := by
  classical
  let E:=@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
         (Classical.decPred _) (Finset.Icc U V)
  have hE:∀ s∈E,1≤s∧s≤V∧∀ q:ℕ,q.Prime→q∣s→q≤Y:=by
    intro s hs
    obtain ⟨hi,_,_,hsm⟩:=(@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hs
    exact ⟨by have := (Finset.mem_Icc.mp hi).1;omega,(Finset.mem_Icc.mp hi).2,hsm⟩
  have hh:=ordinary_smooth_buffer_sqrt V Y hY hV E hE
  have hsr:0<(Y.sqrt:ℚ):=by exact_mod_cast (Nat.sqrt_pos.mpr (show 0<Y by omega))
  have hv:(V:ℚ)≤(C:ℚ)*((V-U:ℕ):ℚ):=by exact_mod_cast hwidth
  have hloss:2*(V:ℚ)/Y.sqrt≤(ρ/2)*((V-U:ℕ):ℚ):=by
    apply (div_le_iff₀ hsr).2
    have H:=mul_le_mul_of_nonneg_right hsqrt (show 0≤((V-U:ℕ):ℚ) by positivity)
    nlinarith
  change _≤(E.card:ℚ) at hcount
  linarith

#print axioms eventual_indexed_rational_supply
#print axioms general_buffer_interval
end Erdos287

namespace Erdos287
theorem dyadic_general_sandwich (K V:ℕ) (hK:0<K) (hV:1<V) :
    ∃ n:ℕ,0<n∧2^(K*(n-1))<V∧V≤2^(K*n) := by
  have hex:∃ n:ℕ,V≤2^(K*n):=by
    refine ⟨V,?_⟩
    have hh:V≤2^V:=by
      induction V with
      | zero=>simp
      | succ k ih=>
        rw [pow_succ]
        have hp:0<(2:ℕ)^k:=by positivity
        omega
    exact hh.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
  let n:=Nat.find hex
  have hn:V≤2^(K*n):=Nat.find_spec hex
  have hn0:0<n:=by
    by_contra! ht
    have he:n=0:=by omega
    rw [he] at hn
    norm_num at hn
    omega
  refine ⟨n,hn0,?_,hn⟩
  exact lt_of_not_ge (Nat.find_min hex (by omega : n-1<n))

theorem general_width_of_relative (K n U V C:ℕ)
    (hK:0<K) (hn:K≤n) (hC:0<C) (hsmall:8*C≤2^(n-K))
    (hV:2^(K*(n-1))<V) (hwidth:V≤C*(V-U)) :
    8*2^((K-1)*n)≤V-U := by
  have h1:(K-1)*n+n=K*n:=by
    rw [←Nat.succ_mul,show (K-1).succ=K by omega]
  have h2:K*(n-1)+K=K*n:=by
    rw [←Nat.mul_succ,show (n-1).succ=n by omega]
  have hex:(K-1)*n+(n-K)=K*(n-1):=by omega
  have he:2^((K-1)*n)*2^(n-K)=2^(K*(n-1)):=by rw [←pow_add,hex]
  have hh:=Nat.mul_le_mul_left (2^((K-1)*n)) hsmall
  rw [he] at hh
  have hlt:2^((K-1)*n)*(8*C)<C*(V-U):=lt_of_le_of_lt hh (lt_of_lt_of_le hV hwidth)
  have hlt':C*(8*2^((K-1)*n))<C*(V-U):=by simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hlt
  exact (Nat.lt_of_mul_lt_mul_left hlt').le

#print axioms dyadic_general_sandwich
#print axioms general_width_of_relative
end Erdos287

namespace Erdos287
open Filter
/-- Arbitrarily small fixed power thresholds at every sufficiently
large scale, with a uniform positive density of powersmooth,
parity-compatible, p-free integers. The density depends on D. -/
theorem eventual_general_root_buffer_supply (D C:ℕ) (hD:2≤D) (hC:0<C) :
    ∃ ρ:ℚ,0<ρ∧∀ᶠ V:ℕ in atTop,∃ Y:ℕ,Y^D≤2^(D*(4*D*D))*V∧
    ∀ U ε p:ℕ,0<U→U≤V→V≤C*(V-U)→p.Prime→p≠2→ε<2→
      ρ*((V-U:ℕ):ℚ)≤
      ((@Finset.filter ℕ (fun s=>boundedPrimePowers s Y) (Classical.decPred _)
        (@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
         (Classical.decPred _) (Finset.Icc U V))).card:ℚ) := by
  classical
  obtain ⟨r,hr,hs⟩:=eventual_indexed_rational_supply D hD
  rw [eventually_atTop] at hs
  obtain ⟨B,hB⟩:=hs
  let K:=D*(4*D*D)
  have hK:0<K:=by dsimp [K];positivity
  obtain ⟨J,hJ⟩:=exists_nat_gt ((4:ℚ)*C/r)
  have hJ':4*(C:ℚ)≤r*J:=by
    have hh:4*(C:ℚ)<(J:ℚ)*r:=(div_lt_iff₀ hr).mp hJ
    linarith
  let N:=max B (max (K+8*C+J) (D+2))
  refine ⟨r/2,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (2^(K*N):ℕ)] with V hV
  have hv1:1<V:=lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) hV
  obtain ⟨n,hn0,hnlo,hnhi⟩:=dyadic_general_sandwich K V hK hv1
  have hnN:N<n:=by
    by_contra! h
    exact (not_lt_of_ge (hnhi.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ h)))) hV
  have hNB:B≤N:=le_max_left _ _
  have hNK:K+8*C+J≤N:=(le_max_left _ _).trans (le_max_right _ _)
  have hND:D+2≤N:=(le_max_right _ _).trans (le_max_right _ _)
  have hnB:B≤n:=hNB.trans hnN.le
  have hnD:D+2≤n:=hND.trans hnN.le
  have hnK:K+8*C+J≤n:=hNK.trans hnN.le
  have hp2:∀ k:ℕ,k≤2^k:=by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [pow_succ]
      have hp:0<(2:ℕ)^k:=by positivity
      omega
  let Y:=2^(4*D*D*n)
  have hY:1≤Y:=Nat.one_le_pow _ _ (by decide)
  have hYsqrt:2^n≤Y.sqrt:=by
    apply Nat.le_sqrt'.mpr
    rw [←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [show 2≤4*D*D by nlinarith]
  have hYsV:Y.sqrt≤V:=by
    apply (Nat.sqrt_le_self Y).trans
    apply (Nat.pow_le_pow_right (by decide) ?_).trans hnlo.le
    dsimp [K]
    have hdn : n≤D*(n-1):=by
      have hh:2*(n-1)≤D*(n-1):=Nat.mul_le_mul_right _ hD
      omega
    calc
      4*D*D*n≤(4*D*D)*(D*(n-1)):=Nat.mul_le_mul_left _ hdn
      _=_:=by ring
  have hsmall:8*C≤2^(n-K):=(by omega : 8*C≤n-K).trans (hp2 _)
  refine ⟨Y,?_,?_⟩
  · change (2^(4*D*D*n))^D≤2^K*V
    rw [←pow_mul,show 4*D*D*n*D=K*n by dsimp [K];ring]
    have he:K*n=K+K*(n-1):=by
      have hh:(n-1)+1=n:=by omega
      calc
        K*n=K*((n-1)+1):=by rw [hh]
        _=_:=by ring
    rw [he,pow_add]
    exact Nat.mul_le_mul_left _ hnlo.le
  · intro U ε p hU hUV hwidth hp hpodd he
    have hw:=general_width_of_relative K n U V C hK (by omega) hC hsmall hnlo hwidth
    have hc:=hB n hnB U V ε p hU hUV hnhi hw hp hpodd he
    apply general_buffer_interval Y U V p ε C r hU hUV hC hwidth hY hYsV hr
    · have hh:J≤Y.sqrt:=(by omega : J≤n).trans ((hp2 n).trans hYsqrt)
      exact hJ'.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) hr.le)
    · exact hc

#print axioms eventual_general_root_buffer_supply
end Erdos287
