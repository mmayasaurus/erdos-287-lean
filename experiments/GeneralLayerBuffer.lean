import GeneralRootSmoothTransfer
import CrootBufferThreshold
open Filter
open scoped Topology
namespace Erdos287
/-- Extend the arbitrary-root supply to the dyadic layer. An odd
multiplier coprime to 3 is automatically coprime to 2. -/
theorem eventual_general_odd_buffer_supply (D C:ℕ) (hD:2≤D) (hC:0<C) :
    ∃ ρ:ℚ,0<ρ∧∀ᶠ V:ℕ in atTop,∃ Y:ℕ,Y^D≤2^(D*(4*D*D))*V∧
    ∀ U:ℕ,0<U→U≤V→V≤C*(V-U)→
      ρ*((V-U:ℕ):ℚ)≤
      ((@Finset.filter ℕ (fun s=>boundedPrimePowers s Y) (Classical.decPred _)
        (@Finset.filter ℕ (fun s=>s%2=1∧s.Coprime 2∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
         (Classical.decPred _) (Finset.Icc U V))).card:ℚ) := by
  classical
  obtain ⟨ρ,hρ,h⟩:=eventual_general_root_buffer_supply D C hD hC
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [h] with V hh
  obtain ⟨Y,hY,hcount⟩:=hh
  refine ⟨Y,hY,?_⟩
  intro U hU hUV hwidth
  have hc:=hcount U 1 3 hU hUV hwidth (by decide) (by decide) (by decide)
  refine hc.trans ?_
  exact_mod_cast (show _≤_ from Finset.card_le_card (by
    intro s hs
    obtain ⟨hmem,hpow⟩:=(@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hs
    obtain ⟨hI,hpar,hcop,hsm⟩:=(@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mp hmem
    have hsp:s.Coprime 2:=by
      apply Nat.Coprime.symm
      apply (Nat.prime_two.coprime_iff_not_dvd).2
      intro hdiv
      have h:=Nat.mod_eq_zero_of_dvd hdiv
      omega
    exact (@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mpr
      ⟨(@Finset.mem_filter ℕ _ (Classical.decPred _) _ _).mpr ⟨hI,hpar,hsp,hsm⟩,hpow⟩))

/-- General layer criterion including the physical scale of the
small cofactor L: V*q*L ≤ C*M saves one power of L. -/
theorem buffer_threshold_physical (Y V M q L K D C:ℕ)
    (hD:0<D) (hq:0<q) (hL:0<L)
    (hY:Y^D≤K*V) (hV:V*q*L≤C*M)
    (hgap:K*C*M*L^(D-1)<q^(D+1)) : Y*L<q := by
  by_contra! h
  have hp:q^D≤(Y*L)^D:=Nat.pow_le_pow_left h _
  have hmul:q^(D+1)≤(Y*L)^D*q:=by
    rw [pow_succ]
    exact Nat.mul_le_mul_right q hp
  rw [mul_pow] at hmul
  have he:L^D=L^(D-1)*L:=by
    conv_lhs=>rw [show D=D-1+1 by omega,pow_succ]
  have hh:(Y^D*L^D)*q≤K*C*M*L^(D-1):=by
    calc
      _≤(K*V*L^D)*q:=Nat.mul_le_mul_right q (Nat.mul_le_mul_right _ hY)
      _=K*(V*q*L)*L^(D-1):=by rw [he];ring
      _≤_:=by simpa only [mul_assoc] using Nat.mul_le_mul_right (L^(D-1)) (Nat.mul_le_mul_left K hV)
  exact (not_le_of_gt hgap) (hmul.trans hh)

#print axioms eventual_general_odd_buffer_supply
#print axioms buffer_threshold_physical
end Erdos287

namespace Erdos287
set_option maxHeartbeats 1000000
/-- For arbitrary fixed polynomial small-factor exponent t, choose
D so that (D+1)e>d. The powersmooth buffer then fits below a layer
of size at least 2^(en), uniformly at M≤2^(dn). -/
theorem eventual_general_layer_margin (D d e t K C:ℕ)
    (hD:0<D) (hde:d<(D+1)*e) (hKC:0<K*C) :
    ∀ᶠ n:ℕ in atTop, ∀ M q L:ℕ,
      M≤2^(d*n)→2^(e*n)≤q→L≤n^t→
      K*C*M*L^(D-1)<q^(D+1) := by
  have hlim:Tendsto (fun n:ℕ=>(n:ℝ)^(t*(D-1))/(2:ℝ)^n) atTop (𝓝 0):=
    tendsto_pow_const_div_const_pow_of_one_lt _ (by norm_num)
  have hKCR:0<((K*C:ℕ):ℝ):=by exact_mod_cast hKC
  have hw:=hlim.eventually (gt_mem_nhds (show (0:ℝ)<1/((K*C:ℕ):ℝ) by positivity))
  filter_upwards [hw] with n hn
  intro M q L hM hq hL
  have hnR:((K*C:ℕ):ℝ)*(n:ℝ)^(t*(D-1))<(2:ℝ)^n:=by
    have hh:(n:ℝ)^(t*(D-1))<(1/((K*C:ℕ):ℝ))*2^n:=(div_lt_iff₀ (by positivity)).mp hn
    have hh2:(n:ℝ)^(t*(D-1))<2^n/((K*C:ℕ):ℝ):=by
      calc
        _<(1/((K*C:ℕ):ℝ))*2^n:=hh
        _=2^n/((K*C:ℕ):ℝ):=by ring
    simpa only [mul_comm] using (lt_div_iff₀ hKCR).mp hh2
  have hnN:K*C*n^(t*(D-1))<2^n:=by exact_mod_cast hnR
  have heq:2^(d*n)*2^n≤2^((D+1)*e*n):=by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hqD:2^((D+1)*e*n)≤q^(D+1):=by
    rw [show (D+1)*e*n=(e*n)*(D+1) by ring,pow_mul]
    exact Nat.pow_le_pow_left hq _
  calc
    _≤K*C*2^(d*n)*(n^t)^(D-1):=Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) (Nat.pow_le_pow_left hL _)
    _=2^(d*n)*(K*C*n^(t*(D-1))):=by rw [←pow_mul];ring
    _<2^(d*n)*2^n:=Nat.mul_lt_mul_of_pos_left hnN (by positivity)
    _≤_:=heq.trans hqD

#print axioms eventual_general_layer_margin
end Erdos287

namespace Erdos287
open Filter
/-- Choose a root depth for any fixed strictly positive layer
exponent, however small. With the verified supply now available
at that depth, the layer threshold is not a quarter-power barrier. -/
theorem root_depth_for_layer (d e:ℕ) (he:0<e) :
    ∃ D:ℕ,2≤D∧d<(D+1)*e := by
  refine ⟨d+2,by omega,?_⟩
  have hh:(d+2+1)*1≤(d+2+1)*e:=Nat.mul_le_mul_left _ he
  omega

theorem protected_supply_below_any_layer (d e t C W:ℕ) (he:0<e) (hC:0<C) (hW:0<W) :
    ∃ D:ℕ,2≤D∧∃ ρ:ℚ,0<ρ∧
      (∀ᶠ n:ℕ in atTop,∀ M q L:ℕ,M≤2^(d*n)→2^(e*n)≤q→L≤n^t→
        2^(D*(4*D*D))*W*M*L^(D-1)<q^(D+1)) ∧
      (∀ᶠ V:ℕ in atTop,∃ Y:ℕ,Y^D≤2^(D*(4*D*D))*V∧
       ∀ U ε p:ℕ,0<U→U≤V→V≤C*(V-U)→p.Prime→p≠2→ε<2→
        ρ*((V-U:ℕ):ℚ)≤
        ((@Finset.filter ℕ (fun s=>boundedPrimePowers s Y) (Classical.decPred _)
          (@Finset.filter ℕ (fun s=>s%2=ε∧s.Coprime p∧∀ q:ℕ,q.Prime→q∣s→q≤Y)
           (Classical.decPred _) (Finset.Icc U V))).card:ℚ)) := by
  obtain ⟨D,hD,hde⟩:=root_depth_for_layer d e he
  obtain ⟨ρ,hρ,hρs⟩:=eventual_general_root_buffer_supply D C hD hC
  exact ⟨D,hD,ρ,hρ,eventual_general_layer_margin D d e t (2^(D*(4*D*D))) W (by omega) hde (by positivity),hρs⟩

#print axioms root_depth_for_layer
#print axioms protected_supply_below_any_layer
end Erdos287
