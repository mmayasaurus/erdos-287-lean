import OrdinaryContactScale
import ProperPowerLogScale
open Filter
open scoped Topology
namespace Erdos287
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
/-- Both ordinary and proper-power neighbor losses can be made
arbitrarily small in the same polylogarithmic multiplier pool.
The physical scale and size hypotheses remain explicit. -/
theorem eventual_joint_contact_fraction
    (M A T K:ℕ→ℕ) (L a D C:ℕ) (hC:0<C)
    (hM:Tendsto M atTop atTop)
    (hA:∀ n,0<A n) (hscale:∀ n,M n≤C*A n*T n)
    (hK:∀ᶠ n in atTop,K n≤L*(Nat.log 2 (M n))^a)
    (hT:∀ᶠ n in atTop,(Nat.log 2 (M n))^(a+2+8*(162*D*(a+3)+32))≤T n) :
    ∀ᶠ n in atTop,
      D*((2*K n*(Nat.log 2 (M n)))*(2*(Nat.log 2 (M n))*(Nat.log 2 (M n))))*
        ((M n).sqrt/A n+1)≤T n ∧
      ∀ p q e U V:ℕ,∀ B:Finset ℕ,p.Prime→q.Prime→U≤V→
      T n=V-U+1→
      (∀ s∈B,U≤s∧s≤V∧∃ m P:ℕ,∃ σ:ℤ,1≤m∧m≤K n∧P.Prime∧
       (σ=1∨σ= -1)∧((p^e*q:ℕ):ℤ)*s+σ=m*P)→D*B.card≤T n := by
  have hlog:Tendsto (fun n:ℕ=>Nat.log 2 (M n)) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro N
    filter_upwards [hM.eventually (eventually_ge_atTop (2^N:ℕ))] with n hn
    exact Nat.le_log_of_pow_le (by decide) hn
  have hlog1:∀ᶠ n in atTop,1≤Nat.log 2 (M n):=hlog.eventually (eventually_ge_atTop 1)
  have ht':∀ᶠ n in atTop,(Nat.log 2 (M n))^(a+4)≤T n:=by
    filter_upwards [hlog1,hT] with n hn1 hnT
    exact (Nat.pow_le_pow_right hn1 (by omega)).trans hnT
  have hp:=eventually_polylog_power_contact_fraction M A T K a C L hC hM hA hscale hK ht' D
  have ho:=hlog.eventually (ordinary_contact_polylog_interval L a D)
  filter_upwards [hp,ho,hK,hT] with n hnP hnO hnK hnT
  refine ⟨hnP,?_⟩
  intro p q e U V B hp hq hUV hT' hB
  rw [hT']
  have hwidth:(Nat.log 2 (M n))^(a+2+8*(162*D*(a+3)+32))≤V-U+1:=hnT.trans_eq hT'
  exact hnO p q e U V (K n) B hp hq hUV hnK (by simpa only [show a+1+8*(162*D*(a+3)+32)+1=a+2+8*(162*D*(a+3)+32) by omega] using hwidth) hB

#print axioms eventual_joint_contact_fraction
end Erdos287

namespace Erdos287
/-- Combine the two bounds with an arbitrary density certificate,
using a common multiplier interval. The density and losses need not
be independent. -/
theorem joint_contact_density_in_interval (U V D:ℕ) (ρ:ℚ)
    (_hUV:U≤V) (hwidth:0<V-U) (_hρ:0<ρ)
    (hD:0<D) (hmargin:8≤ρ*D)
    (E P O:Finset ℕ)
    (hden:ρ*((V-U:ℕ):ℚ)≤(E.card:ℚ))
    (hP:D*P.card≤V-U+1) (hO:D*O.card≤V-U+1):
    (ρ/2)*((V-U:ℕ):ℚ)≤((E \ (P∪O)).card:ℚ) := by
  classical
  have hcard:=Finset.card_sdiff_add_card_inter E (P∪O)
  have hI:(E∩(P∪O)).card≤P.card+O.card:=(Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_union_le _ _)
  have hI':D*(E∩(P∪O)).card≤2*(V-U+1):=by
    have hh:=Nat.mul_le_mul_left D hI
    rw [mul_add] at hh
    omega
  have hI'':D*(E∩(P∪O)).card≤4*(V-U):=by
    omega
  have hreal:((D:ℚ)*((E∩(P∪O)).card:ℚ))≤4*((V-U:ℕ):ℚ):=by exact_mod_cast hI''
  have hwidthR:(0:ℚ)<((V-U:ℕ):ℚ):=by exact_mod_cast hwidth
  have hmarginR:=mul_le_mul_of_nonneg_right hmargin hwidthR.le
  have hD0:0<(D:ℚ):=by exact_mod_cast hD
  have hIhalf:((E∩(P∪O)).card:ℚ)≤(ρ/2)*((V-U:ℕ):ℚ):=by
    apply (mul_le_mul_iff_right₀ hD0).mp
    nlinarith [show (ρ/2*((V-U:ℕ):ℚ))*(D:ℚ)=ρ*D*((V-U:ℕ):ℚ)/2 by ring]
  have hcardR:((E \ (P∪O)).card:ℚ)+((E∩(P∪O)).card:ℚ)=(E.card:ℚ):=by exact_mod_cast hcard
  linarith

#print axioms joint_contact_density_in_interval
end Erdos287
