import PowerSmoothLoss
import ProtectedMultiplierPower
import Mathlib.Tactic
open scoped BigOperators
namespace Erdos287

/-- The first power of r above Y divides every later power above Y. -/
theorem threshold_power_divides (r Y j:ℕ) (hr:2≤r) (hY:0<Y)
    (hj:Y<r^j) :
    Y<r^(Nat.log r Y+1) ∧ r^(Nat.log r Y+1)∣r^j := by
  refine ⟨Nat.lt_pow_succ_log_self (by omega) _,?_⟩
  exact pow_dvd_pow r (Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow hY.ne' hj))

/-- Every proper power greater than Y can be removed either via its
large base squared or a threshold power belonging to a small base.
The total loss is at most X/H + XH/Y. -/
theorem high_proper_power_divisor_budget (X H Y:ℕ) (hH:0<H) (hY:0<Y)
    (hHX:H≤X)
    (S:Finset ℕ) (hS:∀ s∈S,1≤s∧s≤X∧
      ∃ r j:ℕ,2≤r∧2≤j∧Y<r^j∧r^j∣s) :
    (S.card:ℚ)≤(X:ℚ)/H+(X:ℚ)*H/Y := by
  classical
  let B:Finset ℕ:=@Finset.filter ℕ (fun s=>∃ r j:ℕ,2≤r∧r≤H∧2≤j∧Y<r^j∧r^j∣s)
    (Classical.decPred _) S
  let A:=S\B
  have hsmall:(B.card:ℚ)≤(X:ℚ)*H/Y:=by
    apply small_base_threshold_power_loss X Y H hY (fun r=>r^(Nat.log r Y+1))
    · intro r hr
      exact (Nat.lt_pow_succ_log_self (by have :=(Finset.mem_Icc.mp hr).1;omega) Y).le
    · intro s hs
      obtain ⟨hsS,r,j,hr,hrH,hj,hgt,hdiv⟩:=(@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hs
      obtain ⟨hpos,hmax,_⟩:=hS s hsS
      exact ⟨hpos,hmax,r,Finset.mem_Icc.mpr ⟨hr,hrH⟩,dvd_trans (threshold_power_divides r Y j hr hY hgt).2 hdiv⟩
  have hlarge:(A.card:ℚ)≤(X:ℚ)/H:=by
    apply high_base_power_loss X H X hH hHX
    intro s hs
    obtain ⟨hsS,hsB⟩:=Finset.mem_sdiff.mp hs
    obtain ⟨hpos,hmax,r,j,hr,hj,hgt,hdiv⟩:=hS s hsS
    have hrH:H<r:=by
      by_contra hn
      apply hsB
      exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hsS,r,j,hr,by omega,hj,hgt,hdiv⟩
    have hrX:r≤X:=by
      have hpow:r^j≤s:=Nat.le_of_dvd (by omega) hdiv
      have hrp:r≤r^j:=by simpa using Nat.pow_le_pow_right (by omega : 0<r) (by omega : 1≤j)
      omega
    exact ⟨hpos,hmax,r,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,j,hj,hdiv⟩
  have hB:B⊆S:=Finset.filter_subset _ _
  have hcard:A.card+B.card=S.card:=Finset.card_sdiff_add_card_eq_card hB
  have hh:(A.card:ℚ)+B.card=S.card:=by exact_mod_cast hcard
  linarith

#print axioms threshold_power_divides
#print axioms high_proper_power_divisor_budget
end Erdos287

namespace Erdos287
/-- Remove the proper-power exceptions from an ordinarily smooth
eligible pool, producing true buffered powersmoothness. The ordinary
smoothness supply is an explicit hypothesis, not assumed automatically. -/
theorem ordinary_smooth_to_power_smooth_pool (X Y H:ℕ)
    (hY:1≤Y) (hH:0<H) (hHX:H≤X)
    (E:Finset ℕ)
    (hE:∀ s∈E,1≤s∧s≤X∧∀ p:ℕ,p.Prime→p∣s→p≤Y) :
    (E.card:ℚ)-((X:ℚ)/H+(X:ℚ)*H/Y)≤
      ((@Finset.filter ℕ (fun s=>boundedPrimePowers s Y) (Classical.decPred _) E).card:ℚ) := by
  classical
  let G:Finset ℕ:=@Finset.filter ℕ (fun s=>boundedPrimePowers s Y) (Classical.decPred _) E
  let S:=E\G
  have hS:∀ s∈S,1≤s∧s≤X∧∃ r j:ℕ,2≤r∧2≤j∧Y<r^j∧r^j∣s:=by
    intro s hs
    obtain ⟨hsE,hsG⟩:=Finset.mem_sdiff.mp hs
    obtain ⟨hp,hx,hsm⟩:=hE s hsE
    have hn:¬boundedPrimePowers s Y:=by
      intro h
      exact hsG ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hsE,h⟩)
    unfold boundedPrimePowers at hn
    push_neg at hn
    obtain ⟨r,hr,hgt⟩:=hn
    let j:=s.factorization r
    change Y<r^j at hgt
    have hd:r^j∣s:=(hr.pow_dvd_iff_le_factorization (by omega : s≠0)).mpr le_rfl
    have hj:2≤j:=by
      by_contra! h
      interval_cases j
      · simp at hgt
        omega
      · have hdiv:r∣s:=by simpa using hd
        have hle:=hsm r hr hdiv
        simp at hgt
        omega
    exact ⟨hp,hx,r,j,hr.two_le,hj,hgt,hd⟩
  have hh:=high_proper_power_divisor_budget X H Y hH (by omega) hHX S hS
  have hcard:S.card+G.card=E.card:=Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hcardR:(S.card:ℚ)+G.card=E.card:=by exact_mod_cast hcard
  change _≤(G.card:ℚ)
  linarith

#print axioms ordinary_smooth_to_power_smooth_pool
end Erdos287

namespace Erdos287
/-- Choosing H=floor(sqrt Y) gives a vanishing fractional loss.
For Y≥1 and X≥sqrt Y, at most twice X/floor(sqrt Y) sites are lost. -/
theorem ordinary_smooth_buffer_sqrt (X Y:ℕ) (hY:1≤Y) (hX:Y.sqrt≤X)
    (E:Finset ℕ)
    (hE:∀ s∈E,1≤s∧s≤X∧∀ p:ℕ,p.Prime→p∣s→p≤Y) :
    (E.card:ℚ)-2*(X:ℚ)/Y.sqrt≤
      ((@Finset.filter ℕ (fun s=>boundedPrimePowers s Y) (Classical.decPred _) E).card:ℚ) := by
  have hH:0<Y.sqrt:=by
    have h:=Nat.le_sqrt'.mpr (show (1:ℕ)^2≤Y by simpa)
    omega
  have hHq:(0:ℚ)<Y.sqrt:=by exact_mod_cast hH
  have hYq:(0:ℚ)<Y:=by exact_mod_cast (show 0<Y by omega)
  have hsq:(Y.sqrt:ℚ)^2≤Y:=by exact_mod_cast Nat.sqrt_le' Y
  have hh:=ordinary_smooth_to_power_smooth_pool X Y Y.sqrt hY hH hX E hE
  have hrat:(X:ℚ)*Y.sqrt/Y≤(X:ℚ)/Y.sqrt:=by
    apply (div_le_div_iff₀ hYq hHq).mpr
    calc
      _ = (X:ℚ)*(Y.sqrt:ℚ)^2 := by ring
      _ ≤ (X:ℚ)*Y := mul_le_mul_of_nonneg_left hsq (by positivity)
  rw [show (2:ℚ)*X/Y.sqrt=2*((X:ℚ)/Y.sqrt) by ring]
  linarith

#print axioms ordinary_smooth_buffer_sqrt
end Erdos287

namespace Erdos287
/-- A density formulation suitable for the next averaging step:
if the ordinary smooth pool has density rho and sqrt Y≥4/rho,
the buffered powersmooth pool retains at least half of that density. -/
theorem power_smooth_density_retained (X Y:ℕ) (hY:1≤Y) (hX:Y.sqrt≤X)
    (E:Finset ℕ) (ρ:ℚ)
    (hE:∀ s∈E,1≤s∧s≤X∧∀ p:ℕ,p.Prime→p∣s→p≤Y)
    (hden:ρ*X≤E.card) (hmargin:4/(Y.sqrt:ℚ)≤ρ) :
    ρ*X/2≤((@Finset.filter ℕ (fun s=>boundedPrimePowers s Y) (Classical.decPred _) E).card:ℚ) := by
  have hh:=ordinary_smooth_buffer_sqrt X Y hY hX E hE
  have hm:=mul_le_mul_of_nonneg_right hmargin (show 0≤(X:ℚ) by positivity)
  rw [show (4:ℚ)/Y.sqrt*X=2*(2*(X:ℚ)/Y.sqrt) by ring] at hm
  linarith

#print axioms power_smooth_density_retained
end Erdos287
