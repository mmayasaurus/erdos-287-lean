import SmoothTailMassBarrier
import GapLowerSpan
open scoped BigOperators
namespace Erdos287

theorem unitSum_between_card_bounds (ys : List Nat) (M T : Nat)
    (hM : 0 < M) (hMT : M ≤ T)
    (hb : ∀ d ∈ ys, M ≤ d ∧ d ≤ T) :
    (ys.length : ℚ)/T ≤ unitSum ys ∧ unitSum ys ≤ (ys.length : ℚ)/M := by
  induction ys with
  | nil => simp [unitSum]
  | cons a ys ih =>
    have ha := hb a (by simp)
    have hs := ih (fun d hd => hb d (by simp [hd]))
    have hmq : (0:ℚ) < M := by exact_mod_cast hM
    have htq : (0:ℚ) < T := by exact_mod_cast (hM.trans_le hMT)
    have haq : (0:ℚ) < a := by exact_mod_cast (hM.trans_le ha.1)
    have hl : (1:ℚ)/T ≤ 1/a := (div_le_div_iff₀ htq haq).mpr (by simp only [one_mul]; exact_mod_cast ha.2)
    have hu : (1:ℚ)/a ≤ 1/M := (div_le_div_iff₀ haq hmq).mpr (by simp only [one_mul]; exact_mod_cast ha.1)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,unitSum,List.map_cons,List.sum_cons] at *
    rw [add_div,add_div]
    constructor <;> linarith [hs.1,hs.2]

/-- A terminal gap-two list cannot realize a small residual if its
eligible denominator count has density bounded strictly below one half.
The density estimate itself is supplied as an explicit hypothesis. -/
theorem smooth_tail_gap_transfer (a M T : Nat) (ys : List Nat)
    (hM : 0<M) (ha : a≤M) (hMT : M≤T)
    (hg : smallGaps (a::ys)) (hT : T∈ys)
    (hb : ∀ d∈ys,M≤d ∧ d≤T)
    (r rho delta : ℚ)
    (hr : 0<r) (hrho : 0≤rho) (hd : 0<delta)
    (hdensity : 2*rho≤1-delta) (hsmall : 4*r≤delta)
    (hlarge : 1<delta*r*M)
    (he : unitSum ys=r)
    (hc : (ys.length:ℚ)≤rho*((T:ℚ)-M+1)) : False := by
  have hs := unitSum_between_card_bounds ys M T hM hMT hb
  rw [he] at hs
  have hm : (0:ℚ)<M := by exact_mod_cast hM
  have ht : (0:ℚ)<T := by exact_mod_cast (hM.trans_le hMT)
  have hsp := gap_span_bound a ys hg T (by simp [hT])
  have hspq : (T:ℚ)≤(M:ℚ)+2*(ys.length:ℚ) := by exact_mod_cast (show T≤M+2*ys.length by omega)
  exact smooth_tail_mass_barrier M T r ys.length rho delta hm
    (by exact_mod_cast hMT) hr hrho hd hdensity hsmall hlarge
    ((le_div_iff₀ hm).mp hs.2) ((div_le_iff₀ ht).mp hs.1)
    (by linarith) hc

#print axioms smooth_tail_gap_transfer
end Erdos287
