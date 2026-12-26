import TopPowerLogCriterion
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.Complex.ExponentialBounds
open scoped BigOperators
open Real Finset Height
namespace Erdos287
set_option maxHeartbeats 1000000

/-- A local copy of the numerical constant in the published
Matveev rational specialization, with attribution in replay note. -/
noncomputable def fourBaseConstant (a:Fin 4→ℚ) : ℝ :=
  Real.exp 1/2*(4:ℝ)^(4.5:ℝ)*30^7*∏ i,max 1 (logHeight₁ (a i))

theorem four_base_constant_le (w:Fin 4→ℕ) (B:ℝ) (hB:1≤B)
    (hw:∀ i,0<w i ∧ (w i:ℝ)≤B) :
    fourBaseConstant (fun i=>(w i:ℚ))≤10^14*(1+Real.log B)^4 := by
  have hlog:0≤Real.log B:=Real.log_nonneg hB
  have hh:∀ i:Fin 4,max 1 (logHeight₁ (w i:ℚ))≤1+Real.log B:=by
    intro i
    haveI:NeZero (w i):=⟨(hw i).1.ne'⟩
    rw [Rat.logHeight₁_natCast]
    have h:=Real.log_le_log (by exact_mod_cast (hw i).1) (hw i).2
    exact max_le (by linarith) (by linarith)
  have hp: (∏ i:Fin 4,max 1 (logHeight₁ (w i:ℚ)))≤∏ _i:Fin 4,(1+Real.log B):=by
    apply Finset.prod_le_prod₀
    · intro i hi; exact zero_le_one.trans (le_max_left _ _)
    · intro i hi;exact hh i
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hp
  have hpow:(4:ℝ)^(4.5:ℝ)≤4^5:=by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have he:Real.exp 1≤3:=Real.exp_one_lt_three.le
  unfold fourBaseConstant
  calc
    _≤(3:ℝ)/2*4^5*30^7*(1+Real.log B)^4:=by gcongr
    _≤_:=by
      have hc:(3:ℝ)/2*4^5*30^7≤10^14:=by norm_num
      exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- Abstract statement identical to the four-variable case of
the public rational Matveev estimate. This keeps the integration
separate from the external proof's build. -/
def FourBaseLowerBound : Prop :=
  ∀ (a:Fin 4→ℚ), (∀ i,a i≠0) → ∀ (b:Fin 4→ℤ),
    (∏ i,a i ^ b i)≠1 →
    (Real.exp 1 * max 1 (((Finset.univ.sup (fun j=>(b j).natAbs : Fin 4→ℕ)):ℕ):ℝ)) ^ (-(fourBaseConstant a+1)) ≤
      |((∏ i,a i ^ b i:ℚ):ℝ)-1|

theorem four_base_top_power_bound (hbound:FourBaseLowerBound) (B E:ℝ) (hB:1≤B) (hE:1≤E) :
    topPowerLogBound B E := by
  intro u v p q i j hu hv hp hq huB hvB hpB hqB hi hj hne
  let w:Fin 4→ℕ:=![u,v,p,q]
  let a:Fin 4→ℚ:=fun k=>(w k:ℚ)
  let b:Fin 4→ℤ:=![1,-1,(i:ℤ),-(j:ℤ)]
  have hw:∀ k,0<w k ∧ (w k:ℝ)≤B:=by intro k;fin_cases k <;> simp [w] <;> constructor <;> assumption
  have ha:∀ k,a k≠0:=by intro k;dsimp [a];exact_mod_cast (hw k).1.ne'
  have hC:=four_base_constant_le w B hB hw
  have hC0:0≤fourBaseConstant a:=by
    unfold fourBaseConstant
    have hprod:0≤∏ k:Fin 4,max 1 (logHeight₁ (a k)):=Finset.prod_nonneg (fun k hk=>zero_le_one.trans (le_max_left _ _))
    positivity
  have hprod:((∏ k,a k ^ b k:ℚ):ℝ)=(u:ℝ)*(p:ℝ)^i/((v:ℝ)*(q:ℝ)^j):=by
    push_cast
    simp [a,b,w,Fin.prod_univ_succ,zpow_neg]
    field_simp
    <;> ring
  have hne':(∏ k,a k^b k)≠1:=by
    intro hh
    have hk:((∏ k,a k^b k:ℚ):ℝ)=1:=by exact_mod_cast hh
    rw [hprod] at hk
    exact hne ((div_eq_iff (by positivity : ((v:ℝ)*(q:ℝ)^j)≠0)).mp hk |>.trans (one_mul _))
  have hsup:(((Finset.univ.sup (fun k=>(b k).natAbs : Fin 4→ℕ)):ℕ):ℝ)≤E:=by
    have hn:∀ k:Fin 4,((b k).natAbs:ℝ)≤E:=by
      intro k;fin_cases k <;> simp [b] <;> assumption
    have hh:Finset.univ.sup (fun k=>(b k).natAbs : Fin 4→ℕ)≤Nat.floor E:=Finset.sup_le_iff.mpr (fun k hk=>(Nat.le_floor_iff (by linarith)).mpr (hn k))
    exact (by exact_mod_cast hh : (((Finset.univ.sup (fun k=>(b k).natAbs : Fin 4→ℕ)):ℕ):ℝ)≤(Nat.floor E:ℝ)).trans (Nat.floor_le (by linarith))
  let D:=max 1 (((Finset.univ.sup (fun k=>(b k).natAbs : Fin 4→ℕ)):ℕ):ℝ)
  have hD:1≤D:=le_max_left _ _
  have hDE:D≤E:=max_le hE hsup
  have hL:=hbound a ha b hne'
  rw [hprod] at hL
  change (Real.exp 1*D)^(-(fourBaseConstant a+1))≤_ at hL
  have hD0:0<D:=by linarith
  have hlogD:Real.log D≤Real.log E:=Real.log_le_log hD0 hDE
  have hlogE:0≤Real.log E:=Real.log_nonneg hE
  have hlogD0:0≤Real.log D:=Real.log_nonneg hD
  have hcomp:(fourBaseConstant a+1)*(1+Real.log D)≤(10^14*(1+Real.log B)^4+1)*(1+Real.log E):=by
    gcongr
  rw [Real.rpow_def_of_pos (by positivity),Real.log_mul (Real.exp_pos _).ne' hD0.ne',Real.log_exp] at hL
  apply le_trans _ hL
  apply Real.exp_le_exp.mpr
  nlinarith
#print axioms four_base_constant_le
#print axioms four_base_top_power_bound
end Erdos287
