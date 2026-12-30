import CompactGlobalGrowingTargets
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0

/-- The rank-three unit-equation bound, stated in the concrete
coordinate-pair form needed for this application. This is an explicit
hypothesis, not an axiom or a formalization of Beukers-Schlickewei. -/
def rankThreeUnitBound : Prop :=
  ∀ (x y u v:ℚ), x≠0→y≠0→u≠0→v≠0→
    ∀ V:Finset (ℚ×ℚ),
      (∀ t∈V, ∃ n a b:ℤ,t.1=x^n*u^a ∧ t.2=y^n*v^b ∧ t.1+t.2=1) →
      V.card≤2^32

theorem rank_three_to_global (h:rankThreeUnitBound) :
    ∀ p q:ℕ,p.Prime→q.Prime→p≠q→∀ k l:ℕ,0<k→0<l→∀ c:ℤ,c=1∨c= -1→
      ∀ V:Finset (ℕ×ℕ),(∀ t∈V,(k:ℤ)*p^t.1-(l:ℤ)*q^t.2=c)→V.card≤2^32 := by
  intro p q hp hq hpq k l hk hl c hc V hV
  have hc0:c≠0:=by rcases hc with rfl|rfl <;> decide
  have hcQ:(c:ℚ)≠0:=by exact_mod_cast hc0
  let x:ℚ:=k/c
  let y:ℚ:= -(l:ℚ)/c
  let f:ℕ×ℕ→ℚ×ℚ:=fun t=>(x*p^t.1,y*q^t.2)
  have hx:x≠0:=by dsimp [x];exact div_ne_zero (by positivity) hcQ
  have hy:y≠0:=by dsimp [y];exact div_ne_zero (neg_ne_zero.mpr (by positivity)) hcQ
  have hpQ:(p:ℚ)≠0:=by exact_mod_cast hp.ne_zero
  have hqQ:(q:ℚ)≠0:=by exact_mod_cast hq.ne_zero
  have hinj:Set.InjOn f (↑V:Set (ℕ×ℕ)):=by
    intro a ha b hb he
    have h1:x*(p:ℚ)^a.1=x*(p:ℚ)^b.1:=congrArg Prod.fst he
    have h2:y*(q:ℚ)^a.2=y*(q:ℚ)^b.2:=congrArg Prod.snd he
    have hp':(p:ℚ)^a.1=(p:ℚ)^b.1:=mul_left_cancel₀ hx h1
    have hq':(q:ℚ)^a.2=(q:ℚ)^b.2:=mul_left_cancel₀ hy h2
    have hp'':p^a.1=p^b.1:=by exact_mod_cast hp'
    have hq'':q^a.2=q^b.2:=by exact_mod_cast hq'
    exact Prod.ext ((Nat.pow_right_injective hp.two_le) hp'') ((Nat.pow_right_injective hq.two_le) hq'')
  have hh:∀ t∈V.image f,∃ n a b:ℤ,t.1=x^n*(p:ℚ)^a∧t.2=y^n*(q:ℚ)^b∧t.1+t.2=1:=by
    intro t ht
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp ht
    refine ⟨1,w.1,w.2,by simp [f],by simp [f],?_⟩
    have he:(k:ℚ)*p^w.1-(l:ℚ)*q^w.2=c:=by exact_mod_cast hV w hw
    dsimp [f,x,y]
    field_simp
    linarith
  have hB:=h x y p q hx hy hpQ hqQ (V.image f) hh
  simpa [Finset.card_image_of_injOn hinj] using hB
#print axioms rank_three_to_global
end Erdos287.FreeLayerLift
