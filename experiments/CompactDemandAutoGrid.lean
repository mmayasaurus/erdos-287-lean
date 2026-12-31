import CompactDemandActualContact
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def shortCofactor (p d:ℕ):ℕ:=if p∣d then d/p else d

def shortGrid (p:ℕ) (S:Finset ℕ):ℕ:=∏ d∈S,shortCofactor p d

def shortInverse (p i:ℕ):ℕ:=((i:ZMod p)⁻¹).val

theorem short_cofactor_properties (p d:ℕ) [Fact p.Prime]
    (hd:0 < d) (hb:d < p^2):
    0 < shortCofactor p d ∧ ¬p∣shortCofactor p d := by
  have hp:0 < p:=(Fact.out : p.Prime).pos
  unfold shortCofactor
  split_ifs with h
  · have hq:=Nat.div_mul_cancel h
    refine ⟨?_,?_⟩
    · apply Nat.pos_of_ne_zero
      intro he
      rw [he,zero_mul] at hq
      omega
    · intro hn
      have h2:p*p∣d:=by
        rw [←hq]
        exact Nat.mul_dvd_mul_right hn p
      have hh:=Nat.le_of_dvd hd h2
      nlinarith
  · exact ⟨hd,h⟩

theorem short_grid_properties (p:ℕ) [Fact p.Prime] (S:Finset ℕ)
    (hpos:∀ d∈S,0 < d) (hbound:∀ d∈S,d < p^2):
    0 < shortGrid p S ∧ Nat.Coprime p (shortGrid p S) := by
  classical
  unfold shortGrid
  constructor
  · apply Finset.prod_pos
    intro d hd
    exact (short_cofactor_properties p d (hpos d hd) (hbound d hd)).1
  · apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    induction S using Finset.induction_on with
    | empty => simp [(Fact.out : p.Prime).not_dvd_one]
    | @insert d S hd ih =>
      rw [Finset.prod_insert hd]
      exact (Fact.out : p.Prime).not_dvd_mul
        (short_cofactor_properties p d (hpos d (Finset.mem_insert_self _ _)) (hbound d (Finset.mem_insert_self _ _))).2
        (ih (fun x hx=>hpos x (Finset.mem_insert_of_mem hx)) (fun x hx=>hbound x (Finset.mem_insert_of_mem hx)))

theorem short_inverse_mod (p c:ℕ) [Fact p.Prime] (hc:¬p∣c):
    c*shortInverse p c ≡ 1 [MOD p] := by
  have hunit:(c:ZMod p)≠0:=fun h=>hc ((ZMod.natCast_eq_zero_iff c p).mp h)
  have he:((c*shortInverse p c:ℕ):ZMod p)=((1:ℕ):ZMod p):=by
    rw [Nat.cast_mul,Nat.cast_one]
    unfold shortInverse
    rw [ZMod.natCast_zmod_val,mul_inv_cancel₀ hunit]
  have hh:=congrArg ZMod.val he
  simpa only [ZMod.val_natCast,Nat.ModEq] using hh

theorem short_grid_weights (p:ℕ) [Fact p.Prime] (S:Finset ℕ)
    (hpos:∀ d∈S,0 < d) (hbound:∀ d∈S,d < p^2):
    ∀ d∈S,d∣p*shortGrid p S ∧
      (p*shortGrid p S)/d ≡ shortGrid p S*(if p∣d then shortInverse p (d/p) else 0) [MOD p] := by
  classical
  intro d hd
  let c:=shortCofactor p d
  let L:=shortGrid p S
  have hc:c∣L:=Finset.dvd_prod_of_mem _ hd
  have hcp:¬p∣c:=(short_cofactor_properties p d (hpos d hd) (hbound d hd)).2
  have hcop:Nat.Coprime p c:=(Fact.out : p.Prime).coprime_iff_not_dvd.mpr hcp
  have hinv:=short_inverse_mod p c hcp
  have hp:0 < p:=(Fact.out : p.Prime).pos
  by_cases hpd:p∣d
  · have he:d=p*c:=by
      dsimp [c,shortCofactor]
      rw [if_pos hpd,Nat.mul_comm,Nat.div_mul_cancel hpd]
    have h:=supported_weight p L d p c (shortInverse p c) he (dvd_refl p) hc (hpos d hd) hcop hinv
    refine ⟨by rw [he]; exact Nat.mul_dvd_mul_left p hc,?_⟩
    simpa [L,c,shortCofactor,hpd,Nat.div_self hp] using h
  · have he:c=d:=by simp [c,shortCofactor,hpd]
    have h:=supported_weight p L d 1 c (shortInverse p c) (by simpa [he]) (one_dvd p) hc (hpos d hd) hcop hinv
    refine ⟨by rw [←he];exact dvd_mul_of_dvd_right hc p,?_⟩
    rw [if_neg hpd,Nat.mul_zero]
    apply h.trans
    apply Nat.modEq_zero_iff_dvd.mpr
    simp only [Nat.div_one]
    exact dvd_mul_of_dvd_right (dvd_mul_right p _) _

#print axioms short_cofactor_properties
#print axioms short_grid_properties
#print axioms short_inverse_mod
#print axioms short_grid_weights
end Erdos287
