import SupportPairActual
open scoped BigOperators
namespace Erdos287

/-- Gap 1 or 2 adjacent pairs map into the two-variable rational
    S-unit equation x+y=1 with d=b−a. The gap is included as a tag
    because solutions may coincide for different gaps. -/
def unitPairCode (p : ℕ×ℕ) : ℕ×(ℚ×ℚ) :=
    (p.2-p.1,(-(p.1:ℚ)/(p.2-p.1:ℕ),(p.2:ℚ)/(p.2-p.1:ℕ)))

theorem unit_pair_code_sum (a b : ℕ) (hab:a<b) :
    (unitPairCode (a,b)).2.1+(unitPairCode (a,b)).2.2=1 := by
  have hd : 0<b-a := Nat.sub_pos_of_lt hab
  have hdq : (0:ℚ)<(b-a:ℕ) := by exact_mod_cast hd
  dsimp [unitPairCode]
  rw [←add_div]
  apply (div_eq_iff hdq.ne').2
  rw [one_mul,Nat.cast_sub hab.le]
  ring

theorem unit_pair_code_injective (Q : Finset (ℕ×ℕ))
    (hQ:∀ p∈Q,p.1<p.2) :
    Set.InjOn unitPairCode (↑Q:Set (ℕ×ℕ)) := by
  intro p hp q hq he
  have hdiff := congrArg Prod.fst he
  change p.2-p.1=q.2-q.1 at hdiff
  have hx := congrArg (fun z : ℕ×(ℚ×ℚ)=>z.2.1) he
  change -(p.1:ℚ)/(p.2-p.1:ℕ)=-(q.1:ℚ)/(q.2-q.1:ℕ) at hx
  rw [hdiff] at hx
  have hqp := hQ q hq
  have hd : ((q.2-q.1:ℕ):ℚ)≠0 := by
    exact_mod_cast (Nat.sub_pos_of_lt hqp).ne'
  have hx' := (div_left_inj₀ hd).mp hx
  have hpn : p.1=q.1 := by exact_mod_cast (neg_injective hx')
  apply Prod.ext hpn
  have hpp := hQ p hp
  omega

/-- If every supported pair maps into a bounded menu for each gap,
    the actual pair count is at most twice that menu bound. -/
theorem unit_pair_menu_budget (Q : Finset (ℕ×ℕ)) (V : Finset (ℚ×ℚ))
    (hQ:∀ p∈Q,p.1<p.2 ∧ p.2≤p.1+2)
    (hV:∀ p∈Q,(unitPairCode p).2∈V) :
    Q.card≤2*V.card := by
  classical
  have h := Finset.card_le_card_of_injOn unitPairCode
    (s:=Q) (t:=({1,2}:Finset ℕ).product V)
    (by
      intro p hp
      have hq := hQ p hp
      apply Finset.mem_product.mpr
      refine ⟨?_,hV p hp⟩
      change p.2-p.1∈({1,2}:Finset ℕ)
      simp
      omega)
    (unit_pair_code_injective Q (fun p hp=>(hQ p hp).1))
  simpa using h

#print axioms unit_pair_code_sum
#print axioms unit_pair_code_injective
#print axioms unit_pair_menu_budget
end Erdos287
