import HighValuationSweep
open scoped BigOperators
namespace Erdos287

/-- Distinct actual representatives in one layer, taking pairs of
cofactors and excluding at most one divisible by p per pair.
This lower bound is sufficient and avoids real floor estimates. -/
theorem exact_valuation_pool (a M p j X:ℕ) (hp:p.Prime)
    (hwide:a+p^j*(2*X+1)<M) :
    ∃ S:Finset ℕ,S.card=X ∧ ∀ n∈S,a<n ∧ n<M ∧ n.factorization p=j := by
  classical
  let d:=p^j
  let u:=a/d+1
  let f:=fun i:ℕ=>d*(if p∣u+2*i then u+2*i+1 else u+2*i)
  have hd:0<d:=pow_pos hp.pos _
  have hfinj:Set.InjOn f (Finset.range X):=by
    intro i hi k hk he
    have hh:=Nat.eq_of_mul_eq_mul_left hd he
    split_ifs at hh <;> omega
  refine ⟨(Finset.range X).image f,by rw [Finset.card_image_of_injOn hfinj,Finset.card_range],?_⟩
  intro n hn
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hn
  have hi':i<X:=Finset.mem_range.mp hi
  let c:=if p∣u+2*i then u+2*i+1 else u+2*i
  have hnc:¬p∣c:=by
    dsimp [c]
    split_ifs with h
    · intro h'
      have hdvd:=Nat.dvd_sub h' h
      simp at hdvd
      exact hp.ne_one hdvd
    · exact h
  have hcl:u≤c:=by dsimp [c];split_ifs <;> omega
  have hcu:c≤a/d+2*X+1:=by dsimp [c,u];split_ifs <;> omega
  have hc0:0<c:=by
    have hu:0<u:=Nat.succ_pos _
    exact hu.trans_le hcl
  have hl:a<d*u:=by
    have hh:=Nat.div_add_mod a d
    have hrem:=Nat.mod_lt a hd
    dsimp [u]
    rw [Nat.mul_add,mul_one]
    omega
  have h1:a<f i:=hl.trans_le (Nat.mul_le_mul_left d hcl)
  have h2:f i≤a+d*(2*X+1):=by
    change d*c≤_
    calc
      _≤d*(a/d+(2*X+1)):=Nat.mul_le_mul_left _ (by omega)
      _=d*(a/d)+d*(2*X+1):=by ring
      _≤_:=Nat.add_le_add_right (by simpa [Nat.mul_comm] using Nat.div_mul_le_self a d) _
  refine ⟨h1,h2.trans_lt hwide,?_⟩
  change (p^j*c).factorization p=j
  rw [Nat.factorization_mul (pow_pos hp.pos _).ne' hc0.ne',Finsupp.add_apply,Nat.Prime.factorization_pow hp,
    Nat.factorization_eq_zero_of_not_dvd hnc]
  simp

/-- Deleting at most b protected sites leaves p−1 independent
representatives in any sufficiently populated layer. -/
theorem exact_valuation_free_pool (a M p j b:ℕ) (C:Finset ℕ) (hp:p.Prime)
    (hC:C.card≤b) (hwide:a+p^j*(2*(p+b)+1)<M) :
    ∃ S:Finset ℕ,p≤S.card+1 ∧ Disjoint S C ∧
      ∀ n∈S,a<n ∧ n<M ∧ n.factorization p=j := by
  classical
  obtain ⟨T,hT,hsite⟩:=exact_valuation_pool a M p j (p+b) hp hwide
  refine ⟨T\C,?_,(Finset.disjoint_left.mpr (fun n hn hnc=>(Finset.mem_sdiff.mp hn).2 hnc)),fun n hn=>hsite n (Finset.mem_sdiff.mp hn).1⟩
  have hh:=Finset.card_sdiff_add_card_inter T C
  have hint:(T∩C).card≤C.card:=Finset.card_le_card Finset.inter_subset_right
  omega
#print axioms exact_valuation_pool
#print axioms exact_valuation_free_pool
end Erdos287
