import XingSmoothProducts
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Multipliers below the prime band cannot obscure the chosen large-prime
subset. The product map is injective across different subsets and cofactors. -/
theorem xing_product_cofactor_inj (P:Finset ℕ) (L:ℕ)
    (hP:∀ p∈P,p.Prime∧L≤p)
    (F:Finset (Finset ℕ×ℕ))
    (hF:∀ z∈F,z.1⊆P∧0<z.2∧z.2<L):
    Set.InjOn (fun z:Finset ℕ×ℕ=>(∏ p∈z.1,p)*z.2) (↑F:Set (Finset ℕ×ℕ)) := by
  classical
  intro a ha b hb he
  obtain ⟨haS,ha0,haL⟩:=hF a ha
  obtain ⟨hbS,hb0,hbL⟩:=hF b hb
  have hap:0<∏ p∈a.1,p:=Finset.prod_pos fun p hp=>(hP p (haS hp)).1.pos
  have hbp:0<∏ p∈b.1,p:=Finset.prod_pos fun p hp=>(hP p (hbS hp)).1.pos
  have H:∀ p∈P, a.2.factorization p=0 ∧ b.2.factorization p=0:=by
    intro p hp
    constructor <;> by_contra hh
    · exact (not_le_of_gt (haL.trans_le (hP p hp).2)) (Nat.le_of_dvd ha0 (Nat.dvd_of_factorization_pos hh))
    · exact (not_le_of_gt (hbL.trans_le (hP p hp).2)) (Nat.le_of_dvd hb0 (Nat.dvd_of_factorization_pos hh))
  have hAB:a.1=b.1:=by
    ext p
    by_cases hp:p∈P
    · have h:=congrArg (fun n:ℕ=>n.factorization p) he
      rw [Nat.factorization_mul hap.ne' ha0.ne',Nat.factorization_mul hbp.ne' hb0.ne', Finsupp.add_apply,Finsupp.add_apply,
          (H p hp).1,(H p hp).2,add_zero,add_zero,
          xing_prime_subset_factorization a.1 (fun p h=> (hP p (haS h)).1),
          xing_prime_subset_factorization b.1 (fun p h=> (hP p (hbS h)).1)] at h
      by_cases ha:p∈a.1 <;> by_cases hb:p∈b.1 <;> simp_all
    · have ha':p∉a.1:=fun h=>hp (haS h)
      have hb':p∉b.1:=fun h=>hp (hbS h)
      simp [ha',hb']
  change (∏ p∈a.1,p)*a.2=(∏ p∈b.1,p)*b.2 at he
  rw [←hAB] at he
  exact Prod.ext hAB (Nat.eq_of_mul_eq_mul_left hap he)

#print axioms xing_product_cofactor_inj
end Erdos287
