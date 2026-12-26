import CoprimeProgressionResidue
open scoped BigOperators
namespace Erdos287

/-- Distinct primes combine the simultaneous divisor tests exactly. -/
theorem prime_product_dvd_iff (T:Finset ℕ) (n:ℕ) (hp:∀ q∈T,q.Prime) :
    (∏ q∈T,q)∣n ↔ ∀ q∈T,q∣n := by
  classical
  constructor
  · intro h q hq
    exact (Finset.dvd_prod_of_mem (fun q=>q) hq).trans h
  · intro h
    induction T using Finset.induction_on with
    | empty => simp
    | insert q T hq ih =>
      have hqt:∀ t∈T,t.Prime:=fun t ht=>hp t (Finset.mem_insert_of_mem ht)
      have hqp:q.Prime:=hp q (Finset.mem_insert_self _ _)
      have hco:q.Coprime (∏ t∈T,t):=Nat.coprime_prod_right_iff.mpr (fun t ht=>(Nat.coprime_primes hqp (hqt t ht)).mpr (fun he=>hq (he ▸ ht)))
      rw [Finset.prod_insert hq]
      exact hco.mul_dvd_of_dvd_of_dvd (h q (Finset.mem_insert_self _ _)) (ih hqt (fun t ht=>h t (Finset.mem_insert_of_mem ht)))

theorem finset_inf_mem {α:Type*} [Fintype α] [DecidableEq α]
    (T:Finset ℕ) (S:ℕ→Finset α) (x:α) :
    x∈T.inf S ↔ ∀ q∈T,x∈S q := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert q T hq ih => simp [Finset.inf_insert,ih]

/-- Actual cofactor intersections satisfy the sieve error hypothesis. -/
theorem actual_cofactor_intersection_error (X p u:ℕ) (P T:Finset ℕ)
    (hp:p.Prime) (hP:∀ q∈P,q.Prime ∧ q≠p) (hT:T⊆P) :
    let S:=fun q:ℕ=>(Finset.univ:Finset (Fin X)).filter (fun i=>q∣u+p*i.val)
    |((T.inf S).card:ℚ)-(X:ℚ)*∏ q∈T,(1:ℚ)/q|<1 := by
  classical
  dsimp only
  let D:=∏ q∈T,q
  have hq:∀ q∈T,q.Prime:=fun q hq=>(hP q (hT hq)).1
  have hD:0<D:=Finset.prod_pos (fun q hq'=>(hq q hq').pos)
  have hcop:p.Coprime D:=Nat.coprime_prod_right_iff.mpr (fun q hq'=>(Nat.coprime_primes hp (hq q hq')).mpr (hP q (hT hq')).2.symm)
  let S:=fun q:ℕ=>(Finset.univ:Finset (Fin X)).filter (fun i=>q∣u+p*i.val)
  have he:(T.inf S).image Fin.val=(Finset.range X).filter (fun i=>D∣u+p*i):=by
    ext i
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨j,hj,rfl⟩
      refine ⟨j.isLt,(prime_product_dvd_iff T _ hq).mpr ?_⟩
      intro q hq'
      have hh:=(finset_inf_mem T S j).mp hj q hq'
      exact (Finset.mem_filter.mp hh).2
    · rintro ⟨hi,hd⟩
      refine ⟨⟨i,hi⟩,(finset_inf_mem T S ⟨i,hi⟩).mpr ?_,rfl⟩
      intro q hq'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(prime_product_dvd_iff T _ hq).mp hd q hq'⟩
  have hc:((T.inf S).card)=((Finset.range X).filter (fun i=>D∣u+p*i)).card:=by
    rw [←he,Finset.card_image_of_injective _ Fin.val_injective]
  change |((T.inf S).card:ℚ)-(X:ℚ)*∏ q∈T,(1:ℚ)/q|<1
  rw [hc,Finset.prod_div_distrib]
  simp only [Finset.prod_const_one,one_div]
  rw [←div_eq_mul_inv]
  simpa [D,Nat.cast_prod] using coprime_progression_error X D p u hD hp.pos hcop

/-- Real coprime cofactor reserve in a progression of length X. -/
theorem actual_cofactor_sieve_count (X p u:ℕ) (P:Finset ℕ)
    (hp:p.Prime) (hP:∀ q∈P,q.Prime ∧ q≠p) :
    (X:ℚ)/(P.card+1:ℕ)-(2:ℚ)^P.card≤
      (((Finset.range X).filter (fun i=>∀ q∈P,¬q∣u+p*i)).card:ℚ) := by
  classical
  let S:=fun q:ℕ=>(Finset.univ:Finset (Fin X)).filter (fun i=>q∣u+p*i.val)
  have h:=joint_sieve_reserve_bound P S X (by positivity) (fun q hq=>(hP q hq).1.two_le)
    (fun T hT=>(actual_cofactor_intersection_error X p u P T hp hP (Finset.mem_powerset.mp hT)).le)
  have he:(P.inf fun q=>(S q)ᶜ).image Fin.val=(Finset.range X).filter (fun i=>∀ q∈P,¬q∣u+p*i):=by
    ext i
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨j,hj,rfl⟩
      refine ⟨j.isLt,?_⟩
      intro q hq hd
      have hh:=(finset_inf_mem P (fun q=>(S q)ᶜ) j).mp hj q hq
      exact (Finset.mem_compl.mp hh) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩)
    · rintro ⟨hi,hh⟩
      refine ⟨⟨i,hi⟩,(finset_inf_mem P (fun q=>(S q)ᶜ) ⟨i,hi⟩).mpr ?_,rfl⟩
      intro q hq
      apply Finset.mem_compl.mpr
      intro hj
      exact hh q hq (Finset.mem_filter.mp hj).2
  have hc:((P.inf fun q=>(S q)ᶜ).card)=((Finset.range X).filter (fun i=>∀ q∈P,¬q∣u+p*i)).card:=by
    rw [←he,Finset.card_image_of_injective _ Fin.val_injective]
  rwa [hc] at h
#print axioms prime_product_dvd_iff
#print axioms actual_cofactor_intersection_error
#print axioms actual_cofactor_sieve_count
end Erdos287
