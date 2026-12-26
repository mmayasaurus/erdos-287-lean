import MatchedHighRowGrid
open scoped BigOperators
namespace Erdos287

/-- A signed numerator computed with the product of the actual
    changed cofactors: each summand is at most K^(k−1). -/
theorem signed_cofactor_small_bound (C : Finset ℕ) (K : ℕ) (sgn : ℕ→ℤ)
    (hC:∀ c∈C,0<c ∧ c≤K) (hs:∀ c∈C,|sgn c|≤1) :
    |∑ c∈C,sgn c*((∏ d∈C,d)/c:ℕ)|≤(C.card*K^(C.card-1):ℕ) := by
  classical
  have hterm (c:ℕ) (hc:c∈C) :
      |sgn c*((∏ d∈C,d)/c:ℕ)|≤(K^(C.card-1):ℕ) := by
    have hc0 := (hC c hc).1
    have he : (∏ d∈C,d)/c=∏ d∈C.erase c,d := by
      rw [←Finset.prod_erase_mul _ _ hc,Nat.mul_div_cancel _ hc0]
    have hp : (∏ d∈C.erase c,d)≤K^(C.card-1) := by
      rw [←Finset.card_erase_of_mem hc,←Finset.prod_const]
      exact Finset.prod_le_prod (fun d hd=>(hC d (Finset.mem_of_mem_erase hd)).2)
    rw [abs_mul,he]
    have hnon : (0:ℤ)≤((∏ d∈C.erase c,d:ℕ):ℤ) := Int.natCast_nonneg _
    rw [abs_of_nonneg hnon]
    have hpi : ((∏ d∈C.erase c,d:ℕ):ℤ)≤(K^(C.card-1):ℕ) := by exact_mod_cast hp
    calc
      _ ≤ 1*((∏ d∈C.erase c,d:ℕ):ℤ) := mul_le_mul_of_nonneg_right (hs c hc) hnon
      _ ≤ _ := by rw [one_mul]; exact hpi
  calc
    _ ≤ ∑ c∈C,|sgn c*((∏ d∈C,d)/c:ℕ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c∈C,((K^(C.card-1):ℕ):ℤ) := Finset.sum_le_sum hterm
    _ = _ := by simp [nsmul_eq_mul,Nat.cast_mul,mul_comm]

/-- A neutral modular row with sufficiently few small cofactors
    has *zero* exact signed numerator, independent of matching. -/
theorem sparse_cofactor_neutral (C:Finset ℕ) (K p:ℕ) (sgn:ℕ→ℤ)
    (hC:∀ c∈C,0<c ∧ c≤K) (hs:∀ c∈C,|sgn c|≤1)
    (hdiv:(p:ℤ)∣∑ c∈C,sgn c*((∏ d∈C,d)/c:ℕ))
    (hsmall:C.card*K^(C.card-1)<p) :
    (∑ c∈C,sgn c*((∏ d∈C,d)/c:ℕ))=0 := by
  have hb:=signed_cofactor_small_bound C K sgn hC hs
  have hp : (0:ℤ)<p := by exact_mod_cast (show 0<p by omega)
  have hsmall' : ((C.card*K^(C.card-1):ℕ):ℤ)<p := by exact_mod_cast hsmall
  obtain ⟨k,hk⟩ := hdiv
  by_contra hne
  have hk0:k≠0 := by
    intro h
    rw [h,mul_zero] at hk
    exact hne hk
  have hk1:1≤|k| := by
    have hh:=abs_pos.mpr hk0
    omega
  rw [hk,abs_mul,abs_of_pos hp] at hb
  have hmul:=mul_le_mul_of_nonneg_left hk1 hp.le
  omega

/-- Transfer the signed integer numerator zero to the actual mass
    of denominators p*c, with no global-grid assumption. -/
theorem sparse_cofactor_mass_neutral (C:Finset ℕ) (K p:ℕ) (sgn:ℕ→ℤ)
    (hp:0<p)
    (hC:∀ c∈C,0<c ∧ c≤K) (hs:∀ c∈C,|sgn c|≤1)
    (hdiv:(p:ℤ)∣∑ c∈C,sgn c*((∏ d∈C,d)/c:ℕ))
    (hsmall:C.card*K^(C.card-1)<p) :
    (∑ c∈C,(sgn c:ℚ)/(p*c:ℕ))=0 := by
  let L := ∏ d∈C,d
  have hL : L≠0 := (Finset.prod_ne_zero_iff.mpr (fun c hc=>(hC c hc).1.ne'))
  have hzero := sparse_cofactor_neutral C K p sgn hC hs hdiv hsmall
  have hq : (∑ c∈C,(sgn c:ℚ)/(p*c:ℕ))*((p*L:ℕ):ℚ)=
      ((∑ c∈C,sgn c*(L/c:ℕ):ℤ):ℚ) := by
    rw [Finset.sum_mul,Int.cast_sum]
    apply Finset.sum_congr rfl
    intro c hc
    have hc0 := (hC c hc).1
    have hcq : (c:ℚ)≠0 := by exact_mod_cast hc0.ne'
    have hpq : (p:ℚ)≠0 := by exact_mod_cast hp.ne'
    have hd : c∣L := Finset.dvd_prod_of_mem id hc
    have hcd : ((L/c:ℕ):ℚ)*(c:ℚ)=L := by exact_mod_cast Nat.div_mul_cancel hd
    rw [Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
    have hfrac : (L:ℚ)/(c:ℚ)=((L/c:ℕ):ℚ) := (div_eq_iff hcq).2 hcd.symm
    calc
      _ = (sgn c:ℚ)*((L:ℚ)/c) := by field_simp; push_cast; ring
      _ = _ := by rw [hfrac]
  have hzero' : (∑ c∈C,sgn c*(L/c:ℕ):ℤ)=0 := hzero
  rw [hzero',Int.cast_zero] at hq
  exact (mul_eq_zero.mp hq).resolve_right (by exact_mod_cast (Nat.mul_ne_zero hp.ne' hL))

#print axioms signed_cofactor_small_bound
#print axioms sparse_cofactor_neutral
#print axioms sparse_cofactor_mass_neutral
end Erdos287
