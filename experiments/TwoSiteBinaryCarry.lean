import BinaryCarryDigits
open scoped BigOperators
namespace Erdos287

def carryDigit (w k:ℕ):ℕ:=w/2^k%2

theorem carry_digit_separates (u v:ℕ) (hu:0<u) (hv:0<v) (hne:u≠v):
    ∃ i j:ℕ, ((carryDigit u i:ℤ)*(carryDigit v j:ℤ)-(carryDigit v i:ℤ)*(carryDigit u j:ℤ)=1)∨
      ((carryDigit u i:ℤ)*(carryDigit v j:ℤ)-(carryDigit v i:ℤ)*(carryDigit u j:ℤ)= -1):=by
  classical
  have hex:∃ i:ℕ,carryDigit u i≠carryDigit v i:=by
    by_contra! h
    apply hne
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_eq_decide_div_mod_eq]
    exact congrArg (fun n:ℕ=>decide (n=1)) (h i)
  obtain ⟨i,hi⟩:=hex
  have hu2:carryDigit u i<2:=Nat.mod_lt _ (by decide)
  have hv2:carryDigit v i<2:=Nat.mod_lt _ (by decide)
  have hc:(carryDigit u i=0∧carryDigit v i=1)∨(carryDigit u i=1∧carryDigit v i=0):=by omega
  rcases hc with ⟨h0,h1⟩|⟨h1,h0⟩
  · obtain ⟨j,hj⟩:=Nat.exists_testBit_of_ne_zero hu.ne'
    have hj':carryDigit u j=1:=by simpa [carryDigit,Nat.testBit_eq_decide_div_mod_eq] using hj
    exact ⟨i,j,Or.inr (by simp [h0,h1,hj'])⟩
  · obtain ⟨j,hj⟩:=Nat.exists_testBit_of_ne_zero hv.ne'
    have hj':carryDigit v j=1:=by simpa [carryDigit,Nat.testBit_eq_decide_div_mod_eq] using hj
    exact ⟨i,j,Or.inl (by simp [h0,h1,hj'])⟩

/-- At most four selected dyadic thresholds recover two potentially
fractional coordinates with distinct nonzero cleared weights.
These thresholds depend on the two sites, unlike W897's one-site
bounded-ratio thresholds. -/
theorem two_site_four_adaptive_dyadic (u v:ℕ) (hu:0<u) (hv:0<v) (hne:u≠v):
    ∃ K:Finset ℕ,K.card≤4 ∧ ∀ x y:ℚ,
      (∀ k∈K,carryInteger (((u/2^k:ℕ):ℚ)*x+((v/2^k:ℕ):ℚ)*y))→
      carryInteger x∧carryInteger y:=by
  classical
  obtain ⟨i,j,hdet⟩:=carry_digit_separates u v hu hv hne
  let K:Finset ℕ:={i,i+1,j,j+1}
  refine ⟨K,?_,?_⟩
  · have h1:=Finset.card_insert_le i ({i+1,j,j+1}:Finset ℕ)
    have h2:=Finset.card_insert_le (i+1) ({j,j+1}:Finset ℕ)
    have h3:=Finset.card_insert_le j ({j+1}:Finset ℕ)
    simp only [Finset.card_singleton] at h3
    change ({i,i+1,j,j+1}:Finset ℕ).card≤4
    omega
  · intro x y h
    have hdigit (k:ℕ) (hk:k∈K) (hk':k+1∈K):
        carryInteger ((carryDigit u k:ℚ)*x+(carryDigit v k:ℚ)*y):=by
      have hh:=carry_integer_sub_double _ _ (h k hk) (h (k+1) hk')
      have hq (w:ℕ): ((carryDigit w k:ℕ):ℚ)+2*((w/2^(k+1):ℕ):ℚ)=((w/2^k:ℕ):ℚ):=by
        have he:=Nat.mod_add_div (w/2^k) 2
        rw [Nat.div_div_eq_div_mul,←pow_succ] at he
        exact_mod_cast he
      have he:((u/2^k:ℕ):ℚ)*x+((v/2^k:ℕ):ℚ)*y-
          2*(((u/2^(k+1):ℕ):ℚ)*x+((v/2^(k+1):ℕ):ℚ)*y)=
          (carryDigit u k:ℚ)*x+(carryDigit v k:ℚ)*y:=by linear_combination -x*(hq u)-y*(hq v)
      rwa [he] at hh
    have hi:=hdigit i (by simp [K]) (by simp [K])
    have hj:=hdigit j (by simp [K]) (by simp [K])
    simpa [carryInteger] using two_site_unit_det x y (carryDigit u i) (carryDigit v i)
      (carryDigit u j) (carryDigit v j) hdet (by exact_mod_cast hi) (by exact_mod_cast hj)

#print axioms carry_digit_separates
#print axioms two_site_four_adaptive_dyadic
end Erdos287
