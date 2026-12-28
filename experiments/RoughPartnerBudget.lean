import SelbergManyPrimeDensity
open scoped BigOperators
namespace Erdos287
/-- The total reciprocal mass of forbidden prime factors, averaged over
an arithmetic progression of potential partners. This permits composite
partners; no prime in a short interval is required. -/
theorem partner_factor_average (H A u:ℕ) (P:Finset ℕ)
    (hA:0<A) (hp:∀ p∈P,p.Prime∧A.Coprime p):
    ∑ i∈Finset.range H, ∑ p∈P.filter (fun p=>p∣u+A*i),(1:ℝ)/p
       ≤ (H:ℝ)*(∑ p∈P,(1:ℝ)/(p:ℝ)^2) + ∑ p∈P,(1:ℝ)/p := by
  classical
  calc
    _=∑ p∈P,∑ i∈(Finset.range H).filter (fun i=>p∣u+A*i),(1:ℝ)/p:=by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    _=∑ p∈P,(((Finset.range H).filter (fun i=>p∣u+A*i)).card:ℝ)*(1/p):=by
      simp [nsmul_eq_mul]
    _≤∑ p∈P,((H:ℝ)/p+1)*(1/p):=by
      apply Finset.sum_le_sum
      intro p hmem
      obtain ⟨hpr,hcop⟩:=hp p hmem
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hr:=sieve_coprime_progression_error H p A u hpr.pos hA hcop
      have hq:(((Finset.range H).filter (fun i=>p∣u+A*i)).card:ℚ)≤(H:ℚ)/p+1:=by
        have h:=(abs_lt.mp hr).2
        linarith
      have hcast:(((((Finset.range H).filter (fun i=>p∣u+A*i)).card:ℚ):ℝ))≤(((H:ℚ)/p+1:ℚ):ℝ):=(Rat.cast_le).mpr hq
      simpa only [Rat.cast_natCast,Rat.cast_add,Rat.cast_div,Rat.cast_one] using hcast
    _=_:=by
      rw [Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      ring

/-- A sufficiently small reciprocal-square tail and a long enough
progression guarantee a composite-or-prime partner whose prime
divisors have reciprocal mass at most a quarter. -/
theorem partner_factor_budget_exists (H A u:ℕ) (P:Finset ℕ)
    (hH:0<H) (hA:0<A) (hp:∀ p∈P,p.Prime∧A.Coprime p)
    (hsq:(∑ p∈P,(1:ℝ)/(p:ℝ)^2)≤1/8)
    (hsum:∑ p∈P,(1:ℝ)/p≤(H:ℝ)/8):
    ∃ i<H, (∑ p∈P.filter (fun p=>p∣u+A*i),(1:ℝ)/p)≤1/4 := by
  have hav:=partner_factor_average H A u P hA hp
  have hmul:=mul_le_mul_of_nonneg_left hsq (show (0:ℝ)≤H by positivity)
  by_contra! hn
  have hne:(Finset.range H).Nonempty:=⟨0,Finset.mem_range.mpr hH⟩
  have hlt:∑ _i∈Finset.range H,(1:ℝ)/4 <
    ∑ i∈Finset.range H,∑ p∈P.filter (fun p=>p∣u+A*i),(1:ℝ)/p := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro i hi
    exact hn i (Finset.mem_range.mp hi)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hlt
  linarith

#print axioms partner_factor_average
#print axioms partner_factor_budget_exists
end Erdos287

namespace Erdos287
/-- Elementary telescoping bound for the reciprocal-square tail. -/
theorem partner_reciprocal_square_tail (c n:ℕ) (hc:0<c):
    ∑ i∈Finset.range n,(1:ℝ)/((c+i+1:ℕ):ℝ)^2 ≤
      1/(c:ℝ)-1/((c+n:ℕ):ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hp:0<((c+n:ℕ):ℝ):=by exact_mod_cast (show 0<c+n by omega)
    have hh:(1:ℝ)/(((c+n:ℕ):ℝ)+1)^2≤1/((c+n:ℕ):ℝ)-1/(((c+n:ℕ):ℝ)+1):=by
      field_simp
      nlinarith
    push_cast at hh ih ⊢
    rw [show (c:ℝ)+((n:ℝ)+1)=(c:ℝ)+(n:ℝ)+1 by ring]
    linarith

theorem partner_large_prime_square_budget (P:Finset ℕ) (T:ℕ)
    (hp:∀ p∈P,8<p∧p≤T):
    ∑ p∈P,(1:ℝ)/(p:ℝ)^2≤1/8 := by
  classical
  let F:Finset ℕ:=(Finset.range T).image (fun i=>8+i+1)
  have hsub:P⊆F:=by
    intro p hm
    obtain ⟨hlo,hhi⟩:=hp p hm
    exact Finset.mem_image.mpr ⟨p-9,Finset.mem_range.mpr (by omega),by omega⟩
  calc
    _≤∑ p∈F,(1:ℝ)/(p:ℝ)^2:=Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>by positivity)
    _=∑ i∈Finset.range T,(1:ℝ)/((8+i+1:ℕ):ℝ)^2:=by
      dsimp [F]
      rw [Finset.sum_image]
      intro a ha b hb he
      change 8+a+1=8+b+1 at he
      omega
    _≤_:=by
      have h:=partner_reciprocal_square_tail 8 T (by decide)
      exact h.trans (sub_le_self _ (by positivity))

/-- A crude but sublinear reciprocal sum bound is enough for
polynomially wide local windows, avoiding analytic prime estimates. -/
theorem partner_reciprocal_sum_bound (P:Finset ℕ) (T:ℕ)
    (hp:∀ p∈P,0<p∧p≤T):
    ∑ p∈P,(1:ℝ)/p≤2*(T.sqrt:ℝ)+1 := by
  classical
  let S:=P.filter (fun p=>p≤T.sqrt)
  let L:=P.filter (fun p=>T.sqrt<p)
  have hpart: S∪L=P:=by
    ext p
    simp [S,L]
    constructor
    · intro h
      exact h.elim And.left And.left
    · intro hp
      by_cases h : p ≤ T.sqrt
      · exact Or.inl ⟨hp,h⟩
      · exact Or.inr ⟨hp,lt_of_not_ge h⟩
  have hdis:Disjoint S L:=by
    apply Finset.disjoint_left.mpr
    intro p hs hl
    exact (not_lt_of_ge (Finset.mem_filter.mp hs).2) (Finset.mem_filter.mp hl).2
  have hS:S.card≤T.sqrt:=by
    have hsub:S⊆Finset.Icc 1 T.sqrt:=by
      intro p h
      obtain ⟨hP,hsmall⟩:=Finset.mem_filter.mp h
      exact Finset.mem_Icc.mpr ⟨(hp p hP).1,hsmall⟩
    have h:=Finset.card_le_card hsub
    simpa using h
  have hL:L.card≤T:=by
    have hsub:L⊆Finset.Icc 1 T:=by
      intro p hm
      obtain ⟨hP,_⟩:=Finset.mem_filter.mp hm
      exact Finset.mem_Icc.mpr ⟨(hp p hP).1,(hp p hP).2⟩
    have h:=Finset.card_le_card hsub
    simpa using h
  have h1:∑ p∈S,(1:ℝ)/p≤(T.sqrt:ℝ):=by
    calc
      _≤∑ _p∈S,(1:ℝ):=by
        apply Finset.sum_le_sum
        intro p hm
        have hp1:1≤p:=(hp p (Finset.mem_filter.mp hm).1).1
        exact (div_le_one (by positivity : (0:ℝ)<p)).mpr (by exact_mod_cast hp1)
      _≤_:=by simp;exact_mod_cast hS
  have h2:∑ p∈L,(1:ℝ)/p≤(T.sqrt:ℝ)+1:=by
    calc
      _≤∑ _p∈L,(1:ℝ)/((T.sqrt:ℝ)+1):=by
        apply Finset.sum_le_sum
        intro p hm
        have hgt:T.sqrt+1≤p:=by have :=(Finset.mem_filter.mp hm).2;omega
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hgt)
      _≤(T:ℝ)/((T.sqrt:ℝ)+1):=by
        simp [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (by positivity)
      _≤_:=by
        apply (div_le_iff₀ (by positivity)).mpr
        have h:=Nat.lt_succ_sqrt T
        have hh:T<(T.sqrt+1)^2:=by simpa [pow_two] using h
        have hr:(T:ℝ)<((T.sqrt:ℝ)+1)^2:=by exact_mod_cast hh
        nlinarith
  rw [←hpart,Finset.sum_union hdis]
  linarith
#print axioms partner_reciprocal_square_tail
#print axioms partner_large_prime_square_budget
#print axioms partner_reciprocal_sum_bound
end Erdos287

namespace Erdos287
/-- In a wide enough local progression 1 mod 210 there is an actual
odd partner with a small reciprocal-prime-factor budget. Neither t
nor its nearby neighbors have to be prime. -/
theorem rough_partner_supply (H v T:ℕ) (hH:0<H)
    (hwide:8*(2*T.sqrt+1)≤H)
    (hT:∀ i<H,210*(v+i)+1≤T):
    ∃ i<H, ∑ p∈(210*(v+i)+1).primeFactors,(1:ℝ)/p≤1/4 := by
  classical
  let P:Finset ℕ:=(Finset.Icc 9 T).filter Nat.Prime
  have hp:∀ p∈P,p.Prime∧Nat.Coprime 210 p:=by
    intro p hp
    obtain ⟨hmem,hpr⟩:=Finset.mem_filter.mp hp
    have hlo:9≤p:=(Finset.mem_Icc.mp hmem).1
    refine ⟨hpr,?_⟩
    apply Nat.Coprime.symm
    apply hpr.coprime_iff_not_dvd.mpr
    intro hd
    have hd':p∣2*3*5*7:=by simpa using hd
    rcases hpr.dvd_mul.mp hd' with hd''|hd''
    · rcases hpr.dvd_mul.mp hd'' with hd'''|hd'''
      · rcases hpr.dvd_mul.mp hd''' with hd4|hd4
        · have :=Nat.le_of_dvd (by decide:0<2) hd4;omega
        · have :=Nat.le_of_dvd (by decide:0<3) hd4;omega
      · have :=Nat.le_of_dvd (by decide:0<5) hd''';omega
    · have :=Nat.le_of_dvd (by decide:0<7) hd'';omega
  have hb:∀ p∈P,8<p∧p≤T:=by
    intro p hp
    have hm:=Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    omega
  have hsq:=partner_large_prime_square_budget P T hb
  have hsum:=partner_reciprocal_sum_bound P T (fun p h=>by obtain ⟨h1,h2⟩:=hb p h;omega)
  have hw:(8:ℝ)*(2*(T.sqrt:ℝ)+1)≤H:=by exact_mod_cast hwide
  obtain ⟨i,hi,hs⟩:=partner_factor_budget_exists H 210 (210*v+1) P hH (by decide) hp hsq (by linarith)
  refine ⟨i,hi,?_⟩
  have he:210*v+1+210*i=210*(v+i)+1:=by ring
  rw [he] at hs
  have hset:(210*(v+i)+1).primeFactors⊆P.filter (fun p=>p∣210*(v+i)+1):=by
    intro p hmem
    have hpr:=Nat.prime_of_mem_primeFactors hmem
    have hd:=Nat.dvd_of_mem_primeFactors hmem
    have hhi: p≤T:=(Nat.le_of_mem_primeFactors hmem).trans (hT i hi)
    have hlo:9≤p:=by
      by_contra! hn
      have hp2:=hpr.two_le
      interval_cases p <;> norm_num at hpr <;> norm_num at hd <;> omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo,hhi⟩,hpr⟩,hd⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hset (fun _ _ _=>by positivity)).trans hs
#print axioms rough_partner_supply
end Erdos287
