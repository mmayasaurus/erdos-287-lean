import EndpointLayerParity
open scoped BigOperators
namespace Erdos287

/-- The entire second-highest layer has at most two physical
carriers, precisely 2^(e−1) and three times it. -/
theorem second_dyadic_layer_carriers (M n:ℕ) (he:2≤Nat.log 2 M)
    (hn:0<n ∧ n≤M) (hv:n.factorization 2=Nat.log 2 M-1) :
    n=2^(Nat.log 2 M-1) ∨ n=3*2^(Nat.log 2 M-1) := by
  let j:=Nat.log 2 M-1
  let Q:=2^j
  have hd:Q∣n:=(Nat.prime_two.pow_dvd_iff_le_factorization hn.1.ne').mpr (by omega)
  obtain ⟨c,hc⟩:=hd
  have hQ:0<Q:=by positivity
  have hc0:0<c:=by
    by_contra! h
    have h0:c=0:=by omega
    simp [h0] at hc
    omega
  have hodd:c%2=1:=by
    by_contra! h
    have hc2:2∣c:=Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have hmore:2^(j+1)∣n:=by
      rw [hc,pow_succ]
      exact Nat.mul_dvd_mul_left Q hc2
    have hv':j+1≤n.factorization 2:=(Nat.prime_two.pow_dvd_iff_le_factorization hn.1.ne').mp hmore
    omega
  have hlt:M<2^(Nat.log 2 M+1):=Nat.lt_pow_succ_log_self (by decide) _
  have hlog:Nat.log 2 M+1=j+2:=by omega
  rw [hlog,pow_succ,pow_succ] at hlt
  have h4:c<4:=by
    by_contra! h
    have hm:=Nat.mul_le_mul_left Q h
    omega
  have hc13:c=1∨c=3:=by omega
  rcases hc13 with rfl|rfl
  · exact Or.inl (by simpa [Q,j] using hc)
  · exact Or.inr (by simpa [Q,j,Nat.mul_comm] using hc)

/-- A passing mask can retain neither or both second-layer
carriers, but not just one. If either lies outside the interval,
the other is forced absent. -/
theorem second_dyadic_layer_pair (A:Finset ℕ) (M:ℕ)
    (he:2≤Nat.log 2 M) (hA:∀ n∈A,0<n ∧ n≤M)
    (hpass:2^Nat.log 2 M∣∑ n∈A,Nat.lcmUpto M/n) :
    let Q:=2^(Nat.log 2 M-1)
    (Q∈A ↔ 3*Q∈A) := by
  classical
  dsimp only
  let j:=Nat.log 2 M-1
  let Q:=2^j
  let F:=A.filter (fun n=>n.factorization 2=j)
  have hf:F⊆{Q,3*Q}:=by
    intro n hn
    obtain ⟨h1,h2⟩:=Finset.mem_filter.mp hn
    have hh:=second_dyadic_layer_carriers M n he (hA n h1) h2
    simpa [Q,j] using hh
  have hval1:Q.factorization 2=j:=by simp [Q,Nat.Prime.factorization_pow Nat.prime_two]
  have hval3:(3*Q).factorization 2=j:=by
    have h0:Q≠0:=by positivity
    rw [Nat.factorization_mul (by decide) h0,Finsupp.add_apply,hval1]
    rw [show (Nat.factorization 3) 2=0 by decide +kernel,zero_add]
  have hQ:0<Q:=by positivity
  have hne:Q≠3*Q:=by omega
  have hEven:F.card%2=0:=second_dyadic_layer_even A M he hA hpass
  have hF1:Q∈F↔Q∈A:=by simp [F,hval1]
  have hF3:3*Q∈F↔3*Q∈A:=by simp [F,hval3]
  rw [←hF1,←hF3]
  constructor
  · intro h
    by_contra hn
    have hEq:F={Q}:=by
      ext n
      constructor
      · intro hn'
        rcases Finset.mem_insert.mp (hf hn') with hh|hh
        · simp [hh]
        · have he':n=3*Q:=Finset.mem_singleton.mp hh
          exact False.elim (hn (he' ▸ hn'))
      · intro hn'
        have he':n=Q:=Finset.mem_singleton.mp hn'
        rwa [he']
    simp [hEq] at hEven
  · intro h
    by_contra hn
    have hEq:F={3*Q}:=by
      ext n
      constructor
      · intro hn'
        rcases Finset.mem_insert.mp (hf hn') with hh|hh
        · exact False.elim (hn (hh ▸ hn'))
        · exact hh
      · intro hn'
        have he':n=3*Q:=Finset.mem_singleton.mp hn'
        rwa [he']
    simp [hEq] at hEven
#print axioms second_dyadic_layer_carriers
#print axioms second_dyadic_layer_pair
end Erdos287
