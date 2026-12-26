import HighCoreResidueReduction
open scoped BigOperators
namespace Erdos287

def highRow (I:Finset ℕ) (Q:ℕ→ℕ) (p:ℕ):Finset ℕ:=I.filter (fun n=>Q p∣n)

/-- If row powers have product greater than M, each positive
site in the interval belongs to at most one watched row. -/
theorem high_rows_pairwise_disjoint (I P:Finset ℕ) (Q:ℕ→ℕ) (M:ℕ)
    (hI:∀ n∈I,0<n ∧ n≤M)
    (hQ:∀ p∈P,∀ q∈P,p≠q→(Q p).Coprime (Q q) ∧ M<Q p*Q q) :
    (P:Set ℕ).PairwiseDisjoint (highRow I Q) := by
  classical
  intro p hp q hq hne
  apply Finset.disjoint_left.mpr
  intro n hn hm
  have hnI: n∈I:=(Finset.mem_filter.mp hn).1
  have hnp:Q p∣n:=(Finset.mem_filter.mp hn).2
  have hnq:Q q∣n:=(Finset.mem_filter.mp hm).2
  have hd:Q p*Q q∣n:=(hQ p hp q hq hne).1.mul_dvd_of_dvd_of_dvd hnp hnq
  exact (not_le_of_gt (hQ p hp q hq hne).2) ((Nat.le_of_dvd (hI n hnI).1 hd).trans (hI n hnI).2)

theorem high_prime_rows_disjoint (I P:Finset ℕ) (h:ℕ→ℕ) (M K:ℕ)
    (hI:∀ n∈I,0<n ∧ n≤M)
    (hp:∀ p∈P,p.Prime ∧ M≤K*p^h p) (hM:K*K<M) :
    (P:Set ℕ).PairwiseDisjoint (highRow I (fun p=>p^h p)) := by
  apply high_rows_pairwise_disjoint I P _ M hI
  intro p hp' q hq' hne
  refine ⟨((Nat.coprime_primes (hp p hp').1 (hp q hq').1).mpr hne).pow_left _ |>.pow_right _,?_⟩
  have h1:=Nat.mul_le_mul (hp p hp').2 (hp q hq').2
  by_contra! hbad
  have h2:=Nat.mul_le_mul_right (K*K) hbad
  have h3:=Nat.mul_lt_mul_of_pos_right hM (show 0<M by omega)
  nlinarith

/-- A weight outside its high prime row is zero at that row's
retained precision. -/
theorem off_high_row_weight_dvd (M p j n:ℕ) (hp:p.Prime) (hj:1≤j)
    (hje:j≤Nat.log p M) (hn:0<n ∧ n≤M) (hnd:¬p^j∣n) :
    p^(Nat.log p M-j+1)∣Nat.lcmUpto M/n := by
  let D:=Nat.lcmUpto M
  have hd:n∣D:=Finset.dvd_lcm (Finset.mem_Icc.mpr hn)
  have hD:0<D/n:=Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hd) hn.1
  have hv:=actual_prime_weight_factorization M p n hp hn
  change (D/n).factorization p+n.factorization p=Nat.log p M at hv
  have hv':n.factorization p<j:=by
    by_contra! hbad
    exact hnd ((hp.pow_dvd_iff_le_factorization hn.1.ne').mpr hbad)
  exact (hp.pow_dvd_iff_le_factorization hD.ne').mpr (by omega)
#print axioms high_rows_pairwise_disjoint
#print axioms high_prime_rows_disjoint
#print axioms off_high_row_weight_dvd
end Erdos287
