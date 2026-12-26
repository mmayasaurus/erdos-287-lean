import PrimeOffsetDigitSweep
import LowerPrimeDigitPool
open scoped BigOperators
namespace Erdos287

/-- Once the first two p-adic digits are clear, all remaining
digits can be cleared by deleting at most one interior multiple
of p from each lower layer. No endpoint is deleted. -/
theorem prime_lower_layer_repair (a M p:ℕ) (hp:p.Prime) (ha:0<a)
    (hwide:2*a<M) (he:2≤Nat.log p M) (A:Finset ℕ)
    (hA:∀ n, a<n→n<M→p∣n→n.factorization p+2≤Nat.log p M→n∈A)
    (hN:p^2∣∑ n∈A,Nat.lcmUpto M/n) :
    ∃ S⊆A,S.card≤Nat.log p M-2 ∧
      (∀ n∈S,a<n ∧ n<M ∧ p∣n) ∧
      p^Nat.log p M∣∑ n∈A\S,Nat.lcmUpto M/n := by
  classical
  let e:=Nat.log p M
  let N:ℤ:=((∑ n∈A,Nat.lcmUpto M/n:ℕ):ℤ)
  let w:=fun n:ℕ=>((Nat.lcmUpto M/n:ℕ):ℤ)
  let R:=fun k:ℕ=>(Finset.Icc (a+1) (M-1)).filter (fun n=>n.factorization p=e-(k+2))
  have hR (k:ℕ) (hk:k<e-2) (n:ℕ) (hn:n∈R k) : a<n ∧ n<M ∧ p∣n ∧ n∈A := by
    obtain ⟨hI,hv⟩:=Finset.mem_filter.mp hn
    obtain ⟨hl,hu⟩:=Finset.mem_Icc.mp hI
    have hn0:0<n:=by omega
    have hpd:p∣n:=(hp.dvd_iff_one_le_factorization hn0.ne').mpr (by omega)
    exact ⟨by omega,by omega,hpd,hA n (by omega) (by omega) hpd (by omega)⟩
  have hd:∀ i<e-2,∀ j<e-2,i≠j→Disjoint (R i) (R j):=by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro n hn hm
    have h1: n.factorization p=e-(i+2):=(Finset.mem_filter.mp hn).2
    have h2: n.factorization p=e-(j+2):=(Finset.mem_filter.mp hm).2
    omega
  have hcov:∀ k<e-2,∀ r:ℤ,0<r → r<(p:ℤ) → ∃ n∈R k,∃ y:ℤ,
      w n=(p:ℤ)^(2+k)*y ∧ y%p=r:=by
    intro k hk r hr0 hr
    obtain ⟨n,hl,hm,c,hc,hcop,hn,y,hy,hyres⟩:=lower_prime_digit_pool a M p (e-(k+2)) hp hwide (by omega) r hr0 hr
    have hfac:n.factorization p=e-(k+2):=by
      rw [hn,Nat.factorization_mul (pow_pos hp.pos _).ne' hc.ne',Finsupp.add_apply]
      rw [Nat.Prime.factorization_pow hp]
      have hz:c.factorization p=0:=Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop.symm)
      simp [hz]
    have heq:e-(e-(k+2))=2+k:=by omega
    exact ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,hfac⟩,
      y,by simpa [w,e,heq] using hy,hyres⟩
  have hN':(p:ℤ)^2∣N:=by dsimp [N];exact_mod_cast hN
  obtain ⟨S,hS,hcard,_,hdiv⟩:=prime_offset_digit_sweep p 2 (e-2) hp.pos w N R ∅ hN'
    (by simp) hd hcov
  have hSA:S⊆A:=by
    intro n hn
    obtain ⟨k,hk,hnR⟩:=Finset.mem_biUnion.mp (hS hn)
    exact (hR k (Finset.mem_range.mp hk) n hnR).2.2.2
  refine ⟨S,hSA,hcard,?_,?_⟩
  · intro n hn
    obtain ⟨k,hk,hnR⟩:=Finset.mem_biUnion.mp (hS hn)
    obtain ⟨hl,hu,hp,_⟩:=hR k (Finset.mem_range.mp hk) n hnR
    exact ⟨hl,hu,hp⟩
  · have hh:=Finset.sum_sdiff (f:=w) hSA
    have hsum:∑ n∈A\S,w n=N-∑ n∈S,w n:=by
      have heq:∑ n∈A,w n=N:=by change (∑ n∈A,((Nat.lcmUpto M/n:ℕ):ℤ))=_;rw [←Nat.cast_sum]
      rw [heq] at hh
      linarith
    rw [←hsum,show 2+(e-2)=e by omega] at hdiv
    change (p:ℤ)^e∣∑ n∈A\S,((Nat.lcmUpto M/n:ℕ):ℤ) at hdiv
    rw [←Nat.cast_sum] at hdiv
    exact_mod_cast hdiv
#print axioms prime_lower_layer_repair
end Erdos287
