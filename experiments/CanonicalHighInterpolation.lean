import UniformHighPath
open scoped BigOperators
namespace Erdos287

/-- Canonical high modulus rows for LCM(M)/LCM(X). The lower
precision at each prime is removed as one block of p-adic digits. -/
def canonicalHighPrimes (M X:ℕ) : Finset ℕ :=
  (Finset.Icc 2 M).filter (fun p=>p.Prime ∧ Nat.log p X<Nat.log p M)

def canonicalHighDepth (M X p:ℕ) := Nat.log p M-Nat.log p X

/-- For a cutoff at or above M^(11/20), and above sqrt(M), the
classification is automatic. Hence all high-congruence-passing
masks admit small-error interpolation at sufficiently large scales. -/
theorem canonical_high_interpolation (Q:ℕ) (hQ:0<Q) :
    ∃ B0:ℕ,∀ M X:ℕ,0<M→0<X→B0≤Nat.log 2 M→M≤X*X→M^11≤X^20→
      ∀ (A A':Finset ℕ) (a:ℕ) (z:ℚ),
      gapSafe A a M→gapSafe A' a M→A⊆Finset.Icc a M→A'⊆Finset.Icc a M→0<a→
      (∀ p∈canonicalHighPrimes M X,
        (∑ n∈A',Nat.lcmUpto M/n)≡(∑ n∈A,Nat.lcmUpto M/n) [MOD p^(canonicalHighDepth M X p)])→
      (∑ n∈A,(1:ℚ)/n)≤z→z≤(∑ n∈A',(1:ℚ)/n)→
      ∃ V⊆Finset.Icc a M,gapSafe V a M ∧
        (∀ p∈canonicalHighPrimes M X,
          (∑ n∈V,Nat.lcmUpto M/n)≡(∑ n∈A,Nat.lcmUpto M/n) [MOD p^(canonicalHighDepth M X p)]) ∧
        |(∑ n∈V,(1:ℚ)/n)-z|≤((4*M+Q:ℕ):ℚ)/(Q*a) := by
  classical
  obtain ⟨B0,h⟩ := uniform_high_path Q hQ
  refine ⟨B0,?_⟩
  intro M X hM hX hb hsq hpow A A' a z hA hA' hAI hA'I ha hpass hlo hhi
  let R:=canonicalHighPrimes M X
  let e:=fun p=>Nat.log p M
  let k:=canonicalHighDepth M X
  let B:=Nat.log 2 M
  let T:=R.filter (fun p=>Nat.log p X=0 ∧ 2^(B/(48*Q+2))≤M/p)
  let S:=R.filter (fun p=>Nat.log p X=0 ∧ M/p<2^(B/(48*Q+2)))
  let P:=R.filter (fun p=>0<Nat.log p X)
  have hpdata : ∀ p∈R,p.Prime ∧ p≤M ∧ Nat.log p X<Nat.log p M := by
    intro p hp
    exact ⟨(Finset.mem_filter.mp hp).2.1,(Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2,(Finset.mem_filter.mp hp).2.2⟩
  have hekp : ∀ p∈R,e p-k p+1=Nat.log p X+1 := by
    intro p hp
    have hh := (hpdata p hp).2.2
    dsimp [e,k,canonicalHighDepth]
    omega
  have hcarrier : ∀ p∈R,X<p^(e p-k p+1) ∧ p^(e p-k p+1)≤M := by
    intro p hp
    have hd:=hpdata p hp
    rw [hekp p hp]
    exact ⟨Nat.lt_pow_succ_log_self hd.1.one_lt X,Nat.pow_le_of_le_log hM.ne' (by omega)⟩
  have high : ∀ p∈R,M<(p^(e p-k p+1))*(p^(e p-k p+1)) := by
    intro p hp
    have h1 := (hcarrier p hp).1
    nlinarith
  have hord : ∀ p∈R,Nat.log p X=0→M<p*p ∧ k p=1 := by
    intro p hp hz
    have h1:=high p hp
    rw [hekp p hp,hz,zero_add,pow_one] at h1
    have h2 := Nat.log_eq_one_iff'.mpr ⟨(hpdata p hp).2.1,h1⟩
    exact ⟨h1,by simp [k,canonicalHighDepth,h2,hz]⟩
  apply h M B hM rfl hb A A' a R T S P e k z _ _ _ _ _ hA hA' hAI hA'I ha hpass hlo hhi
  · ext p
    simp only [T,S,P,Finset.mem_union,Finset.mem_filter]
    constructor
    · intro hp
      by_cases he:Nat.log p X=0
      · by_cases hh:2^(B/(48*Q+2))≤M/p
        · exact Or.inl (Or.inl ⟨hp,he,hh⟩)
        · exact Or.inl (Or.inr ⟨hp,he,lt_of_not_ge hh⟩)
      · exact Or.inr ⟨hp,Nat.pos_of_ne_zero he⟩
    · rintro ((h|h)|h) <;> exact h.1
  · intro p hp
    have hd:=hpdata p hp
    refine ⟨hd.1,?_,?_,Nat.factorization_lcmUpto M hd.1,high p hp⟩
    · dsimp [k,canonicalHighDepth]; omega
    · dsimp [k,e,canonicalHighDepth]; omega
  · intro p hp
    obtain ⟨hp,hz,hheight⟩ := Finset.mem_filter.mp hp
    exact ⟨(hpdata p hp).1,(hpdata p hp).2.1,(hord p hp hz).1,hheight,(hord p hp hz).2⟩
  · intro p hp
    obtain ⟨hp,hz,hheight⟩ := Finset.mem_filter.mp hp
    exact ⟨(hpdata p hp).1,(hpdata p hp).2.1,(hord p hp hz).1,hheight,(hord p hp hz).2⟩
  · intro p hp
    obtain ⟨hp,hpos⟩ := Finset.mem_filter.mp hp
    refine ⟨by rw [hekp p hp]; omega,(hcarrier p hp).2,?_⟩
    exact hpow.trans_lt (Nat.pow_lt_pow_left (hcarrier p hp).1 (by decide))
#print axioms canonical_high_interpolation
end Erdos287
