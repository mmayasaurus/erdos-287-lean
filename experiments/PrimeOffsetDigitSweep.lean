import PrimeDigitCorrection
open scoped BigOperators
namespace Erdos287

/-- A generic finite digit sweep with protected disjoint layers.
A single representative of each possible nonzero normalized
digit is enough. At most one removal occurs per layer. -/
theorem prime_offset_digit_sweep (p s e:ℕ) (hp:0<p) (w:ℕ→ℤ) (N:ℤ)
    (R:ℕ→Finset ℕ) (Z:Finset ℕ)
    (hN:(p:ℤ)^s∣N)
    (hR:∀ k<e,∀ n∈R k,n∉Z)
    (hd:∀ i<e,∀ j<e,i≠j→Disjoint (R i) (R j))
    (hc:∀ k<e,∀ r:ℤ,0<r → r < (p:ℤ) →∃ n∈R k,∃ y:ℤ,
      w n=(p:ℤ)^(s+k)*y ∧ y%p=r) :
    ∃ S⊆(Finset.range e).biUnion R,S.card≤e ∧ Disjoint S Z ∧
      (p:ℤ)^(s+e)∣N-∑ n∈S,w n := by
  classical
  induction e with
  | zero=>exact ⟨∅,by simp,by simp,by simp,by simpa using hN⟩
  | succ e ih=>
    obtain ⟨S,hS,hcard,hSZ,hdiv⟩:=ih (fun k hk=>hR k (by omega))
      (fun i hi j hj hne=>hd i (by omega) j (by omega) hne)
      (fun k hk=>hc k (by omega))
    have hS':S⊆(Finset.range (e+1)).biUnion R:=by
      intro n hn
      obtain ⟨k,hk,hr⟩:=Finset.mem_biUnion.mp (hS hn)
      exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (by have :=Finset.mem_range.mp hk;omega),hr⟩
    obtain ⟨x,hx⟩:=hdiv
    let r:=x%p
    have hpp:(0:ℤ)<p:=by exact_mod_cast hp
    have hr0:0≤r:=Int.emod_nonneg _ hpp.ne'
    have hr:r<p:=Int.emod_lt_of_pos _ hpp
    by_cases hz:r=0
    · have hxd:(p:ℤ)∣x:=Int.dvd_iff_emod_eq_zero.mpr hz
      refine ⟨S,hS',by omega,hSZ,?_⟩
      obtain ⟨y,hy⟩:=hxd
      use y
      rw [hx,hy,show s+(e+1)=s+e+1 by omega,pow_succ]
      ring
    · obtain ⟨n,hn,y,hy,hym⟩:=hc e (by omega) r (by omega) hr
      have hnS:n∉S:=by
        intro hnS
        obtain ⟨k,hk,hkn⟩:=Finset.mem_biUnion.mp (hS hnS)
        have hk':k<e:=Finset.mem_range.mp hk
        exact Finset.disjoint_left.mp (hd e (by omega) k (by omega) (by omega)) hn hkn
      refine ⟨insert n S,?_,by rw [Finset.card_insert_of_notMem hnS];omega,?_,?_⟩
      · intro m hm
        rcases Finset.mem_insert.mp hm with rfl|hm
        · exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_range.mpr (by omega),hn⟩
        · exact hS' hm
      · apply Finset.disjoint_left.mpr
        intro m hm hmZ
        rcases Finset.mem_insert.mp hm with rfl|hm
        · exact hR e (by omega) _ hn hmZ
        · exact Finset.disjoint_left.mp hSZ hm hmZ
      · have hmod:(p:ℤ)∣x-y:=by
          apply Int.modEq_iff_dvd.mp
          symm
          exact hym.symm
        have hh:=clear_next_prime_digit p (s+e) (N-∑ n∈S,w n) (w n) x y hx hy hmod
        rw [Finset.sum_insert hnS,show s+(e+1)=s+e+1 by omega]
        convert hh using 1 <;> ring
#print axioms prime_offset_digit_sweep
end Erdos287
