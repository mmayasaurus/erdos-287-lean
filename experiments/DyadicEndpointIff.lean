import ProtectedDyadicCompletion
open scoped BigOperators
namespace Erdos287

/-- Exact endpoint criterion: on intervals wider than half their
upper endpoint, full dyadic integrality is compatible with gaps
at most two if and only if the endpoints are not forced omitted
by the two highest binary layers. -/
theorem dyadic_endpoint_iff (a M:ℕ) (ha:0<a) (hwide:2*a<M)
    (he:2≤Nat.log 2 M) :
    (∃ A⊆Finset.Icc a M,gapSafe A a M ∧ 2^Nat.log 2 M∣∑ n∈A,Nat.lcmUpto M/n) ↔
    (2^Nat.log 2 M∉({a,M}:Finset ℕ)) ∧
    ((a≤2^(Nat.log 2 M-1) ∧ 2^(Nat.log 2 M-1)≤M ↔
      a≤3*2^(Nat.log 2 M-1) ∧ 3*2^(Nat.log 2 M-1)≤M) ∨
      Disjoint ({a,M}:Finset ℕ) {2^(Nat.log 2 M-1),3*2^(Nat.log 2 M-1)}) := by
  classical
  constructor
  · rintro ⟨A,hA,hg,hdiv⟩
    have hb:∀ n∈A,0<n ∧ n≤M:=fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp (hA hn)).1,(Finset.mem_Icc.mp (hA hn)).2⟩
    have h2:2∣∑ n∈A,Nat.lcmUpto M/n:=dvd_trans (dvd_pow_self _ (by omega)) hdiv
    have hnot:=top_dyadic_carrier_omitted A M (by omega) hb (Nat.dvd_iff_mod_eq_zero.mp h2)
    refine ⟨?_,?_⟩
    · intro hn
      simp at hn
      exact hnot (hn.elim (fun h=>h.symm ▸ hg.1) (fun h=>h.symm ▸ hg.2.1))
    · let Q:=2^(Nat.log 2 M-1)
      have hpair:Q∈A↔3*Q∈A:=second_dyadic_layer_pair A M he hb hdiv
      by_cases h:(a≤Q ∧ Q≤M ↔ a≤3*Q ∧ 3*Q≤M)
      · exact Or.inl h
      · right
        apply Finset.disjoint_left.mpr
        intro n hn hq
        have hnA:n∈A:=by simp at hn;rcases hn with rfl|rfl;exact hg.1;exact hg.2.1
        simp at hq
        rcases hq with rfl|rfl
        · exact h ⟨fun _=>Finset.mem_Icc.mp (hA (hpair.mp hnA)),fun _=>Finset.mem_Icc.mp (hA hnA)⟩
        · exact h ⟨fun _=>Finset.mem_Icc.mp (hA hnA),fun _=>Finset.mem_Icc.mp (hA (hpair.mpr hnA))⟩
  · rintro ⟨hTop,hSecond⟩
    obtain ⟨R,hR,hcard,hRZ,hS⟩:=protected_dyadic_completion a M ha hwide he hTop hSecond
    dsimp only at hS
    obtain ⟨hsub,hgap,han,hMn,hdiv⟩:=hS
    have hna:a∉R:=fun h=>Finset.disjoint_left.mp hRZ h (by simp)
    have hnM:M∉R:=fun h=>Finset.disjoint_left.mp hRZ h (by simp)
    exact ⟨_,hsub,⟨han hna,hMn hnM,hgap⟩,hdiv⟩
#print axioms dyadic_endpoint_iff
end Erdos287
