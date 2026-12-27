import RankBudgetMenuTransfer
open scoped BigOperators
namespace Erdos287
open GreedyPrefixPack

/-- A local minimum-site certificate for each successive rank.
An infeasible row may use a sentinel above all allowed sites:
its local inequality is then vacuous. -/
theorem rank_lower_certificate (U:Finset ℕ) (h:ℕ) (x:Fin h→ℕ)
    (hx:pack U h x) (lo:ℕ→ℕ) (r d:ℕ)
    (hr:r<h) (hd:x ⟨r,hr⟩=d)
    (hfirst:∀ y∈U,(r=0→y=d)→lo 0≤y)
    (hstep:∀ j<h,0<j→∀ y∈U,lo (j-1)+2≤y→(j=r→y=d)→lo j≤y) :
    ∀ j:Fin h,lo j.val≤x j := by
  intro j
  have hh:∀ k (hk:k<h),lo k≤x ⟨k,hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      apply hfirst _ (hx.1 _)
      intro he
      have heq:(⟨0,hk⟩:Fin h)=⟨r,hr⟩:=Fin.ext he.symm
      simpa [heq] using hd
    | succ k ih =>
      intro hk
      have hk':k<h:=by omega
      apply hstep (k+1) hk (by omega) _ (hx.1 _)
      · have hh:=hx.2 ⟨k,hk'⟩ ⟨k+1,hk⟩ (by exact Nat.lt_succ_self _)
        have hprev:=ih hk'
        simp only [Nat.add_sub_cancel] 
        omega
      · intro he
        have heq:(⟨k+1,hk⟩:Fin h)=⟨r,hr⟩:=Fin.ext he
        simpa [heq] using hd
  exact hh j.val j.isLt
#print axioms rank_lower_certificate
end Erdos287
