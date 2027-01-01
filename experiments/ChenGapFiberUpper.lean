import ChenSignedLogFiberFactor
import XingMonotoneReserveSupport
import IndependentGapGeometry
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- The gap-safe restriction cannot increase exact multiplicity;
after factoring the arithmetic rows, it is bounded by a product
of local fiber counts, rather than the product of all masks. -/
theorem gap_log_row_fiber_upper (U V:Finset ℕ) (a M p e H:ℕ)
    (hp:p.Prime) (he:0<e) (hd:Disjoint U V)
    (hU:∀ n∈U,0<n∧n≤M∧p^e∣n)
    (hV:∀ n∈V,0<n∧n≤M∧¬p^e∣n)
    (hH:M/p^e≤H) (hH0:0<H) (hl:7*(H:ℝ)<Real.log (p:ℝ))
    (x y:ℚ) (hx:(reciprocalMassFiber U (fun n=>(1:ℚ)/n) x).Nonempty)
    (hy:(reciprocalMassFiber V (fun n=>(1:ℚ)/n) y).Nonempty):
    ((reciprocalMassFiber (U∪V) (fun n=>(1:ℚ)/n) (x+y)).filter (fun S=>gapSafe S a M)).card≤
      (reciprocalMassFiber U (fun n=>(1:ℚ)/n) x).card*
      (reciprocalMassFiber V (fun n=>(1:ℚ)/n) y).card := by
  rw [←xing_log_row_fiber_factor U V M p e H hp he hd hU hV hH hH0 hl x y hx hy]
  exact Finset.card_filter_le _ _

/-- In an integral target, the short prime row's local fiber is
the singleton empty set. All target multiplicity lives in the
complement. This makes it possible to strip whole rows from an
exact-count computation without enumerating their subsets. -/
theorem xing_log_row_integer_fiber_remove (U V:Finset ℕ) (M p e H:ℕ)
    (hp:p.Prime) (he:0<e) (hd:Disjoint U V)
    (hU:∀ n∈U,0<n∧n≤M∧p^e∣n)
    (hV:∀ n∈V,0<n∧n≤M∧¬p^e∣n)
    (hH:M/p^e≤H) (hH0:0<H) (hl:7*(H:ℝ)<Real.log (p:ℝ)):
    reciprocalMassFiber (U∪V) (fun n=>(1:ℚ)/n) 1=
      reciprocalMassFiber V (fun n=>(1:ℚ)/n) 1 := by
  ext S
  constructor
  · intro hS
    obtain ⟨hsub,hsum⟩:=Finset.mem_filter.mp hS
    have hs:S⊆U∪V:=Finset.mem_powerset.mp hsub
    have hK:¬p^e∣1:=by
      intro h
      have h1:=Nat.dvd_one.mp h
      have h2:2≤p^e:=hp.two_le.trans (by simpa using Nat.pow_le_pow_right hp.pos (show 1≤e by omega))
      omega
    have hg:(-(∑ n∈S,(1:ℚ)/n)).den∣1:=by rw [hsum];decide
    have hsafe:∀ n∈U∪V,0<n∧n≤M:=by
      intro n hn
      rcases Finset.mem_union.mp hn with hn|hn
      · exact ⟨(hU n hn).1,(hU n hn).2.1⟩
      · exact ⟨(hV n hn).1,(hV n hn).2.1⟩
    have hno:=xing_monotone_reserve_support ∅ S (U∪V) ({p}:Finset ℕ) M 1 id (fun _=>e) (fun _=>H)
      (Finset.empty_subset _) hs (by simp) hsafe
      (fun q hq=>by
        have h:q=p:=by simpa using hq
        subst q
        exact ⟨hp,he,hK,hH,hH0,hl⟩) hg
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr ?_,hsum⟩
    intro n hn
    exact (Finset.mem_union.mp (hs hn)).resolve_left (fun hu=>hno n hn p (by simp) (hU n hu).2.2)
  · intro hS
    obtain ⟨hsub,hsum⟩:=Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hsub).trans Finset.subset_union_right),hsum⟩
#print axioms gap_log_row_fiber_upper
#print axioms xing_log_row_integer_fiber_remove
end
end Erdos287
