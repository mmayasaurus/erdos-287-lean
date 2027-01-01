import ChenGridFiberFactor
import XingEqualMassLogRow
open scoped BigOperators
namespace Erdos287
open Classical
noncomputable section
/-- If a prime-power row has logarithmically bounded height,
the exact-target multiplicity decomposes into that row and its
complement, with no need to assume an injective subset-sum map.
This adapts Chen's entropy factorization to exact equality and
the signed row theorem. -/
theorem xing_log_row_fiber_factor (U V:Finset ℕ) (M p e H:ℕ)
    (hp:p.Prime) (he:0<e) (hd:Disjoint U V)
    (hU:∀ n∈U,0<n∧n≤M∧p^e∣n)
    (hV:∀ n∈V,0<n∧n≤M∧¬p^e∣n)
    (hH:M/p^e≤H) (hH0:0<H) (hl:7*(H:ℝ)<Real.log (p:ℝ))
    (x y:ℚ) (hx:(reciprocalMassFiber U (fun n=>(1:ℚ)/n) x).Nonempty)
    (hy:(reciprocalMassFiber V (fun n=>(1:ℚ)/n) y).Nonempty):
    (reciprocalMassFiber (U∪V) (fun n=>(1:ℚ)/n) (x+y)).card=
      (reciprocalMassFiber U (fun n=>(1:ℚ)/n) x).card*
      (reciprocalMassFiber V (fun n=>(1:ℚ)/n) y).card := by
  apply reciprocal_mass_fiber_factor U V _ x y hd _ hx hy
  intro A hA B hB C hC D hD hsum
  let S:=U∪V
  have hS:∀ n∈S,0<n∧n≤M:=by
    intro n hn
    rcases Finset.mem_union.mp hn with hn|hn
    · exact ⟨(hU n hn).1,(hU n hn).2.1⟩
    · exact ⟨(hV n hn).1,(hV n hn).2.1⟩
  have hi:¬p^e∣1:=by
    intro h
    have h1:=Nat.dvd_one.mp h
    have h2:2≤p^e:=hp.two_le.trans (by simpa using Nat.pow_le_pow_right hp.pos (show 1≤e by omega))
    omega
  have hg:((∑ n∈A∪C,(1:ℚ)/n)-(∑ n∈B∪D,(1:ℚ)/n)).den∣1:=by
    rw [Finset.sum_union (hd.mono hA hC),Finset.sum_union (hd.mono hB hD),hsum,sub_self]
    decide
  have hom:=xing_equal_mass_log_row (A∪C) (B∪D) S M 1 p e H hp he
    (Finset.union_subset_union hA hC) (Finset.union_subset_union hB hD) hS hi hH hH0 hl hg
  have hsplit (X Y:Finset ℕ) (hX:X⊆U) (hY:Y⊆V):
      (X∪Y)∩(S.filter (fun n=>p^e∣n))=X:=by
    ext n
    constructor
    · intro hn
      obtain ⟨hxy,hf⟩:=Finset.mem_inter.mp hn
      exact (Finset.mem_union.mp hxy).resolve_right (fun h=> (hV n (hY h)).2.2 (Finset.mem_filter.mp hf).2)
    · intro hn
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hn,Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (hX hn),(hU n (hX hn)).2.2⟩⟩
  rwa [hsplit A C hA hC,hsplit B D hB hD] at hom
#print axioms xing_log_row_fiber_factor
end
end Erdos287
