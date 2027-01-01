import XingParityWallPoleBarrier
namespace Erdos287

/-- A prime between M/3 and M/2 must be absent from the naive parity
baseline unless it is explicitly pinned. In that case its selected
double is a unique pole. -/
theorem xing_unpinned_prime_absent (a M p:ℕ) (F:Finset ℕ)
    (hpOdd:Odd p) (hlo:a<p) (hhi:p<M)
    (hl:p-1∉F) (hr:p+1∉F):
    p∉xingParityBaseline a M F := by
  intro hp
  have hpar:=Nat.odd_iff.mp hpOdd
  rcases Finset.mem_union.mp hp with he|ho
  · have :=(Finset.mem_filter.mp he).2.1
    omega
  · have hh: p-1∈F∨p+1∈F∨p=a∨p=M:=(Finset.mem_filter.mp ho).2.2
    rcases hh with h|h|h|h
    · exact hl h
    · exact hr h
    · omega
    · omega

/-- The sparse dyadic-wall construction must additionally remove or
repair ordinary-prime doubles; fixing only the top powers of two
cannot ensure the exact-grid residual. -/
theorem xing_dyadic_wall_double_barrier (a M Y D p:ℕ)
    (ha:0<a) (hY0:0<Y) (hY:Y≤M) (hp:p.Prime) (hp3:3≤p) (hpY:Y<p)
    (ha':a<p) (hhi:2*p≤M) (hbound:M<3*p)
    (hD:0<D) (h2:¬D∣2*p) (hl:¬D∣p-1) (hr:¬D∣p+1):
    let F:Finset ℕ:=(Finset.Icc 1 M).filter fun n=>D∣n
    ¬Nat.lcmUpto M/xingOddLCM Y∣∑ n∈xingParityBaseline a M F,Nat.lcmUpto M/n := by
  dsimp
  let F:Finset ℕ:=(Finset.Icc 1 M).filter fun n=>D∣n
  have hn:∀ n,¬D∣n→n∉F:=fun n h hn=>h (Finset.mem_filter.mp hn).2
  have ho:Odd p:=by
    rcases hp.eq_two_or_odd with h|h
    · omega
    · exact Nat.odd_iff.mpr h
  exact xing_parity_wall_unique_pole a M Y p F ha hY0 hY hp hp3 hpY (by omega) hhi hbound
    (hn _ h2) (xing_unpinned_prime_absent a M p F ho ha' (by omega) (hn _ hl) (hn _ hr))

#print axioms xing_unpinned_prime_absent
#print axioms xing_dyadic_wall_double_barrier
end Erdos287
