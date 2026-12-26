import ActualDyadicGapRepair
open scoped BigOperators
namespace Erdos287

/-- With odd endpoints, all wide intervals admit a gap-two
mask clearing the *entire* dyadic denominator. This obstruction
to a binary-only proof is unconditional, at all scales. -/
theorem dyadic_repair_odd_endpoints (a M:ℕ) (ha:0<a) (hwide:2*a<M)
    (he:2≤Nat.log 2 M) (hao:a%2=1) (hMo:M%2=1) :
    ∃ S⊆Finset.Icc a M,gapSafe S a M ∧ 2^Nat.log 2 M∣∑ n∈S,Nat.lcmUpto M/n := by
  obtain ⟨R,hR,hcard,Sdata⟩:=dyadic_completion_actual a M ha hwide he
  dsimp only at Sdata
  obtain ⟨hsub,hgap,han,hMn,hdiv⟩:=Sdata
  have hna:a∉R:=by
    intro h
    have heven: a%2=0:=(Finset.mem_filter.mp (hR h)).2
    omega
  have hnM:M∉R:=by
    intro h
    have heven:M%2=0:=(Finset.mem_filter.mp (hR h)).2
    omega
  exact ⟨_,hsub,⟨han hna,hMn hnM,hgap⟩,hdiv⟩
#print axioms dyadic_repair_odd_endpoints
end Erdos287
