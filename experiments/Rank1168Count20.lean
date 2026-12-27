import Rank1168CountBounds
open scoped BigOperators
namespace Erdos287
open GreedyPrefixPack
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem rank1168_count20_exclude (x:Fin 20→ℕ) (hx:pack rank1168U 20 x)
    (hm:∑ j,rank1168Weight (x j)=rank1168Target):False:=by
  let g:Fin 20→ℕ:=fun j=>rank1168UnconstrainedLo j.val
  have hdom:=rank1168_front_bound 20 x hx
  have hupper:=rank1168_back_bound 20 x hx
  have hcert:∀ j:Fin 20,∀ d∈rank1168U,g j≤d→d≤rank1168Back (19-j.val)→
    (548545237617902:ℤ)∣rank1168Weight d-rank1168Weight (g j):=by
      intro j
      fin_cases j <;> decide +kernel
  have hsum:(548545237617902:ℤ)∣∑ j:Fin 20,(rank1168Weight (x j)-rank1168Weight (g j)):=
    Finset.dvd_sum (fun j _=>hcert j (x j) (hx.1 j) (hdom j) (hupper j))
  rw [Finset.sum_sub_distrib,hm] at hsum
  have hbad:¬(548545237617902:ℤ)∣rank1168Target-(∑ j:Fin 20,rank1168Weight (g j)):=by decide +kernel
  exact hbad hsum
#print axioms rank1168_count20_exclude
end Erdos287

