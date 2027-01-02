import CompactPengWeightSymmetry
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 1000000
theorem compact_slope_reindex {k:ℕ} (e:Equiv.Perm (Fin k)) (a:Fin k→ℕ) (W:ℕ)
    (ha:compactSlopeConditions a W):compactSlopeConditions (compactReindex e ℕ a) W:=by
  refine ⟨fun i=>ha.1 (e i),fun i p hp hd=>ha.2.1 (e i) p hp hd,?_⟩
  intro i j hij p hp hd
  exact ha.2.2 (e i) (e j) (fun h=>hij (e.injective h)) p hp hd
theorem compact_log_count_reindex (n:ℕ) (e:Equiv.Perm (Fin (n+2))) (u:ℝ→ℝ) (h δ N:ℝ) (W L R:ℕ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0) (a:Fin (n+2)→ℕ) (i:Fin (n+2)):
    compactLogPrimeCount (compactReindex e ℕ a) W L R i (compactZeroFinsupp n u h δ N W hh hcap hN he)=
      compactLogPrimeCount a W L R (e i) (compactZeroFinsupp n u h δ N W hh hcap hN he):=by
  unfold compactLogPrimeCount
  apply Finset.sum_congr rfl
  intro r hr
  rw [compact_sieve_weight_reindex n e u h δ N W hh hcap hN he a r]
  rfl
theorem compact_ordinary_count_reindex (n:ℕ) (e:Equiv.Perm (Fin (n+2))) (u:ℝ→ℝ) (h δ N:ℝ) (W L R:ℕ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0) (a:Fin (n+2)→ℕ) (i:Fin (n+2)):
    compactOrdinaryPrimeCount (compactReindex e ℕ a) W L R i (compactZeroFinsupp n u h δ N W hh hcap hN he)=
      compactOrdinaryPrimeCount a W L R (e i) (compactZeroFinsupp n u h δ N W hh hcap hN he):=by
  unfold compactOrdinaryPrimeCount
  apply Finset.sum_congr rfl
  intro r hr
  rw [compact_sieve_weight_reindex n e u h δ N W hh hcap hN he a r]
  rfl
#print axioms compact_slope_reindex
#print axioms compact_log_count_reindex
#print axioms compact_ordinary_count_reindex
end
end Erdos287.CompactPole
