import CompactPengActualPairCount
import CompactPengCountSymmetry
namespace Erdos287.CompactPole
noncomputable section
open Set
set_option maxHeartbeats 1000000

theorem compact_pair_count_reindex (n:ℕ) (e:Equiv.Perm (Fin (n+2))) (u:ℝ→ℝ) (h δ N:ℝ) (W L R:ℕ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0)
    (a:Fin (n+2)→ℕ) (i j:Fin (n+2)):
    compactOrdinaryPairCount (compactReindex e ℕ a) W L R i j (compactZeroFinsupp n u h δ N W hh hcap hN he)=
      compactOrdinaryPairCount a W L R (e i) (e j) (compactZeroFinsupp n u h δ N W hh hcap hN he):=by
  unfold compactOrdinaryPairCount
  apply Finset.sum_congr rfl
  intro r hr
  rw [compact_sieve_weight_reindex n e u h δ N W hh hcap hN he a r]
  rfl

/-- Any two distinct coordinates can be the two marked positions. -/
theorem compact_pair_permutation {k:ℕ} (a b i j:Fin k) (hab:a≠b) (hij:i≠j):
    ∃ e:Equiv.Perm (Fin k),e a=i∧e b=j:=by
  classical
  let f:=Equiv.swap a i
  have hf:f a=i:=Equiv.swap_apply_left _ _
  have hfb:f b≠i:=by intro H; exact hab (f.injective (hf.trans H.symm))
  let g:=Equiv.swap (f b) j
  have hgi:g i=i:=Equiv.swap_apply_of_ne_of_ne hfb.symm hij
  have hgb:g (f b)=j:=Equiv.swap_apply_left _ _
  refine ⟨f.trans g,?_,?_⟩
  · change g (f a)=i;rw [hf,hgi]
  · exact hgb
#print axioms compact_pair_count_reindex
#print axioms compact_pair_permutation
end
end Erdos287.CompactPole
