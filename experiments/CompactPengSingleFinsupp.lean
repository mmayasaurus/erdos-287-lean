import CompactPengSingleFiniteSum
import CompactPengZeroFinsupp
namespace Erdos287.CompactPole
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 1000000
def compactSingleFinsupp (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ) (W:ℕ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0) (i:Fin (n+2)):(Fin (n+2)→ℕ)→₀ℝ:=
  (compactZeroFinsupp n u h δ N W hh hcap hN he).filter (fun d=>d i=1)
theorem compact_single_finsupp_shape (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ) (W:ℕ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N) (he:∀ t≥1,u t=0) (i:Fin (n+2))
    (d:Fin (n+2)→ℕ) (hd:d∈(compactSingleFinsupp n u h δ N W hh hcap hN he i).support):
    (∀ j,0<d j)∧(∀ j,(d j).Coprime W)∧(∀ j,Squarefree (d j))∧
      compactJointRealCoefficient n u h δ N d≠0 ∧ d i=1 ∧
      compactSingleFinsupp n u h δ N W hh hcap hN he i d=compactJointRealCoefficient n u h δ N d:=by
  unfold compactSingleFinsupp at hd
  rw [Finsupp.support_filter,Finset.mem_filter] at hd
  obtain ⟨h0,hc,hS,hn,hEq⟩:=compact_zero_finsupp_shape n u h δ N W hh hcap hN he d hd.1
  refine ⟨h0,hc,hS,hn,hd.2,?_⟩
  unfold compactSingleFinsupp
  rw [Finsupp.filter_apply,if_pos hd.2,hEq]
theorem compact_single_finsupp_mass (n:ℕ) (u:ℝ→ℝ) (h δ N:ℝ) (W:ℕ)
    (hh:0<h) (hcap:(n+2:ℝ)*h≤1) (hN:1<N)
    (hu:Antitone u) (h0:∀ x,0≤u x) (h1:∀ x,u x≤1)
    (hs:∀ x≤0,u x=1) (he:∀ x≥1,u x=0) (hc:Continuous u) (hδ:δ≤1/1000) (i:Fin (n+2)):
    let lam:=compactSingleFinsupp n u h δ N W hh hcap hN he i
    (∑ d∈lam.support,|lam d|)≤N^(1/1000:ℝ)*(1+Real.log N)^(n+1):=by
  let z:=compactZeroFinsupp n u h δ N W hh hcap hN he
  let lam:=compactSingleFinsupp n u h δ N W hh hcap hN he i
  have H:=compact_zero_finsupp_mass n u h δ N W hh hcap hN hu h0 h1 hs he hc hδ
  change (∑ d∈lam.support,|lam d|)≤_
  apply le_trans _ H
  unfold lam compactSingleFinsupp
  rw [Finsupp.support_filter]
  calc
    _=∑ d∈z.support.filter (fun d=>d i=1),|z d|:=by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finsupp.filter_apply,if_pos (Finset.mem_filter.mp hd).2]
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun d _ _=>abs_nonneg _)
#print axioms compact_single_finsupp_shape
#print axioms compact_single_finsupp_mass
end
end Erdos287.CompactPole
