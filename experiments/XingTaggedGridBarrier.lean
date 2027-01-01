import XingOddLCMExact
import XingTaggedNeighborProtection
open scoped BigOperators
namespace Erdos287

/-- The full grid's tag-prime component is necessarily inherited
by every weight in a tagged pool. A tag-coprime carrier cannot cancel
any of these prime-power factors. -/
theorem xing_tag_grid_weight_dvd (Q G n:ℕ) (hg:G∣Q) (hn:n∣Q)
    (hc:n.Coprime G) : G∣Q/n := by
  have hh:G∣(Q/n)*n:=by rw [Nat.div_mul_cancel hn];exact hg
  exact hc.symm.dvd_of_dvd_mul_right hh

theorem xing_tag_grid_sum_dvd (Q G:ℕ) (S:Finset ℕ) (hG:G∣Q)
    (hS:∀ n∈S,n∣Q∧n.Coprime G):G∣∑ n∈S,Q/n :=
  Finset.dvd_sum (fun n hn=>xing_tag_grid_weight_dvd Q G n hG (hS n hn).1 (hS n hn).2)

/-- If the target violates the inherited factor, it is impossible
for every subset, even without the gap constraint. -/
theorem xing_tag_grid_target_impossible (Q G r:ℕ) (S:Finset ℕ) (hG:G∣Q)
    (hS:∀ n∈S,n∣Q∧n.Coprime G) (hr:¬G∣r):
    ∀ T⊆S,∑ n∈T,Q/n≠r := by
  intro T hT he
  have hd:=xing_tag_grid_sum_dvd Q G T hG (fun n hn=>hS n (hT hn))
  exact hr (by rwa [he] at hd)

/-- The quotient weights after stripping an inherited factor coincide
exactly with the weights for the reduced grid. -/
theorem xing_tag_grid_reduced_weight (Q G n:ℕ) (hG:0<G) (hn0:0<n)
    (hg:G∣Q) (hn:n∣Q) (hc:n.Coprime G):Q/n=G*((Q/G)/n) := by
  have hq:G*(Q/G)=Q:=by rw [mul_comm,Nat.div_mul_cancel hg]
  have hnd:n∣Q/G:=hc.dvd_of_dvd_mul_left (by rw [hq];exact hn)
  apply Nat.eq_of_mul_eq_mul_right hn0
  rw [Nat.div_mul_cancel hn,mul_assoc,Nat.div_mul_cancel hnd,hq]

#print axioms xing_tag_grid_weight_dvd
#print axioms xing_tag_grid_sum_dvd
#print axioms xing_tag_grid_target_impossible
#print axioms xing_tag_grid_reduced_weight
end Erdos287
