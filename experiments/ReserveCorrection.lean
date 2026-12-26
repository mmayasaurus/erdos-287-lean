import ReserveGridExtension
import HighMaskMinimal
import FrozenQuantumSum
open scoped BigOperators
namespace Erdos287

/-- A complete attainable interval of safe deletion weights repairs
the exact reciprocal target, not just an approximation. -/
theorem exact_reserve_correction (A C:Finset ℕ) (a b F r u v n:ℕ) (z:ℚ)
    (hF:0<F) (hA:gapSafe A a b)
    (hC:∀ i∈C,ClearSite A a b i ∧ i%2=r ∧ 0 < i ∧ (i ∣ F))
    (hinterval:attainsInterval C (fun i=>F/i) u v)
    (hn1:u≤n) (hn2:n≤v)
    (ht:(∑ i∈A,(1:ℚ)/i)-z=(n:ℚ)/F) :
    ∃ V⊆A,gapSafe V a b ∧ (∑ i∈V,(1:ℚ)/i)=z := by
  obtain ⟨S,hS,hs⟩ := hinterval n hn1 hn2
  have hg := clear_parity_delete_safe A S a b r hA
    (fun i hi=>⟨(hC i (hS hi)).1,(hC i (hS hi)).2.1⟩)
  have hsub:S⊆A:=fun i hi=>(hC i (hS hi)).1.2.2.1
  have hsum := free_sum_grid S F hF (fun i hi=>(hC i (hS hi)).2.2)
  rw [hs] at hsum
  have hF':(0:ℚ)<F:=by exact_mod_cast hF
  have hmass := (eq_div_iff hF'.ne').2 hsum
  have hsplit := Finset.sum_sdiff (f:=fun i:ℕ=>(1:ℚ)/i) hsub
  exact ⟨A\S,Finset.sdiff_subset,hg,by linarith⟩

/-- Generalization to an affine mass target: exact integer residual
is required, independent of the size of the target. -/
theorem exact_reserve_correction_grid (A C:Finset ℕ) (a b F r u v:ℕ) (z:ℚ)
    (hF:0<F) (hA:gapSafe A a b)
    (hC:∀ i∈C,ClearSite A a b i ∧ i%2=r ∧ 0 < i ∧ (i ∣ F))
    (hinterval:attainsInterval C (fun i=>F/i) u v)
    (ht:∃ n:ℤ,(∑ i∈A,(1:ℚ)/i)-z=(n:ℚ)/F)
    (hlo:(u:ℚ)/F≤(∑ i∈A,(1:ℚ)/i)-z)
    (hhi:(∑ i∈A,(1:ℚ)/i)-z≤(v:ℚ)/F) :
    ∃ V⊆A,gapSafe V a b ∧ (∑ i∈V,(1:ℚ)/i)=z := by
  obtain ⟨n,hn⟩:=ht
  have hF':(0:ℚ)<F:=by exact_mod_cast hF
  rw [hn] at hlo hhi
  have h1 := (div_le_div_iff_of_pos_right hF').mp hlo
  have h2 := (div_le_div_iff_of_pos_right hF').mp hhi
  have h1':(u:ℤ)≤n:=by exact_mod_cast h1
  have h2':n≤(v:ℤ):=by exact_mod_cast h2
  have hn0:0≤n:=by omega
  have hcast:(n.toNat:ℤ)=n:=Int.toNat_of_nonneg hn0
  apply exact_reserve_correction A C a b F r u v n.toNat z hF hA hC hinterval (by omega) (by omega)
  rw [hn,←hcast]
  rfl
#print axioms exact_reserve_correction
#print axioms exact_reserve_correction_grid
end Erdos287
