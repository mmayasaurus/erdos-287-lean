import ComplementaryRankIteration
import GreedyPrefixPack
open scoped BigOperators
namespace Erdos287
open GreedyPrefixPack
/-- If each replacement menu accepts every adjacent-supported
value from the old menus, it preserves any true packing. -/
theorem adjacent_menu_sound (h:ℕ) (X Y:Fin h→Finset ℕ) (x:Fin h→ℕ)
    (U:Finset ℕ) (hx:pack U h x) (hX:∀ i,x i∈X i)
    (hcheck:∀ i,∀ d∈X i,
      (∀ j:Fin h,j.val+1=i.val→∃ e∈X j,e+2≤d) →
      (∀ j:Fin h,i.val+1=j.val→∃ e∈X j,d+2≤e) →d∈Y i):
    ∀ i,x i∈Y i := by
  intro i
  apply hcheck i (x i) (hX i)
  · intro j hj
    exact ⟨x j,hX j,hx.2 j i (by change j.val < i.val;omega)⟩
  · intro j hj
    exact ⟨x j,hX j,hx.2 i j (by change i.val < j.val;omega)⟩
/-- An equivalent local test using only immediate neighbors. -/
theorem adjacent_menu_list_sound (h:ℕ) (X Y:Fin h→List ℕ) (x:Fin h→ℕ)
    (U:Finset ℕ) (hx:pack U h x) (hX:∀ i,x i∈X i)
    (hcheck:∀ i,∀ d∈X i,
      (if hi:0 < i.val then ∃ e∈X ⟨i.val-1,by omega⟩,e+2≤d else True) →
      (if hi:i.val+1<h then ∃ e∈X ⟨i.val+1,hi⟩,d+2≤e else True) →d∈Y i):
    ∀ i,x i∈Y i := by
  intro i
  apply hcheck i (x i) (hX i)
  · split
    · rename_i hi
      exact ⟨x ⟨i.val-1,by omega⟩,hX _,hx.2 _ i (by change i.val-1 < i.val;omega)⟩
    · trivial
  · split
    · rename_i hi
      exact ⟨x ⟨i.val+1,hi⟩,hX _,hx.2 i _ (by change i.val < i.val+1;omega)⟩
    · trivial
/-- Lists avoid the dependent finite-set construction in concrete
certificates. The modulus need not be maximal. -/
theorem affine_menu_list_sound (h:ℕ) (X Y:Fin h→List ℕ) (x:Fin h→ℕ)
    (w:ℕ→ℤ) (r:Fin h→Fin h→ℕ) (G:Fin h→ℤ) (H:ℤ)
    (hx:∀ i,x i∈X i) (hm:∑ i,w (x i)=H)
    (hstep:∀ i j,j≠i→∀ d∈X j,G i∣w d-w (r i j))
    (hchk:∀ i,∀ d∈X i,G i∣H-w d-∑ j∈Finset.univ.erase i,w (r i j)→d∈Y i):
    ∀ i,x i∈Y i := by
  intro i
  exact hchk i (x i) (hx i) (complementary_rank_filter x (r i) w i (G i) H hm (fun j hj=>hstep i j hj (x j) (hx j)))
#print axioms adjacent_menu_sound
#print axioms adjacent_menu_list_sound
#print axioms affine_menu_list_sound
end Erdos287

