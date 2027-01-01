import XingTopRowGridDP
open scoped BigOperators
namespace Erdos287
/-- The same exact subset calculation can be performed modulo p,
with at most p distinct states at every prefix. -/
def xingTopModDP (p:ℕ) (w:ℕ→ℕ):List ℕ→Finset ℕ
  | []=>{0}
  | j::js=>xingTopModDP p w js ∪ (xingTopModDP p w js).image (fun x=>(w j+x)%p)

theorem xing_top_mod_dp_image (p:ℕ) (w:ℕ→ℕ) (L:List ℕ) :
    xingTopModDP p w L=(xingTopSumDP w L).image (fun x=>x%p) := by
  induction L with
  | nil=>simp [xingTopModDP,xingTopSumDP]
  | cons j L ih=>
    simp only [xingTopModDP,xingTopSumDP,ih,Finset.image_union,Finset.image_image,Function.comp_def]
    congr 1
    apply Finset.image_congr
    -- image congruence
    intro x hx
    change (w j+x%p)%p=(w j+x)%p
    conv_rhs=>rw [Nat.add_mod]
    conv_lhs=>rw [Nat.add_mod,Nat.mod_mod]

theorem xing_top_mod_dp_sound (p:ℕ) (w:ℕ→ℕ) (L:List ℕ) (T:Finset ℕ)
    (hL:L.Nodup) (hT:T⊆L.toFinset):
    (∑ j∈T,w j)%p∈xingTopModDP p w L := by
  rw [xing_top_mod_dp_image]
  exact Finset.mem_image_of_mem _ (xing_top_sum_dp_sound w L T hL hT)

theorem xing_top_mod_dp_card (p:ℕ) (w:ℕ→ℕ) (L:List ℕ) (hp:0<p):
    (xingTopModDP p w L).card≤p := by
  rw [xing_top_mod_dp_image]
  have hsub:(xingTopSumDP w L).image (fun x=>x%p)⊆Finset.range p:=by
    intro n hn
    obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp)
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)

#print axioms xing_top_mod_dp_image
#print axioms xing_top_mod_dp_sound
#print axioms xing_top_mod_dp_card
end Erdos287
