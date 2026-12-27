import GreedyPrefixPack
open scoped BigOperators
namespace Erdos287
open GreedyPrefixPack

/-- Replace the first k coordinates by a coordinatewise dominating
earliest packing. The join between changed and unchanged coordinates
preserves all gaps. -/
def rankPrefix {h:ℕ} (g x:Fin h→ℕ) (k:ℕ) : Fin h→ℕ :=
  fun i=>if i.val<k then g i else x i

theorem rank_prefix_pack (U:Finset ℕ) (h:ℕ) (g x:Fin h→ℕ) (k:ℕ)
    (hg:pack U h g) (hx:pack U h x) (hle:∀ i,g i≤x i):
    pack U h (rankPrefix g x k) := by
  constructor
  · intro i; unfold rankPrefix; split
    · exact hg.1 i
    · exact hx.1 i
  · intro i j hij
    have hv:i.val<j.val:=hij
    by_cases hj:j.val<k
    · have hi:i.val<k:=by omega
      simpa [rankPrefix,hi,hj] using hg.2 i j hij
    · by_cases hi:i.val<k
      · simp [rankPrefix,hi,hj]
        exact (Nat.add_le_add_right (hle i) 2).trans (hx.2 i j hij)
      · simpa [rankPrefix,hi,hj] using hx.2 i j hij

/-- With antitone weights, every canonical-prefix replacement
preserves a lower bound on reciprocal hole mass. -/
theorem rank_prefix_budget (h:ℕ) (g x:Fin h→ℕ) (k:ℕ) (w:ℕ→ℤ)
    (hw:Antitone w) (hle:∀ i,g i≤x i) (H:ℤ) (hH:H≤∑ i,w (x i)):
    H≤∑ i,w (rankPrefix g x k i) := by
  apply hH.trans
  apply Finset.sum_le_sum
  intro i hi
  unfold rankPrefix
  split
  · exact hw (hle i)
  · rfl

theorem rank_prefix_step (h:ℕ) (g x:Fin h→ℕ) (i:Fin h) (w:ℕ→ℤ):
    (∑ j,w (rankPrefix g x (i.val+1) j))-(∑ j,w (rankPrefix g x i.val j))=
     w (g i)-w (x i) := by
  rw [←Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · simp [rankPrefix]
  · intro j hj hji
    have hv:j.val≠i.val:=fun h=>hji (Fin.ext h)
    have he : j.val < i.val+1 ↔ j.val < i.val :=by omega
    unfold rankPrefix; by_cases hlt:j.val < i.val <;> simp [hlt,he]
  · simp

/-- The exact affine modulus of the budget-feasible family is
characterized by its feasible rank menus. No adjacent-slide graph
or enumeration of whole masks is needed. The corrected weight w
can be arbitrary; only the original budget weight b is antitone. -/
theorem rank_budget_affine_iff (U:Finset ℕ) (h:ℕ) (g:Fin h→ℕ)
    (b w:ℕ→ℤ) (H G:ℤ) (hb:Antitone b)
    (hg:pack U h g) (hdom:∀ x,pack U h x→∀ i,g i≤x i)
    (hfeas:∃ x,pack U h x ∧ H≤∑ i,b (x i)) :
    (∀ x y:Fin h→ℕ,pack U h x→pack U h y→H≤∑ i,b (x i)→H≤∑ i,b (y i)→
       G∣(∑ i,w (x i))-(∑ i,w (y i))) ↔
    (∀ x:Fin h→ℕ,pack U h x→H≤∑ i,b (x i)→∀ i,G∣w (g i)-w (x i)) := by
  constructor
  · intro hrel x hx hHx i
    have hp1:=rank_prefix_pack U h g x i.val hg hx (hdom x hx)
    have hp2:=rank_prefix_pack U h g x (i.val+1) hg hx (hdom x hx)
    have hb1:=rank_prefix_budget h g x i.val b hb (hdom x hx) H hHx
    have hb2:=rank_prefix_budget h g x (i.val+1) b hb (hdom x hx) H hHx
    have hh:=hrel _ _ hp2 hp1 hb2 hb1
    rwa [rank_prefix_step] at hh
  · intro hrel x y hx hy hHx hHy
    have h1:G∣(∑ i:Fin h,(w (g i)-w (x i))):=Finset.dvd_sum (fun i _=>hrel x hx hHx i)
    have h2:G∣(∑ i:Fin h,(w (g i)-w (y i))):=Finset.dvd_sum (fun i _=>hrel y hy hHy i)
    have hh:=dvd_sub h2 h1
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib] at hh
    convert hh using 1 <;> ring
#print axioms rank_prefix_pack
#print axioms rank_prefix_budget
#print axioms rank_prefix_step
#print axioms rank_budget_affine_iff
end Erdos287
