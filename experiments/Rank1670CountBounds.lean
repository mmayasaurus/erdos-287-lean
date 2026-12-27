import Rank1670Blocks
import Rank1168CountBounds
open scoped BigOperators
namespace Erdos287
open GreedyPrefixPack
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rank1670UnconstrainedLo:ℕ→ℕ
  | 0=>17
  | j+1=>rank1670Next (rank1670UnconstrainedLo j)

def rank1670Back:ℕ→ℕ
  | 0=>69
  | j+1=>(rank1670Allowed.reverse.find? (fun y=>y+2≤rank1670Back j)).getD 0

theorem rank1670_backward_local :
    ∀ z:Fin 80,∀ y∈rank1670U,y+2≤z.val→
      y≤(rank1670Allowed.reverse.find? (fun s=>s+2≤z.val)).getD 0 := by decide +kernel

theorem rank1670_back_bound (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1670U h x):
    ∀ j:Fin h,x j≤rank1670Back (h-1-j.val) := by
  apply rank_upper_certificate rank1670U h x hx (fun j=>rank1670Back (h-1-j))
  · intro y hy
    simp only [Nat.sub_self,rank1670Back]
    have h:∀ y∈rank1670U,y≤69:=by decide +kernel
    exact h y hy
  · intro j hj y hy hyy
    have he:h-1-j=(h-1-(j+1))+1:=by omega
    rw [he,rank1670Back]
    have hbound:∀ k,rank1670Back k≤69:=by
      intro k
      induction k with
      | zero=> decide
      | succ k ih =>
        rw [rank1670Back]
        -- every result of find? is a member of the allowed list
        cases hf:rank1670Allowed.reverse.find? (fun s=>s+2≤rank1670Back k) with
        | none => simp
        | some d =>
          have hm: d∈rank1670Allowed.reverse:=List.mem_of_find?_eq_some hf
          have hU:d∈rank1670U:=by simpa [rank1670U] using hm
          have h:∀ y∈rank1670U,y≤69:=by decide +kernel
          simpa using h d hU
    exact rank1670_backward_local ⟨rank1670Back (h-1-(j+1)),by have:=hbound (h-1-(j+1));omega⟩ y hy hyy

theorem rank1670_front_bound (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1670U h x):
    ∀ j:Fin h,rank1670UnconstrainedLo j.val≤x j := by
  intro j
  have hh:∀ k (hk:k<h),rank1670UnconstrainedLo k≤x ⟨k,hk⟩:=by
    intro k
    induction k with
    | zero =>
      intro hk
      have h:∀ y∈rank1670U,17≤y:=by decide +kernel
      exact h _ (hx.1 _)
    | succ k ih =>
      intro hk
      have hk':k<h:=by omega
      have hprev:=ih hk'
      have hgap:=hx.2 ⟨k,hk'⟩ ⟨k+1,hk⟩ (by exact Nat.lt_succ_self k)
      rw [rank1670UnconstrainedLo]
      exact rank1670_next_lower _ _ (hx.1 _) (by omega)
  exact hh j.val j.isLt

theorem rank1670_bounds (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1670U h x):
    (∑ j:Fin h,rank1670Weight (rank1670Back (h-1-j.val)))≤∑ j,rank1670Weight (x j) ∧
      (∑ j,rank1670Weight (x j))≤∑ j:Fin h,rank1670Weight (rank1670UnconstrainedLo j.val):=by
  constructor <;> apply Finset.sum_le_sum <;> intro j hj
  · exact rank1670Weight_antitone (rank1670_back_bound h x hx j)
  · exact rank1670Weight_antitone (rank1670_front_bound h x hx j)

theorem rank1670_feasible_card (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1670U h x):
    h≤20:=by
  by_contra! hh
  have hb:=rank1670_front_bound h x hx ⟨20,hh⟩
  change rank1670UnconstrainedLo 20≤x ⟨20,hh⟩ at hb
  have h' : 70<rank1670UnconstrainedLo 20:=by decide +kernel
  have hle:∀ d∈rank1670U,d≤70:=by decide +kernel
  have :=hle _ (hx.1 ⟨20,hh⟩)
  omega

theorem rank1670_only_counts (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1670U h x)
    (hm:∑ j,rank1670Weight (x j)=rank1670Target):h=9∨h=10∨h=11∨h=12∨h=13∨h=14 := by
  have hc:=rank1670_feasible_card h x hx
  have hh:=rank1670_bounds h x hx
  rw [hm] at hh
  have hf:∀ k:Fin 21, k.val≠9→k.val≠10→k.val≠11→k.val≠12→k.val≠13→k.val≠14→
    (∑ j:Fin k.val,rank1670Weight (rank1670UnconstrainedLo j.val))<rank1670Target ∨
    rank1670Target<(∑ j:Fin k.val,rank1670Weight (rank1670Back (k.val-1-j.val))) := by decide +kernel
  by_contra! hn
  have hhf:=hf ⟨h,by omega⟩ hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2.1 hn.2.2.2.2.2
  change (∑ j:Fin h,rank1670Weight (rank1670UnconstrainedLo j.val))<rank1670Target ∨ rank1670Target<(∑ j:Fin h,rank1670Weight (rank1670Back (h-1-j.val))) at hhf
  rcases hhf with he|he
  · exact (not_lt_of_ge hh.2) he
  · exact (not_lt_of_ge hh.1) he
#print axioms rank1670_bounds
#print axioms rank1670_only_counts
end Erdos287
