import Rank1269Menus
import Rank1168CountBounds
open scoped BigOperators
namespace Erdos287
open GreedyPrefixPack
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rank1269UnconstrainedLo:ℕ→ℕ
  | 0=>13
  | j+1=>rank1269Next (rank1269UnconstrainedLo j)

def rank1269Back:ℕ→ℕ
  | 0=>65
  | j+1=>(rank1269Allowed.reverse.find? (fun y=>y+2≤rank1269Back j)).getD 0

theorem rank1269_backward_local :
    ∀ z:Fin 70,∀ y∈rank1269U,y+2≤z.val→
      y≤(rank1269Allowed.reverse.find? (fun s=>s+2≤z.val)).getD 0 := by decide +kernel

theorem rank1269_back_bound (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1269U h x):
    ∀ j:Fin h,x j≤rank1269Back (h-1-j.val) := by
  apply rank_upper_certificate rank1269U h x hx (fun j=>rank1269Back (h-1-j))
  · intro y hy
    simp only [Nat.sub_self,rank1269Back]
    have h:∀ y∈rank1269U,y≤65:=by decide +kernel
    exact h y hy
  · intro j hj y hy hyy
    have he:h-1-j=(h-1-(j+1))+1:=by omega
    rw [he,rank1269Back]
    have hbound:∀ k,rank1269Back k≤65:=by
      intro k
      induction k with
      | zero=> decide
      | succ k ih =>
        rw [rank1269Back]
        -- every result of find? is a member of the allowed list
        cases hf:rank1269Allowed.reverse.find? (fun s=>s+2≤rank1269Back k) with
        | none => simp
        | some d =>
          have hm: d∈rank1269Allowed.reverse:=List.mem_of_find?_eq_some hf
          have hU:d∈rank1269U:=by simpa [rank1269U] using hm
          have h:∀ y∈rank1269U,y≤65:=by decide +kernel
          simpa using h d hU
    exact rank1269_backward_local ⟨rank1269Back (h-1-(j+1)),by have:=hbound (h-1-(j+1));omega⟩ y hy hyy

theorem rank1269_front_bound (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1269U h x):
    ∀ j:Fin h,rank1269UnconstrainedLo j.val≤x j := by
  intro j
  have hh:∀ k (hk:k<h),rank1269UnconstrainedLo k≤x ⟨k,hk⟩:=by
    intro k
    induction k with
    | zero =>
      intro hk
      have h:∀ y∈rank1269U,13≤y:=by decide +kernel
      exact h _ (hx.1 _)
    | succ k ih =>
      intro hk
      have hk':k<h:=by omega
      have hprev:=ih hk'
      have hgap:=hx.2 ⟨k,hk'⟩ ⟨k+1,hk⟩ (by exact Nat.lt_succ_self k)
      rw [rank1269UnconstrainedLo]
      exact rank1269_next_lower _ _ (hx.1 _) (by omega)
  exact hh j.val j.isLt

theorem rank1269_bounds (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1269U h x):
    (∑ j:Fin h,rank1269Weight (rank1269Back (h-1-j.val)))≤∑ j,rank1269Weight (x j) ∧
      (∑ j,rank1269Weight (x j))≤∑ j:Fin h,rank1269Weight (rank1269UnconstrainedLo j.val):=by
  constructor <;> apply Finset.sum_le_sum <;> intro j hj
  · exact rank1269Weight_antitone (rank1269_back_bound h x hx j)
  · exact rank1269Weight_antitone (rank1269_front_bound h x hx j)

theorem rank1269_feasible_card (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1269U h x):
    h≤20:=by
  by_contra! hh
  have hb:=rank1269_front_bound h x hx ⟨20,hh⟩
  change rank1269UnconstrainedLo 20≤x ⟨20,hh⟩ at hb
  have h' : 69<rank1269UnconstrainedLo 20:=by decide +kernel
  have hle:∀ d∈rank1269U,d≤69:=by decide +kernel
  have :=hle _ (hx.1 ⟨20,hh⟩)
  omega

theorem rank1269_only_counts (h:ℕ) (x:Fin h→ℕ) (hx:pack rank1269U h x)
    (hm:∑ j,rank1269Weight (x j)=rank1269Target):h=16∨h=17∨h=18∨h=19 := by
  have hc:=rank1269_feasible_card h x hx
  have hh:=rank1269_bounds h x hx
  rw [hm] at hh
  have hf:∀ k:Fin 21, k.val≠16→k.val≠17→k.val≠18→k.val≠19→
    (∑ j:Fin k.val,rank1269Weight (rank1269UnconstrainedLo j.val))<rank1269Target ∨
    rank1269Target<(∑ j:Fin k.val,rank1269Weight (rank1269Back (k.val-1-j.val))) := by decide +kernel
  by_contra! hn
  have hhf:=hf ⟨h,by omega⟩ hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
  change (∑ j:Fin h,rank1269Weight (rank1269UnconstrainedLo j.val))<rank1269Target ∨ rank1269Target<(∑ j:Fin h,rank1269Weight (rank1269Back (h-1-j.val))) at hhf
  rcases hhf with he|he
  · exact (not_lt_of_ge hh.2) he
  · exact (not_lt_of_ge hh.1) he
#print axioms rank1269_bounds
#print axioms rank1269_only_counts
end Erdos287
