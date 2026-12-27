import RankGreedyCertificate
import ComplementaryRankPair
import RankMenuAdjacency
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open GreedyPrefixPack

def rank1462D:ℕ:=591133442051411133755680800
def rank1462Target:ℤ:=227053723984723971282148773
def rank1462Allowed:List ℕ:=[15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 39, 45, 49, 50, 51, 55, 56, 57]
def rank1462U:Finset ℕ:=rank1462Allowed.toFinset
def rank1462Weight (d:ℕ):ℤ:=((rank1462D/(max 1 d):ℕ):ℤ)

/-- Earliest rank sequence with candidate d imposed at rank r.
If no site fits, the sentinel 100 propagates forward. -/
def rank1462Lo (r d:ℕ):ℕ→ℕ
  | 0 => if r=0 then d else 15
  | j+1 => if j+1=r then max d (rank1462Lo r d j+2)
    else rank1462Allowed.find? (fun y=>rank1462Lo r d j+2≤y) |>.getD 100

theorem rank1462Weight_antitone:Antitone rank1462Weight := by
  intro x y h
  unfold rank1462Weight
  exact_mod_cast Nat.div_le_div_left (max_le_max_left 1 h) (by omega : 0<max 1 x)

theorem rank1462_lo_first (r:Fin 18) (d:ℕ) (hd:d∈rank1462U):
    ∀ y∈rank1462U,(r.val=0→y=d)→ rank1462Lo r.val d 0≤y := by
  unfold rank1462Lo
  intro y hy h
  split
  · rw [h ‹_›]
  · have hh:∀ y∈rank1462U,15≤y:=by decide +kernel
    exact hh y hy

/-- All rank-local lower bounds are verified by finite arithmetic
over 19 ranks and 35 allowed sites. -/
def rank1462Next (z:ℕ):ℕ:=
  (rank1462Allowed.find? (fun y=>z+2≤y)).getD 100

theorem rank1462_next_small :
    ∀ z:Fin 70,∀ y∈rank1462U,z.val+2≤y →  rank1462Next z.val≤y := by decide +kernel

theorem rank1462_next_lower (z y:ℕ) (hy:y∈rank1462U) (hz:z+2≤y):
    rank1462Next z≤y := by
  have hb:∀ y∈rank1462U,y≤62:=by decide +kernel
  exact rank1462_next_small ⟨z,by have :=hb y hy;omega⟩ y hy hz

theorem rank1462_lo_step_finite (r:Fin 18) (d:ℕ) (hd:d∈rank1462U)
    (j:Fin 18) (hj:0<j.val) (y:ℕ) (hy:y∈rank1462U)
    (hprev:rank1462Lo r.val d (j.val-1)+2≤y) (he:j.val=r.val→y=d):
      rank1462Lo r.val d j.val≤y := by
  have hje:j.val=(j.val-1)+1:=by omega
  conv_lhs => rw [hje]
  simp only [rank1462Lo]
  by_cases h:j.val=r.val
  · rw [if_pos (by omega : j.val-1+1=r.val)]
    exact max_le (by rw [he h]) hprev
  · rw [if_neg (by omega : j.val-1+1≠r.val)]
    exact rank1462_next_lower _ y hy hprev


theorem rank1462_lo_bound (h:ℕ) (hh:h≤18) (r:Fin h) (d:ℕ) (hd:d∈rank1462U)
    (x:Fin h→ℕ) (hx:pack rank1462U h x) (he:x r=d) :
    ∀ j:Fin h,rank1462Lo r.val d j.val≤x j := by
  apply rank_lower_certificate rank1462U h x hx (rank1462Lo r.val d) r.val d r.isLt he
  · exact rank1462_lo_first ⟨r.val,by omega⟩ d hd
  · intro j hj hj0 y hy hprev heq
    exact rank1462_lo_step_finite ⟨r.val,by omega⟩ d hd ⟨j,by omega⟩ hj0 y hy hprev heq




def rank1462Menus:List (List ℕ):=[[15, 16, 17, 18, 19, 20], [17, 18, 19, 20, 21, 22, 23], [19, 20, 21, 22, 23, 24, 25, 26, 27], [21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31], [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], [25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], [27, 28, 29, 30, 31, 32, 33, 34, 35, 39], [29, 30, 31, 32, 33, 34, 35, 39, 45], [31, 32, 33, 34, 35, 39, 45, 49], [33, 34, 35, 39, 45, 49, 50, 51], [35, 39, 45, 49, 50, 51, 55], [39, 45, 49, 50, 51, 55, 56, 57]]
theorem rank1462_bad :
    ∀ r:Fin 12,∀ d∈rank1462U,
      d∉rank1462Menus[r.val]'(by simp [rank1462Menus]) →
      (∑ j:Fin 12,rank1462Weight (rank1462Lo r.val d j.val))<rank1462Target ∨ d < rank1462Lo r.val d r.val ∨
      ∃ j:Fin 12,62<rank1462Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1462_actual_menus (x:Fin 12→ℕ) (hx:pack rank1462U 12 x)
    (hm:rank1462Target≤∑ j,rank1462Weight (x j)) :
    ∀ r:Fin 12,x r∈rank1462Menus[r.val]'(by simp [rank1462Menus]) := by
  intro r
  by_contra hn
  have hdom:=rank1462_lo_bound 12 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1462_bad r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 12 x (fun j=>rank1462Lo r.val (x r) j.val)
      rank1462Weight rank1462Weight_antitone hdom rank1462Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1462U,d≤62:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
def rank1462Menu (j:Fin 12):List ℕ:=rank1462Menus[j.val]'(by simp [rank1462Menus])
def rank1462Ref (j:Fin 12):ℕ:=(rank1462Menu j).headD 1
theorem rank1462_quartet_exclude (x:Fin 12→ℕ) (hx:pack rank1462U 12 x)
    (hm:∑ j,rank1462Weight (x j)=rank1462Target):False:=by
  have hmenu:=rank1462_actual_menus x hx hm.ge
  let A:Finset (Fin 12):={0,1,2,11}
  have hg:∀ j:Fin 12,j∉A→∀ d∈rank1462Menu j,
    (11111257478401:ℤ)∣rank1462Weight d-rank1462Weight (rank1462Ref j):=by decide +kernel
  have hd:=complement_block_lattice A x rank1462Ref rank1462Weight 11111257478401 rank1462Target hm
    (fun j hj=>hg j hj (x j) (hmenu j))
  have he:(∑ j∈A,rank1462Weight (x j))=rank1462Weight (x 0)+rank1462Weight (x 1)+rank1462Weight (x 2)+rank1462Weight (x 11):=by simp [A,Finset.sum_insert,add_assoc]
  rw [he] at hd
  have hn:∀ d∈rank1462Menu 0,∀ e∈rank1462Menu 1,∀ f∈rank1462Menu 2,∀ g∈rank1462Menu 11,
    ¬(11111257478401:ℤ)∣rank1462Target-(rank1462Weight d+rank1462Weight e+rank1462Weight f+rank1462Weight g)-
      ∑ j∈Finset.univ\A,rank1462Weight (rank1462Ref j):=by decide +kernel
  exact hn (x 0) (hmenu 0) (x 1) (hmenu 1) (x 2) (hmenu 2) (x 11) (hmenu 11) hd
#print axioms rank1462_actual_menus
#print axioms rank1462_quartet_exclude
end Erdos287
