import RankGreedyCertificate
import ComplementaryRankAffine
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open GreedyPrefixPack

def rank1269D:ℕ:=79211881234889091923261227200
def rank1269Target:ℤ:=50346131073344406941927063937
def rank1269Allowed:List ℕ:=[13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 39, 45, 49, 50, 51, 55, 56, 57, 63, 64, 65]
def rank1269U:Finset ℕ:=rank1269Allowed.toFinset
def rank1269Weight (d:ℕ):ℤ:=((rank1269D/(max 1 d):ℕ):ℤ)

/-- Earliest rank sequence with candidate d imposed at rank r.
If no site fits, the sentinel 100 propagates forward. -/
def rank1269Lo (r d:ℕ):ℕ→ℕ
  | 0 => if r=0 then d else 13
  | j+1 => if j+1=r then max d (rank1269Lo r d j+2)
    else rank1269Allowed.find? (fun y=>rank1269Lo r d j+2≤y) |>.getD 100

theorem rank1269Weight_antitone:Antitone rank1269Weight := by
  intro x y h
  unfold rank1269Weight
  exact_mod_cast Nat.div_le_div_left (max_le_max_left 1 h) (by omega : 0<max 1 x)

theorem rank1269_lo_first (r:Fin 20) (d:ℕ) (hd:d∈rank1269U):
    ∀ y∈rank1269U,(r.val=0→y=d)→ rank1269Lo r.val d 0≤y := by
  unfold rank1269Lo
  intro y hy h
  split
  · rw [h ‹_›]
  · have hh:∀ y∈rank1269U,13≤y:=by decide +kernel
    exact hh y hy

/-- All rank-local lower bounds are verified by finite arithmetic
over 19 ranks and 35 allowed sites. -/
def rank1269Next (z:ℕ):ℕ:=
  (rank1269Allowed.find? (fun y=>z+2≤y)).getD 100

theorem rank1269_next_small :
    ∀ z:Fin 70,∀ y∈rank1269U,z.val+2≤y →  rank1269Next z.val≤y := by decide +kernel

theorem rank1269_next_lower (z y:ℕ) (hy:y∈rank1269U) (hz:z+2≤y):
    rank1269Next z≤y := by
  have hb:∀ y∈rank1269U,y≤69:=by decide +kernel
  exact rank1269_next_small ⟨z,by have :=hb y hy;omega⟩ y hy hz

theorem rank1269_lo_step_finite (r:Fin 20) (d:ℕ) (hd:d∈rank1269U)
    (j:Fin 20) (hj:0<j.val) (y:ℕ) (hy:y∈rank1269U)
    (hprev:rank1269Lo r.val d (j.val-1)+2≤y) (he:j.val=r.val→y=d):
      rank1269Lo r.val d j.val≤y := by
  have hje:j.val=(j.val-1)+1:=by omega
  conv_lhs => rw [hje]
  simp only [rank1269Lo]
  by_cases h:j.val=r.val
  · rw [if_pos (by omega : j.val-1+1=r.val)]
    exact max_le (by rw [he h]) hprev
  · rw [if_neg (by omega : j.val-1+1≠r.val)]
    exact rank1269_next_lower _ y hy hprev


theorem rank1269_lo_bound (h:ℕ) (hh:h≤20) (r:Fin h) (d:ℕ) (hd:d∈rank1269U)
    (x:Fin h→ℕ) (hx:pack rank1269U h x) (he:x r=d) :
    ∀ j:Fin h,rank1269Lo r.val d j.val≤x j := by
  apply rank_lower_certificate rank1269U h x hx (rank1269Lo r.val d) r.val d r.isLt he
  · exact rank1269_lo_first ⟨r.val,by omega⟩ d hd
  · intro j hj hj0 y hy hprev heq
    exact rank1269_lo_step_finite ⟨r.val,by omega⟩ d hd ⟨j,by omega⟩ hj0 y hy hprev heq


def rank1269Menus16:List (List ℕ):=[[13], [15], [17], [19], [21], [23], [25], [27], [29], [31], [33], [35], [39], [45], [49], [51]]
theorem rank1269_bad16 :
    ∀ r:Fin 16,∀ d∈rank1269U,
      d∉rank1269Menus16[r.val]'(by simp [rank1269Menus16]) →
      (∑ j:Fin 16,rank1269Weight (rank1269Lo r.val d j.val))<rank1269Target ∨ d < rank1269Lo r.val d r.val ∨
      ∃ j:Fin 16,69<rank1269Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1269_actual_menus16 (x:Fin 16→ℕ) (hx:pack rank1269U 16 x)
    (hm:rank1269Target≤∑ j,rank1269Weight (x j)) :
    ∀ r:Fin 16,x r∈rank1269Menus16[r.val]'(by simp [rank1269Menus16]) := by
  intro r
  by_contra hn
  have hdom:=rank1269_lo_bound 16 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1269_bad16 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 16 x (fun j=>rank1269Lo r.val (x r) j.val)
      rank1269Weight rank1269Weight_antitone hdom rank1269Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1269U,d≤69:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
#print axioms rank1269_actual_menus16

def rank1269Menus17:List (List ℕ):=[[13], [15], [17], [19], [21], [23, 24], [25, 26], [27, 28], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45, 49, 50], [45, 49, 50, 51, 55], [49, 50, 51, 55, 56, 57], [51, 55, 56, 57, 63], [55, 56, 57, 63, 64, 65]]
theorem rank1269_bad17 :
    ∀ r:Fin 17,∀ d∈rank1269U,
      d∉rank1269Menus17[r.val]'(by simp [rank1269Menus17]) →
      (∑ j:Fin 17,rank1269Weight (rank1269Lo r.val d j.val))<rank1269Target ∨ d < rank1269Lo r.val d r.val ∨
      ∃ j:Fin 17,69<rank1269Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1269_actual_menus17 (x:Fin 17→ℕ) (hx:pack rank1269U 17 x)
    (hm:rank1269Target≤∑ j,rank1269Weight (x j)) :
    ∀ r:Fin 17,x r∈rank1269Menus17[r.val]'(by simp [rank1269Menus17]) := by
  intro r
  by_contra hn
  have hdom:=rank1269_lo_bound 17 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1269_bad17 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 17 x (fun j=>rank1269Lo r.val (x r) j.val)
      rank1269Weight rank1269Weight_antitone hdom rank1269Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1269U,d≤69:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
#print axioms rank1269_actual_menus17

def rank1269Menus18:List (List ℕ):=[[13], [15, 16], [17, 18], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31, 32, 33], [31, 32, 33, 34, 35], [33, 34, 35, 39], [35, 39, 45], [39, 45, 49], [45, 49, 50, 51], [49, 50, 51, 55], [51, 55, 56, 57], [55, 56, 57, 63], [57, 63, 64, 65]]
theorem rank1269_bad18 :
    ∀ r:Fin 18,∀ d∈rank1269U,
      d∉rank1269Menus18[r.val]'(by simp [rank1269Menus18]) →
      (∑ j:Fin 18,rank1269Weight (rank1269Lo r.val d j.val))<rank1269Target ∨ d < rank1269Lo r.val d r.val ∨
      ∃ j:Fin 18,69<rank1269Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1269_actual_menus18 (x:Fin 18→ℕ) (hx:pack rank1269U 18 x)
    (hm:rank1269Target≤∑ j,rank1269Weight (x j)) :
    ∀ r:Fin 18,x r∈rank1269Menus18[r.val]'(by simp [rank1269Menus18]) := by
  intro r
  by_contra hn
  have hdom:=rank1269_lo_bound 18 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1269_bad18 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 18 x (fun j=>rank1269Lo r.val (x r) j.val)
      rank1269Weight rank1269Weight_antitone hdom rank1269Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1269U,d≤69:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
#print axioms rank1269_actual_menus18

def rank1269Menus19:List (List ℕ):=[[13, 14], [15, 16, 17], [17, 18, 19], [19, 20, 21], [21, 22, 23], [23, 24, 25], [25, 26, 27], [27, 28, 29], [29, 30, 31], [31, 32, 33], [33, 34, 35], [35, 39], [39, 45], [45, 49], [49, 50, 51], [51, 55], [55, 56, 57], [57, 63], [63, 64, 65]]
theorem rank1269_bad19 :
    ∀ r:Fin 19,∀ d∈rank1269U,
      d∉rank1269Menus19[r.val]'(by simp [rank1269Menus19]) →
      (∑ j:Fin 19,rank1269Weight (rank1269Lo r.val d j.val))<rank1269Target ∨ d < rank1269Lo r.val d r.val ∨
      ∃ j:Fin 19,69<rank1269Lo r.val d j.val := by
  intro r
  fin_cases r <;> decide +kernel
theorem rank1269_actual_menus19 (x:Fin 19→ℕ) (hx:pack rank1269U 19 x)
    (hm:rank1269Target≤∑ j,rank1269Weight (x j)) :
    ∀ r:Fin 19,x r∈rank1269Menus19[r.val]'(by simp [rank1269Menus19]) := by
  intro r
  by_contra hn
  have hdom:=rank1269_lo_bound 19 (by decide) r (x r) (hx.1 r) x hx rfl
  rcases rank1269_bad19 r (x r) (hx.1 r) hn with hh|hh|⟨j,hj⟩
  · exact rank_budget_position_excluded 19 x (fun j=>rank1269Lo r.val (x r) j.val)
      rank1269Weight rank1269Weight_antitone hdom rank1269Target hm hh
  · exact (not_lt_of_ge (hdom r)) hh
  · have hle:∀ d∈rank1269U,d≤69:=by decide +kernel
    have hh:=hle (x j) (hx.1 j)
    have :=hdom j
    omega
#print axioms rank1269_actual_menus19
end Erdos287
