import RankGreedyCertificate
import ComplementaryRankPair
import RankMenuAdjacency
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open GreedyPrefixPack

def rank1670D:ℕ:=79211881234889091923261227200
def rank1670Target:ℤ:=27844734041235802258231429617
def rank1670Allowed:List ℕ:=[17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 39, 45, 49, 50, 51, 55, 56, 57, 63, 64, 65, 69]
def rank1670U:Finset ℕ:=rank1670Allowed.toFinset
def rank1670Weight (d:ℕ):ℤ:=((rank1670D/(max 1 d):ℕ):ℤ)

/-- Earliest rank sequence with candidate d imposed at rank r.
If no site fits, the sentinel 100 propagates forward. -/
def rank1670Lo (r d:ℕ):ℕ→ℕ
  | 0 => if r=0 then d else 17
  | j+1 => if j+1=r then max d (rank1670Lo r d j+2)
    else rank1670Allowed.find? (fun y=>rank1670Lo r d j+2≤y) |>.getD 100

theorem rank1670Weight_antitone:Antitone rank1670Weight := by
  intro x y h
  unfold rank1670Weight
  exact_mod_cast Nat.div_le_div_left (max_le_max_left 1 h) (by omega : 0<max 1 x)

theorem rank1670_lo_first (r:Fin 20) (d:ℕ) (hd:d∈rank1670U):
    ∀ y∈rank1670U,(r.val=0→y=d)→ rank1670Lo r.val d 0≤y := by
  unfold rank1670Lo
  intro y hy h
  split
  · rw [h ‹_›]
  · have hh:∀ y∈rank1670U,17≤y:=by decide +kernel
    exact hh y hy

/-- All rank-local lower bounds are verified by finite arithmetic
over 19 ranks and 35 allowed sites. -/
def rank1670Next (z:ℕ):ℕ:=
  (rank1670Allowed.find? (fun y=>z+2≤y)).getD 100

theorem rank1670_next_small :
    ∀ z:Fin 80,∀ y∈rank1670U,z.val+2≤y →  rank1670Next z.val≤y := by decide +kernel

theorem rank1670_next_lower (z y:ℕ) (hy:y∈rank1670U) (hz:z+2≤y):
    rank1670Next z≤y := by
  have hb:∀ y∈rank1670U,y≤70:=by decide +kernel
  exact rank1670_next_small ⟨z,by have :=hb y hy;omega⟩ y hy hz

theorem rank1670_lo_step_finite (r:Fin 20) (d:ℕ) (hd:d∈rank1670U)
    (j:Fin 20) (hj:0<j.val) (y:ℕ) (hy:y∈rank1670U)
    (hprev:rank1670Lo r.val d (j.val-1)+2≤y) (he:j.val=r.val→y=d):
      rank1670Lo r.val d j.val≤y := by
  have hje:j.val=(j.val-1)+1:=by omega
  conv_lhs => rw [hje]
  simp only [rank1670Lo]
  by_cases h:j.val=r.val
  · rw [if_pos (by omega : j.val-1+1=r.val)]
    exact max_le (by rw [he h]) hprev
  · rw [if_neg (by omega : j.val-1+1≠r.val)]
    exact rank1670_next_lower _ y hy hprev


theorem rank1670_lo_bound (h:ℕ) (hh:h≤20) (r:Fin h) (d:ℕ) (hd:d∈rank1670U)
    (x:Fin h→ℕ) (hx:pack rank1670U h x) (he:x r=d) :
    ∀ j:Fin h,rank1670Lo r.val d j.val≤x j := by
  apply rank_lower_certificate rank1670U h x hx (rank1670Lo r.val d) r.val d r.isLt he
  · exact rank1670_lo_first ⟨r.val,by omega⟩ d hd
  · intro j hj hj0 y hy hprev heq
    exact rank1670_lo_step_finite ⟨r.val,by omega⟩ d hd ⟨j,by omega⟩ hj0 y hy hprev heq




end Erdos287
