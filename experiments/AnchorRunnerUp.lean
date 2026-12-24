module
public import AnchorGreedyFeasible
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

def runnerIncrement (a b : Nat) : ℚ :=
  if (b-a)%2=0 then 1/((b-1:Nat):ℚ)
  else 1/(((b-2:Nat):ℚ)*((b-1:Nat):ℚ))

theorem unitSum_cons_explicit (a : Nat) (xs : List Nat) :
    unitSum (a::xs) = 1/(a:ℚ)+unitSum xs := by rfl

theorem anchor_min_step (a b : Nat) (hab : a+2≤b) :
    anchorMinMass a b = 1/(a:ℚ)+anchorMinMass (a+2) b := by
  rw [←anchor_greedy_mass a b,anchor_greedy_step a b hab,unitSum_cons_explicit,anchor_greedy_mass]

theorem anchor_min_equal (a : Nat) : anchorMinMass a a=1/(a:ℚ) := by
  simp [anchorMinMass]

theorem anchor_min_one (a : Nat) : anchorMinMass a (a+1)=1/(a:ℚ)+1/((a+1:Nat):ℚ) := by
  have h : (a+1-a+1)/2=1 := by omega
  simp [anchorMinMass,h]

theorem runner_increment_step (a b : Nat) (hab : a+2≤b) :
    runnerIncrement a b=runnerIncrement (a+2) b := by
  unfold runnerIncrement
  rw [show (b-a)%2=(b-(a+2))%2 by omega]

/-- A first unit step instead of a double step costs at least
the terminal runner-up increment, independent of the departure point. -/
theorem anchor_first_departure_cost (a b : Nat) (ha : 0<a) (hab : a+2≤b) :
    runnerIncrement a b ≤ anchorMinMass (a+1) b-anchorMinMass (a+2) b := by
  by_cases h : a+4≤b
  · have hh := anchor_first_departure_cost (a+2) b (by omega) h
    rw [←runner_increment_step a b hab] at hh
    rw [anchor_min_step (a+1) b (by omega),anchor_min_step (a+2) b h]
    have hx : (1:ℚ)/((a+2:Nat):ℚ)≤1/((a+1:Nat):ℚ) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      push_cast
      linarith
    linarith
  · have hcase : b=a+2 ∨ b=a+3 := by omega
    rcases hcase with rfl|rfl
    · rw [show a+2=a+1+1 by omega,anchor_min_one,show a+1+1=a+2 by omega,anchor_min_equal]
      unfold runnerIncrement
      rw [show (a+2-a)%2=0 by omega,if_pos rfl,show a+2-1=a+1 by omega]
      linarith
    · rw [show a+3=a+2+1 by omega,anchor_min_step (a+1) (a+2+1) (by omega),anchor_min_equal,anchor_min_one]
      unfold runnerIncrement
      rw [show (a+2+1-a)%2=1 by omega,if_neg (by decide : (1:Nat)≠0)]
      rw [show a+2+1-2=a+1 by omega,show a+2+1-1=a+2 by omega]
      push_cast
      have hh : (1:ℚ)/((a:ℚ)+1)-1/((a:ℚ)+2)=1/(((a:ℚ)+1)*((a:ℚ)+2)) := by field_simp <;> ring
      rw [show (a:ℚ)+1+2=(a:ℚ)+2+1 by ring]
      linarith
termination_by b-a
decreasing_by omega

theorem anchor_runner_lower (a b : Nat) (ys : List Nat) (ha : 0<a)
    (hp : ∀ d∈a::ys,0<d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b) :
    a::ys=anchorGreedy a b ∨
      anchorMinMass a b+runnerIncrement a b≤unitSum (a::ys) := by
  induction ys generalizing a with
  | nil =>
    left
    have h : a=b := by simpa using hm
    subst b
    simp [anchorGreedy]
  | cons c zs ih =>
    obtain ⟨hac,hgap,hrest⟩ := hg
    have hc : 0<c := ha.trans hac
    have hbmem : b∈c::zs := by
      have h : (c::zs).getLast (by simp)=b := by simpa using hm
      exact h ▸ List.getLast_mem (by simp)
    have hcb : c≤b := by
      rcases List.mem_cons.mp hbmem with rfl|hh
      · exact le_rfl
      · exact ((List.pairwise_cons.mp (smallGaps_ordered _ hrest)).1 _ hh).le
    have hcase : c=a+1 ∨ c=a+2 := by omega
    rcases hcase with rfl|rfl
    · by_cases he : b=a+1
      · have hz : zs=[] := by
          cases zs with
          | nil => rfl
          | cons z zs' =>
            have hh : (z::zs').getLast (by simp)=a+1 := by simpa using hm.trans he
            have hz' : a+1∈z::zs' := hh ▸ List.getLast_mem (by simp)
            exact (lt_irrefl _ ((List.pairwise_cons.mp (smallGaps_ordered _ hrest)).1 _ hz')).elim
        subst zs
        rw [he]
        left
        unfold anchorGreedy
        rw [show (a+1-a+1)/2=1 by omega]
        simp
      · right
        have h2 : a+2≤b := by omega
        have hh := anchor_first_departure_cost a b ha h2
        have hl := anchor_min_mass_lower (a+1) b zs hc (fun d hd=>hp d (by simp [hd])) hrest (by simpa using hm)
        rw [anchor_min_step a b h2,unitSum_cons_explicit]
        linarith
    · have h2 : a+2≤b := hcb
      rcases ih (a+2) hc (fun d hd=>hp d (by simp [hd])) hrest (by simpa using hm) with h|h
      · left
        rw [anchor_greedy_step a b h2,←h]
      · right
        rw [anchor_min_step a b h2,runner_increment_step a b h2,unitSum_cons_explicit]
        linarith

/-- The lower bound is attained at the final possible departure
from the greedy path. -/
theorem anchor_runner_attained (a b : Nat) (ha : 0<a) (hab : a+2≤b) :
    ∃ ys : List Nat, smallGaps (a::ys) ∧ (a::ys).getLast (by simp)=b ∧
      (∀ d∈a::ys,0<d) ∧ unitSum (a::ys)=anchorMinMass a b+runnerIncrement a b := by
  by_cases h : a+4≤b
  · obtain ⟨ys,hg,hm,hp,he⟩ := anchor_runner_attained (a+2) b (by omega) h
    refine ⟨(a+2)::ys,⟨by omega,le_rfl,hg⟩,by simpa using hm,?_,?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl|hd
      · exact ha
      · exact hp d hd
    · rw [anchor_min_step a b hab,runner_increment_step a b hab,unitSum_cons_explicit,he]
      ring
  · have hcase : b=a+2 ∨ b=a+3 := by omega
    rcases hcase with rfl|rfl
    · refine ⟨[a+1,a+2],?_,by simp,?_,?_⟩
      · simp [smallGaps]
      · intro d hd; simp at hd; rcases hd with rfl|rfl|rfl <;> omega
      · rw [anchor_min_step a (a+2) (by omega),anchor_min_equal]
        simp [runnerIncrement,show (a+2-a)%2=0 by omega,show a+2-1=a+1 by omega,unitSum_cons_explicit,unitSum]
        ring
    · refine ⟨[a+1,a+3],?_,by simp,?_,?_⟩
      · simp [smallGaps]
      · intro d hd; simp at hd; rcases hd with rfl|rfl|rfl <;> omega
      · rw [anchor_min_step a (a+3) (by omega),show a+3=a+2+1 by omega,anchor_min_one]
        unfold runnerIncrement
        rw [show (a+2+1-a)%2=1 by omega,if_neg (by decide : (1:Nat)≠0)]
        rw [show a+2+1-2=a+1 by omega,show a+2+1-1=a+2 by omega]
        simp [unitSum,Nat.cast_add]
        field_simp <;> ring
termination_by b-a
decreasing_by omega

theorem anchor_runner_excludes (a b : Nat) (ys : List Nat) (ha : 0<a)
    (hp : ∀ d∈a::ys,0<d) (hg : smallGaps (a::ys))
    (hm : (a::ys).getLast (by simp)=b) (he : unitSum (a::ys)=1)
    (hl : anchorMinMass a b<1) (hu : 1<anchorMinMass a b+runnerIncrement a b) : False := by
  rcases anchor_runner_lower a b ys ha hp hg hm with h|h
  · rw [h,anchor_greedy_mass] at he
    linarith
  · rw [he] at h
    linarith

theorem runner_fixture_2_6 (ys : List Nat) (hp : ∀ d∈2::ys,0<d)
    (hg : smallGaps (2::ys)) (hm : (2::ys).getLast (by simp)=6)
    (he : unitSum (2::ys)=1) : False :=
  anchor_runner_excludes 2 6 ys (by decide) hp hg hm he (by decide +kernel) (by decide +kernel)

theorem runner_fixture_6_36 (ys : List Nat) (hp : ∀ d∈6::ys,0<d)
    (hg : smallGaps (6::ys)) (hm : (6::ys).getLast (by simp)=36)
    (he : unitSum (6::ys)=1) : False :=
  anchor_runner_excludes 6 36 ys (by decide) hp hg hm he (by decide +kernel) (by decide +kernel)

#print axioms anchor_runner_attained
#print axioms anchor_runner_excludes
#print axioms runner_fixture_2_6
#print axioms runner_fixture_6_36
#print axioms anchor_first_departure_cost
#print axioms anchor_runner_lower
end Erdos287
