module
public import AnchorRunnerChain
public import AnchorSparseCertificate
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0

theorem anchor_runner_24_167 (ys : List Nat) (h : Counterexample (24::ys))
    (hmax : ∀ d∈24::ys,d≤167) (hm : (24::ys).getLast (by simp)=167) : False := by
  let xs := 24::ys
  have hb : 167∈xs := hm ▸ List.getLast_mem (by simp [xs])
  obtain ⟨h121,h125,h128⟩ := anchor168_omissions xs h (fun d hd=>(hmax d hd).trans (by decide))
  have hg := h.2.2.1
  have hforce (n : Nat) (hn : n∉xs) (hl : 24<n-1) (hu : n+1<167) :
      n-1∈xs ∧ n+1∈xs :=
    interior_omission_forces_neighbors xs n (by omega) hg hn ⟨24,by simp [xs],hl⟩ ⟨167,hb,hu⟩
  have h1 := hforce 121 h121 (by decide) (by decide)
  have h2 := hforce 125 h125 (by decide) (by decide)
  have h3 := hforce 128 h128 (by decide) (by decide)
  have hp : ∀ d∈xs,0<d := fun d hd=>by have := h.2.1 d hd;omega
  have he : unitSum xs=1 := (unitSum_one_iff _ hp).mpr h.2.2.2
  have hs : ∀ d∈[24,120,122,124,126,127,129,167],d∈xs := by
    intro d hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [xs]
    · exact h1.1
    · exact h1.2
    · exact h2.1
    · exact h2.2
    · exact h3.1
    · exact h3.2
    · exact hb
  exact anchor_chain_runner_excludes 24 167 [120,122,124,126,127,129,167] ys (1/166)
    (by decide +kernel) (by decide) (by decide) hs hp hg (by decide) hm (by norm_num [allFreeIncrementGE,runnerIncrement]) he (by decide +kernel) (by decide +kernel)
#print axioms anchor_runner_24_167
end Erdos287
