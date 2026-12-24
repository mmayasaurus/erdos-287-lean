module
public import PacketCardThresholdMass
public import PacketResidualGeneral
@[expose] public section
namespace Erdos287
/-- A gap separator that is forbidden at both sites needs no actual
endpoint assumptions if the whole available mass on either side
is strictly below one. This is the cheap baseline screen. -/
theorem two_omission_mass_screen (xs L R : List Nat) (n : Nat)
    (hg : smallGaps xs) (hs : unitSum xs=1)
    (h0 : n∉xs) (h1 : n+1∉xs)
    (hL : ∀ d∈xs,d≤n→d∈L) (hR : ∀ d∈xs,n+1≤d→d∈R)
    (hmL : unitSum L<1) (hmR : unitSum R<1) : False := by
  have hn := smallGaps_nodup _ hg
  have hl : ∃ d∈xs,d≤n := by
    by_contra h
    have hc := rat_weighted_domination (fun d=>(1:Rat)/d) xs R hn
      (fun d hd=>hR d hd (by by_contra hn; exact h ⟨d,hd,by omega⟩))
      (fun d=>div_nonneg (by decide) (Nat.cast_nonneg d))
    change unitSum xs≤unitSum R at hc
    rw [hs] at hc
    exact (not_lt_of_ge hc) hmR
  have hr : ∃ d∈xs,n+1≤d := by
    by_contra h
    have hc := rat_weighted_domination (fun d=>(1:Rat)/d) xs L hn
      (fun d hd=>hL d hd (by by_contra hn; exact h ⟨d,hd,by omega⟩))
      (fun d=>div_nonneg (by decide) (Nat.cast_nonneg d))
    change unitSum xs≤unitSum L at hc
    rw [hs] at hc
    exact (not_lt_of_ge hc) hmL
  exact (interior_pair_present xs n hg hl hr).elim h0 h1

#print axioms two_omission_mass_screen
end Erdos287
