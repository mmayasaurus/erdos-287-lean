module
public import AnchorMassMinimum
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
theorem anchor168_omissions (xs : List Nat) (h : Counterexample xs)
    (hmax : ∀ d∈xs,d≤168) : 121∉xs ∧ 125∉xs ∧ 128∉xs := by
  obtain ⟨_,hp,hg,he⟩ := h
  have hn := smallGaps_nodup xs hg
  have hpos : ∀ d∈xs,0<d := fun d hd=>by have := hp d hd;omega
  have absent (p t : Nat) (hprime : p.Prime) (hle : 168<2*p^(t+1)) :
      ∀ d∈xs, ¬p^(t+1)∣d := by
    refine absent_of_bounded_multiples p t 1 1 xs hprime.one_lt (fun r hr hr1 hr2=> ?_) hn hpos he ?_ ?_ ?_
    · rcases (Nat.dvd_prime hprime).mp hr with h|h <;> omega
    · intro d hd
      have := hmax d hd
      simpa using this.trans_lt hle
    · simp [List.range']
    · simpa [List.range'] using hprime.one_lt
  refine ⟨?_,?_,?_⟩
  · intro h; exact absent 11 1 (by decide) (by decide) 121 h (by decide)
  · intro h; exact absent 5 2 (by decide) (by decide) 125 h (by decide)
  · intro h; exact absent 2 6 (by decide) (by decide) 128 h (by decide)

theorem anchor168_neighbors (xs : List Nat) (h : Counterexample xs)
    (hmax : ∀ d∈xs,d≤168) (ha : 24∈xs) (hb : 168∈xs) :
    120∈xs ∧ 122∈xs ∧ 124∈xs ∧ 126∈xs ∧ 127∈xs ∧ 129∈xs := by
  obtain ⟨h121,h125,h128⟩ := anchor168_omissions xs h hmax
  have hg := h.2.2.1
  have force (n : Nat) (hn : n∉xs) (hl : 24<n-1) (hu : n+2<168) :
      n-1∈xs ∧ n+1∈xs := by
    constructor
    · by_contra hh
      apply no_internal_two_omissions xs (n-1) hg ⟨24,ha,hl⟩ ⟨168,hb,by omega⟩ hh
      rwa [show n-1+1=n by omega]
    · by_contra hh
      exact no_internal_two_omissions xs n hg ⟨24,ha,by omega⟩ ⟨168,hb,by omega⟩ hn hh
  have h1 := force 121 h121 (by decide) (by decide)
  have h2 := force 125 h125 (by decide) (by decide)
  have h3 := force 128 h128 (by decide) (by decide)
  exact ⟨h1.1,h1.2,h2.1,h2.2,h3.1,h3.2⟩

theorem anchor168_exact_mass :
    anchorMinMass 24 120+anchorMinMass 120 122+anchorMinMass 122 124+
    anchorMinMass 124 126+anchorMinMass 126 127+anchorMinMass 127 129+
    anchorMinMass 129 168-(1:ℚ)/120-1/122-1/124-1/126-1/127-1/129>1 := by decide +kernel
#print axioms anchor168_omissions
#print axioms anchor168_neighbors
#print axioms anchor168_exact_mass
end Erdos287
