module
public import AnchorSparseCertificate
@[expose] public section
namespace Erdos287
set_option maxHeartbeats 0
theorem anchor51_363_exclusion (ys : List Nat) (h : Counterexample (51::ys))
    (hmax : ∀ d∈51::ys,d≤363) (hM : 363∈51::ys) : False := by
  let xs := 51::ys
  have hn := smallGaps_nodup xs h.2.2.1
  have hp : ∀ d∈xs,0<d := fun d hd=>by have := h.2.1 d hd;omega
  have he : unitSum xs=1 := (unitSum_one_iff _ hp).mpr h.2.2.2
  have h2 : ∀ d∈xs, ¬2^(7+1)∣d := by
    refine absent_of_bounded_multiples 2 7 1 1 xs (by decide) (by intro r hr hr1 hr2; rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hr with h|h <;> omega) hn hp h.2.2.2 ?_ (by decide) (by decide)
    intro d hd
    have := hmax d hd
    norm_num
    omega
  have h3 : ∀ d∈xs, ¬3^(4+1)∣d := by
    refine absent_of_bounded_multiples 3 4 1 1 xs (by decide) (by intro r hr hr1 hr2; rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hr with h|h <;> omega) hn hp h.2.2.2 ?_ (by decide) (by decide)
    intro d hd
    have := hmax d hd
    norm_num
    omega
  have h5 : ∀ d∈xs, ¬5^(2+1)∣d := by
    refine absent_of_bounded_multiples 5 2 2 2 xs (by decide) (by intro r hr hr1 hr2; rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hr with h|h <;> omega) hn hp h.2.2.2 ?_ (by decide) (by decide)
    intro d hd
    have := hmax d hd
    norm_num
    omega
  have h7 : ∀ d∈xs, ¬7^(2+1)∣d := by
    refine absent_of_bounded_multiples 7 2 1 1 xs (by decide) (by intro r hr hr1 hr2; rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp hr with h|h <;> omega) hn hp h.2.2.2 ?_ (by decide) (by decide)
    intro d hd
    have := hmax d hd
    norm_num
    omega
  have h13 : ∀ d∈xs, ¬13^(1+1)∣d := by
    refine absent_of_bounded_multiples 13 1 2 2 xs (by decide) (by intro r hr hr1 hr2; rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp hr with h|h <;> omega) hn hp h.2.2.2 ?_ (by decide) (by decide)
    intro d hd
    have := hmax d hd
    norm_num
    omega
  have h17 : ∀ d∈xs, ¬17^(1+1)∣d := by
    refine absent_of_bounded_multiples 17 1 1 1 xs (by decide) (by intro r hr hr1 hr2; rcases (Nat.dvd_prime (by decide : Nat.Prime 17)).mp hr with h|h <;> omega) hn hp h.2.2.2 ?_ (by decide) (by decide)
    intro d hd
    have := hmax d hd
    norm_num
    omega
  have h19 : ∀ d∈xs, ¬19^(1+1)∣d := by
    refine absent_of_bounded_multiples 19 1 1 1 xs (by decide) (by intro r hr hr1 hr2; rcases (Nat.dvd_prime (by decide : Nat.Prime 19)).mp hr with h|h <;> omega) hn hp h.2.2.2 ?_ (by decide) (by decide)
    intro d hd
    have := hmax d hd
    norm_num
    omega
  have hF : ∀ d∈[125, 169, 243, 250, 256, 289, 338, 343, 361],d∉xs := by
    intro d hd hdx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h5 125 hdx (by decide)
    · exact h13 169 hdx (by decide)
    · exact h3 243 hdx (by decide)
    · exact h5 250 hdx (by decide)
    · exact h2 256 hdx (by decide)
    · exact h17 289 hdx (by decide)
    · exact h13 338 hdx (by decide)
    · exact h7 343 hdx (by decide)
    · exact h19 361 hdx (by decide)
  exact anchor_exclusion_from_omissions 51 363 [124, 126, 168, 170, 242, 244, 249, 251, 255, 257, 288, 290, 337, 339, 342, 344, 360, 362, 363] [125, 169, 243, 250, 256, 289, 338, 343, 361] ys (by decide) hM
    (by decide) hF (by decide) (by decide) hp h.2.2.1 he (by decide +kernel)
#print axioms anchor51_363_exclusion
end Erdos287
