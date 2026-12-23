module
public import Compact31_1_8_f4
public import Compact71_5_11_f7
public import Compact83_4_10_f6
@[expose] public section
namespace Erdos287
def flags31 : List (Nat×Bool) := [(840,false), (420,false), (280,false), (210,true), (168,false), (140,false), (120,false), (105,false)]
theorem compact31_forced : ∀ x∈conditionalSums flags31, x.1%31=0 → x.1≤1023 := by
  intro x hx hr
  obtain ⟨u,hu,hle⟩:=compactMass_sound 31 (by decide) flags31 x hx
  rw [hr] at hu
  have he : compactMass 31 flags31 0 = some 1023 := by
    unfold flags31
    rw [Compact31_1_8_f4E8]
    decide +kernel
  rw [he] at hu
  simp at hu
  omega
#print axioms compact31_forced
def flags71 : List (Nat×Bool) := [(5544,false), (4620,false), (3960,true), (3465,false), (3080,false), (2772,false), (2520,false)]
theorem compact71_forced : ∀ x∈conditionalSums flags71, x.1%71=0 → x.1≤13277 := by
  intro x hx hr
  obtain ⟨u,hu,hle⟩:=compactMass_sound 71 (by decide) flags71 x hx
  rw [hr] at hu
  have he : compactMass 71 flags71 0 = some 13277 := by
    unfold flags71
    rw [Compact71_5_11_f7E7]
    decide +kernel
  rw [he] at hu
  simp at hu
  omega
#print axioms compact71_forced
def flags83 : List (Nat×Bool) := [(630,false), (504,false), (420,true), (360,false), (315,false), (280,false), (252,false)]
theorem compact83_forced : ∀ x∈conditionalSums flags83, x.1%83=0 → False := by
  intro x hx hr
  obtain ⟨u,hu,hle⟩:=compactMass_sound 83 (by decide) flags83 x hx
  rw [hr] at hu
  have he : compactMass 83 flags83 0 = none := by
    unfold flags83
    rw [Compact83_4_10_f6E7]
    decide +kernel
  rw [he] at hu
  simp at hu
#print axioms compact83_forced
end Erdos287
