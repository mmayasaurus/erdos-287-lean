module
public import Compact31_1_8_f5
public import Compact31_10_27
@[expose] public section
namespace Erdos287
def fixtureFlags31 : List (Nat×Bool) := (List.range' 1 8).map (fun j=>(840/j,j==5))
theorem forced31_mass : ∀ x∈conditionalSums fixtureFlags31,x.1%31=0 → x.1≤1953 := by
  intro x hx hr
  obtain ⟨u,hu,hle⟩:=compactMass_sound 31 (by decide) fixtureFlags31 x hx
  rw [hr] at hu
  have he : compactMass 31 fixtureFlags31 0 = some 1953 := by
    change compactMass 31 [(840,false),(420,false),(280,false),(210,false),(168,true),(140,false),(120,false),(105,false)] 0=some 1953
    rw [Compact31_1_8_f5E8]
    decide +kernel
  rw [he] at hu
  simp at hu
  omega
#print axioms forced31_mass
end Erdos287
