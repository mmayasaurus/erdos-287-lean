import XingGeneralTaggedCarrierNearFull
open Filter
open scoped Topology BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Three disjoint pairs of small tag primes allow a base avoiding
all six primes to select a pair that avoids any prescribed target
prime and any prescribed high contact prime. -/
theorem xing_three_tag_pair_choice (p q:ℕ):
    ∃ l r:ℕ,l.Prime∧r.Prime∧Odd l∧Odd r∧l≠r∧l*r≤256∧
      l≠p∧r≠p∧l≠q∧r≠q∧
      ((l=3∧r=5)∨(l=7∧r=11)∨(l=13∧r=17)) := by
  by_cases h1:p≠3∧p≠5∧q≠3∧q≠5
  · exact ⟨3,5,by decide,by decide,by decide,by decide,by decide,by decide,by tauto,by tauto,by tauto,by tauto,by simp⟩
  by_cases h2:p≠7∧p≠11∧q≠7∧q≠11
  · exact ⟨7,11,by decide,by decide,by decide,by decide,by decide,by decide,by tauto,by tauto,by tauto,by tauto,by simp⟩
  have h3:p≠13∧p≠17∧q≠13∧q≠17:=by omega
  exact ⟨13,17,by decide,by decide,by decide,by decide,by decide,by decide,by tauto,by tauto,by tauto,by tauto,by simp⟩

/-- A base avoiding the fixed six primes admits at least one pair
whose two tags also avoid the target row prime. -/
theorem xing_tag_pair_base_choice (m p:ℕ) (h3:¬3∣m) (h5:¬5∣m)
    (h7:¬7∣m) (h11:¬11∣m) (h13:¬13∣m) (h17:¬17∣m):
    ∃ l r:ℕ,l.Prime∧r.Prime∧Odd l∧Odd r∧l≠r∧l*r≤256∧l≠p∧r≠p∧¬l∣m∧¬r∣m∧
      ((l=3∧r=5)∨(l=7∧r=11)∨(l=13∧r=17)) := by
  obtain ⟨l,r,hl,hr,hlo,hro,hne,hprod,hlp,hrp,_,_,hpair⟩:=xing_three_tag_pair_choice p p
  refine ⟨l,r,hl,hr,hlo,hro,hne,hprod,hlp,hrp,?_,?_,hpair⟩
  · rcases hpair with h|h|h <;> rw [h.1] <;> assumption
  · rcases hpair with h|h|h <;> rw [h.2] <;> assumption

#print axioms xing_three_tag_pair_choice
#print axioms xing_tag_pair_base_choice
end Erdos287
