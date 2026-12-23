module
public import RowPropagationFixture
@[expose] public section
namespace Erdos287
/-- Exact enumeration of all 2^5 cofactor subsets for the 17 row. -/
theorem row17_weight_patterns :
    ∀ a b c d e : Bool,
    17 ∣ ((if a then 60 else 0)+(if b then 30 else 0)+(if c then 20 else 0)+
      (if d then 15 else 0)+(if e then 12 else 0) : Nat) →
    [a,b,c,d,e] ∈ [[false,false,false,false,false],[true,true,false,false,true]] := by
  decide +kernel

theorem row13_weight_patterns :
    ∀ a b c d e f : Bool,
    13 ∣ ((if a then 210 else 0)+(if b then 140 else 0)+(if c then 105 else 0)+
      (if d then 84 else 0)+(if e then 70 else 0)+(if f then 60 else 0) : Nat) →
    [a,b,c,d,e,f] ∈ [[false,false,false,false,false,false],
       [true,true,true,false,false,false],
       [true,false,false,true,true,false],
       [true,true,false,true,false,true],
       [false,false,false,false,true,true],
       [true,true,true,false,true,true]] := by
  decide +kernel

theorem three_row_weight_contradiction (b : Nat→Bool)
    (h2 : 2∣(if b 64 then 1 else 0 : Nat))
    (h17 : 17 ∣ ((if b 17 then 60 else 0)+(if b 34 then 30 else 0)+
      (if b 51 then 20 else 0)+(if b 68 then 15 else 0)+(if b 85 then 12 else 0) : Nat))
    (h13 : 13 ∣ ((if b 26 then 210 else 0)+(if b 39 then 140 else 0)+
      (if b 52 then 105 else 0)+(if b 65 then 84 else 0)+
      (if b 78 then 70 else 0)+(if b 91 then 60 else 0) : Nat))
    (hg : ∀ n,b n=true ∨ b (n+1)=true) : False := by
  apply propagated_three_row_17_100 b _ _ _ hg
  · have hh : ∀ v : Bool,2∣(if v then 1 else 0 : Nat) → v=false := by decide
    simp [rowAllowed,hh _ h2]
  · exact row17_weight_patterns _ _ _ _ _ h17
  · exact row13_weight_patterns _ _ _ _ _ _ h13

#print axioms three_row_weight_contradiction
end Erdos287
