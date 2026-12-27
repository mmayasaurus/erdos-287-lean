import Rank1670Blocks
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rank1670Diff (j:Fin 12):ℤ := ((rank1670Menu12 j).foldl
  (fun g d=>Int.gcd g (rank1670Weight d-rank1670Weight (rank1670Ref12 j))) 0:ℤ)

def strict1670GeomCheck (I:List (Fin 12)) (v:List ℕ) (G:ℤ) : Bool :=
  decide (I.length=v.length ∧
    (∀ j∈Finset.univ\I.toFinset,∀ d∈rank1670Menu12 j,
      G∣rank1670Weight d-rank1670Weight (rank1670Ref12 j)) ∧
    (List.zip I v).all (fun (j,d)=>decide (d∈rank1670Menu12 j)) = true ∧
    ((List.zip I v).zip (List.zip I v).tail).all
      (fun ((i,x),(j,y))=>decide (x+2*(j.val-i.val)≤y)) = true ∧
    G∣rank1670Target-(∑ j∈Finset.univ\I.toFinset,rank1670Weight (rank1670Ref12 j))-
      (v.map rank1670Weight).sum)
#print axioms rank1670Diff
end Erdos287
