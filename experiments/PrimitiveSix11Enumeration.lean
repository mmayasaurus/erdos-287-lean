import PrimitiveSix11
open scoped BigOperators
namespace PrimitiveSix11Enumeration
set_option maxRecDepth 100000
set_option maxHeartbeats 0
/-! A computational independent control: sorted multisets of six
nonzero mod-11 residues, multiplicity ≤2. If total is zero, some
nonempty proper subset has zero sum. -/
def maskSum (m : ℕ) (L : List ℕ) : ℕ :=
    (L.zipIdx.map fun (a,i)=>if m.testBit i then a else 0).sum
def bad (L : List ℕ) : Bool :=
    decide (L.sum%11=0) && ((List.range' 1 62).all fun m=>decide (maskSum m L%11≠0))
def candidates : List (List ℕ) :=
    (List.range' 1 10).flatMap fun a =>
    (List.range' a (11-a)).flatMap fun b =>
    (List.range' b (11-b)).flatMap fun c =>
    (List.range' c (11-c)).flatMap fun d =>
    (List.range' d (11-d)).flatMap fun e =>
    (List.range' e (11-e)).map fun f=>[a,b,c,d,e,f]
def bounded (L : List ℕ) : Bool := L.all (fun n=>decide (L.count n≤2))
theorem no_bad_multiset : (candidates.filter (fun L=>bounded L && bad L))=[] := by decide +kernel
#print axioms no_bad_multiset
end PrimitiveSix11Enumeration
