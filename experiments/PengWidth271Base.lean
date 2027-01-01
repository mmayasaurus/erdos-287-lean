import PengWidth64CRTFixture
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def peng271Pairs (s:List ℕ):List (ℕ×ℕ):=(s.flatMap fun a=>s.map fun b=>(a,b)).filter (fun e=>e.1<e.2)
def peng271Good (s:List ℕ):Bool :=
  (s.all fun a=>s.all fun b=>a≤b+271) &&
  (peng271Pairs s).all fun i=>(peng271Pairs s).all fun j=>
    i.1%(Nat.gcd (i.2-i.1) (j.2-j.1))=j.1%(Nat.gcd (i.2-i.1) (j.2-j.1))
def peng271Pool (c:ℕ):List ℕ:=(List.range 415).filter fun n=>n%2^(c+1)=(143+2^c)%2^(c+1)
def peng271Step (states:List (List ℕ)) (c:ℕ):List (List ℕ):=
  states.flatMap fun s=>
    (if 9≤s.length+c then [s] else []) ++
    (((peng271Pool c).map fun n=>n::s).filter peng271Good)
def peng271Stage7:List (List ℕ):=[[143, 271], [143, 399], [143, 271, 399]]
end Erdos287
