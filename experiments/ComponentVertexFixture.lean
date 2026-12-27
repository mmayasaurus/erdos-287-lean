import ComponentLabelsVertex
open scoped BigOperators
namespace Erdos287

/-- The six fractional sites in the two-run fixture represent
only two free directions. A single exact equality cannot make
the strictly fractional fixture a vertex. -/
def twoRunLabels (j:Fin 9):Option (Fin 2):=
  if j.val=0∨j.val=5∨j.val=8 then none else
  if j.val<5 then some 0 else some 1
def twoRunSign (j:Fin 9):ℚ:=if j.val=2∨j.val=4∨j.val=7 then -1 else 1
def twoRunRep (k:Fin 2):Fin 9:=if k=0 then 1 else 6
def twoRunHalf (j:Fin 9):ℚ:=runFixtureX (1/2) (1/2) j.val
def twoRunWeights (_:Fin 1) (j:Fin 9):ℚ:=(runFixtureW j.val:ℚ)

theorem two_run_one_equality_not_vertex :
    ¬(∀ y z:Fin 9→ℚ,
      (∀ j,0≤y j∧y j≤1∧0≤z j∧z j≤1)→
      (∀ i j:Fin 9,i.val+1=j.val→1≤y i+y j∧1≤z i+z j)→
      (∀ i:Fin 1,(∑ j:Fin 9,twoRunWeights i j*y j)=(∑ j:Fin 9,twoRunWeights i j*twoRunHalf j))→
      (∀ i:Fin 1,(∑ j:Fin 9,twoRunWeights i j*z j)=(∑ j:Fin 9,twoRunWeights i j*twoRunHalf j))→
      (∀ j,twoRunHalf j=(y j+z j)/2)→ y=z):=by
  intro h
  have hbad:=labeled_component_vertex_bound 9 1 2 twoRunHalf twoRunWeights twoRunLabels twoRunSign twoRunRep
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h
  omega
#print axioms two_run_one_equality_not_vertex
end Erdos287
