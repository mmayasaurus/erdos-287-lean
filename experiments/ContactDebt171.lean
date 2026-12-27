import ContactMassDebt
import HighRowMassCascade
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def debt171Rows:Finset ℕ := {17,19,23,29,31}
def debt171Sites:Finset ℕ := {92,93,57,58,115,116,152,153,68,69,170,171}
def debt171Edges:Finset ℕ := {92,57,115,152,68,170}
def debt171Cofactors (p:ℕ):Finset ℕ := Finset.Icc ((26+p-1)/p) (171/p)
def debt171Grid (p:ℕ):ℕ := (debt171Cofactors p).lcm id
def debt171Menu (p:ℕ):Finset (Finset ℕ) :=
  (debt171Cofactors p).powerset.filter (fun A=>p∣∑ j∈A,debt171Grid p/j)
def debt171Mass (p:ℕ) (A:Finset ℕ):ℚ:=∑ j∈A,(1:ℚ)/(p*j:ℕ)
def debt171Count (p:ℕ) (A:Finset ℕ):ℚ:=((A.filter (fun j=>p*j∈debt171Sites)).card:ℚ)
def debt171Alpha(p:ℕ):ℚ:=if p=17 then 1/9 else 0
def debt171Target:ℚ:=163/2520

theorem debt171_local (p:ℕ) (hp:p∈debt171Rows) (A:Finset ℕ) (hA:A∈debt171Menu p):
    debt171Count p A≤debt171Alpha p+85*debt171Mass p A:=by
  have hp':p=17∨p=19∨p=23∨p=29∨p=31:=by simpa [debt171Rows] using hp
  rcases hp' with rfl|rfl|rfl|rfl|rfl
  · exact (show ∀ T∈debt171Menu 17,debt171Count 17 T≤debt171Alpha 17+85*debt171Mass 17 T from by decide +kernel) A hA
  · exact (show ∀ T∈debt171Menu 19,debt171Count 19 T≤debt171Alpha 19+85*debt171Mass 19 T from by decide +kernel) A hA
  · exact (show ∀ T∈debt171Menu 23,debt171Count 23 T≤debt171Alpha 23+85*debt171Mass 23 T from by decide +kernel) A hA
  · exact (show ∀ T∈debt171Menu 29,debt171Count 29 T≤debt171Alpha 29+85*debt171Mass 29 T from by decide +kernel) A hA
  · exact (show ∀ T∈debt171Menu 31,debt171Count 31 T≤debt171Alpha 31+85*debt171Mass 31 T from by decide +kernel) A hA

theorem debt171_dual_exclusion (A:ℕ→Finset ℕ) (hA:∀ p∈debt171Rows,A p∈debt171Menu p)
    (ht:∑ p∈debt171Rows,debt171Mass p (A p)=debt171Target)
    (hc:6≤∑ p∈debt171Rows,debt171Count p (A p)):False:=by
  apply contact_mass_dual_exclusion debt171Rows (fun p=>debt171Count p (A p))
    (fun p=>debt171Mass p (A p)) debt171Alpha 85 6 debt171Target hc ht
    (fun p hp=>debt171_local p hp (A p) (hA p hp))
  decide +kernel

def debt171MassWitness (p:ℕ):Finset ℕ :=
  if p=17 then {5,8,10} else if p=19 then {2,7,9} else ∅
def debt171ContactWitness (p:ℕ):Finset ℕ :=
  if p=17 then {2,4,5,7} else if p=19 then {2,3,4,8,9}
  else if p=29 then {1,4,5} else if p=31 then {2,3,5} else ∅
def debt171Selected (A:ℕ→Finset ℕ):Finset ℕ :=
    debt171Rows.biUnion (fun p=>(A p).image (fun j=>p*j))
theorem debt171_mass_witness :
    (∀ p∈debt171Rows,debt171MassWitness p∈debt171Menu p) ∧
      (∑ p∈debt171Rows,debt171Mass p (debt171MassWitness p))=debt171Target:=by decide +kernel
theorem debt171_contact_witness :
    (∀ p∈debt171Rows,debt171ContactWitness p∈debt171Menu p) ∧
    ∀ i∈debt171Edges,i∈debt171Selected debt171ContactWitness∨i+1∈debt171Selected debt171ContactWitness:=by decide +kernel
theorem debt171_plain_cost_passes :
    (∑ i∈debt171Edges,(1:ℚ)/(i+1:ℕ))≤debt171Target:=by decide +kernel
#print axioms debt171_local
#print axioms debt171_dual_exclusion
#print axioms debt171_mass_witness
#print axioms debt171_contact_witness
#print axioms debt171_plain_cost_passes
end Erdos287
