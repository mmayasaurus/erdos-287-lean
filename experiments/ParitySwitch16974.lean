module
public import ReusableModCount
@[expose] public section
namespace Erdos287
/-- The lower-row omitted cofactors in Rosa's 16974 example have
odd-even-odd pattern, which no single switch of allowed parity realizes. -/
theorem parity_no_single_switch (c : Nat) :
    ¬ ((11*599 < c → (11*599)%2=0) ∧
       (11*599 > c → (11*599)%2=1) ∧
       (12*599 < c → (12*599)%2=0) ∧
       (12*599 > c → (12*599)%2=1) ∧
       (13*599 < c → (13*599)%2=0) ∧
       (13*599 > c → (13*599)%2=1) ∧
       c≠11*599 ∧ c≠12*599 ∧ c≠13*599) := by omega
theorem parity_no_reverse_switch (c : Nat) :
    ¬ ((11*599 < c → (11*599)%2=1) ∧
       (11*599 > c → (11*599)%2=0) ∧
       (12*599 < c → (12*599)%2=1) ∧
       (12*599 > c → (12*599)%2=0) ∧
       (13*599 < c → (13*599)%2=1) ∧
       (13*599 > c → (13*599)%2=0) ∧
       c≠11*599 ∧ c≠12*599 ∧ c≠13*599) := by omega
#print axioms parity_no_single_switch
#print axioms parity_no_reverse_switch
end Erdos287
namespace Erdos287
def omit16974 : List Nat := (List.range' 3 6).map (1997*·) ++ [11,12,13,14,16,24,26].map (599*·)
theorem rosa_parity_witness :
    ((List.range' 3 6).filter (fun j=> !(omit16974.contains (1997*j))) |>.map (fun j => j^1995%1997)).sum %1997=0 ∧
    ((List.range' 10 19).filter (fun j=> !(omit16974.contains (599*j))) |>.map (fun j => j^597%599)).sum %599=0 := by decide +kernel
theorem rosa_parity_omissions_nonadjacent :
   omit16974.all (fun x => !(omit16974.contains (x+1))) = true := by decide +kernel
#print axioms rosa_parity_witness
#print axioms rosa_parity_omissions_nonadjacent
end Erdos287
