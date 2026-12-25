import ProjectedFive625
namespace ProjectedFive625
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def bit (m i : ℕ) : ℕ := m/2^i%2
def rowOK17 (n : ℕ) : Bool := decide ((16*bit n 0+10*bit n 4+6*bit n 5)%17=16)
def rowOK13 (n : ℕ) : Bool := decide ((11*bit n 0+7*bit n 1+4*bit n 6)%13=11)
def rowOK23 (n : ℕ) : Bool := decide ((13*bit n 1+21*bit n 2+8*bit n 7)%23=21)
def rowOK19 (n : ℕ) : Bool := decide ((10*bit n 2+16*bit n 3+13*bit n 8)%19=10)
def rowOK31 (n : ℕ) : Bool := decide ((7*bit n 3+6*bit n 4+1*bit n 9)%31=7)
def survives (skipP n : ℕ) : Bool := (skipP==17 || rowOK17 n) && (skipP==13 || rowOK13 n) && (skipP==23 || rowOK23 n) && (skipP==19 || rowOK19 n) && (skipP==31 || rowOK31 n)
theorem drop17 : (List.range 1024).filter (survives 17)=[458, 490, 533, 565] := by decide +kernel
#print axioms drop17
theorem drop13 : (List.range 1024).filter (survives 13)=[395, 459, 564, 628] := by decide +kernel
#print axioms drop13
theorem drop23 : (List.range 1024).filter (survives 23)=[265, 393, 630, 758] := by decide +kernel
#print axioms drop23
theorem drop19 : (List.range 1024).filter (survives 19)=[13, 269, 754, 1010] := by decide +kernel
#print axioms drop19
theorem drop31 : (List.range 1024).filter (survives 31)=[5, 506, 517, 1018] := by decide +kernel
#print axioms drop31
end ProjectedFive625
