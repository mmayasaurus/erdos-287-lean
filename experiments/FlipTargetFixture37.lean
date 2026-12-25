module
public import FlipTargetMoments
@[expose] public section
namespace Erdos287
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def target37Omit : List Nat := [121,125,127,130,132,134,136,138,142,145,148,150,152,158,161,164,166,168,171,174,179,182,185,188,193,198,200,202,204,206,209,211,215,217,219,222,225,228,231,234,236,242,246,248,252,256,259,266,272,276,287,289,292,294,296,298,300,313,317,320,326,329,331,333,337,343,348,351,355,357,360,363,366,370,372,374,378,380,383,388,392,394,403,407,409,411,415,417,423,425,428,430,432,434,437,439,441,444,448,451,453,455,457,461,466,469,471,473,475,478,481,484,490,497,502]
def target37Base : List Nat := (List.range' 120 386).filter fun d => !target37Omit.contains d
def target37H : ℚ := 1-(target37Base.map fun d => (1:ℚ)/d).sum
def target37Weight (i : ℕ) : ℚ := 1/((145+37*(i:ℚ))*(146+37*(i:ℚ)))
def target37D : ℤ := 883505917024713216172572561579855916230557624844753705371008603393912511859769971298069314839233628607677412878700508561142965307319705956416626352073099731857393718406489674809200227924590173546420033126400000
def target37C : ℤ := 50491316308578167329228825865760969103923372748031530946001733558131179290286434808373733514397580097955890855798684572334228263675098820214556934063054526502107964522748440490489791343053696840517549363200
def target37W (i : ℕ) : ℤ := target37D / ((145+37*(i:ℤ))*(146+37*(i:ℤ)))

theorem target37_bracket :
    target37Weight 1+target37Weight 2 < target37H ∧
    target37H < target37Weight 0+target37Weight 3 := by decide +kernel

theorem target37_mass_excluded (S : Finset ℕ) (hS : S ⊆ Finset.range 4)
    (h : ∑ i∈S,target37Weight i = target37H) : False := by
  have hD : (target37D:ℚ)*target37H = (target37C:ℚ) := by decide +kernel
  have hW : ∀ i ∈ S, (target37D:ℚ)*target37Weight i = (target37W i:ℚ) := by
    intro i hi
    have hlt := Finset.mem_range.mp (hS hi)
    interval_cases i <;> decide +kernel
  have hclear : (∑ i∈S,target37W i)=target37C := by
    have hh := congrArg (fun x : ℚ => (target37D:ℚ)*x) h
    rw [Finset.mul_sum,hD] at hh
    simp_rw [Finset.sum_congr rfl hW] at hh
    exact_mod_cast hh
  have hsite : ∀ i∈S, (37:ℤ)^3 ∣ 36302*target37W i-flipExpansion 37 1048 22551 i := by
    intro i hi
    have hlt := Finset.mem_range.mp (hS hi)
    interval_cases i <;> decide +kernel
  have hsum := Finset.dvd_sum hsite
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,hclear] at hsum
  have htar : (37:ℤ)^3 ∣ 36302*target37C-momentTarget 37 1048 22551 2 3 22 := by decide +kernel
  have hcon : (37:ℤ)^3 ∣ (∑ i∈S,flipExpansion 37 1048 22551 i)-momentTarget 37 1048 22551 2 3 22 := by
    convert dvd_sub htar hsum using 1 <;> ring
  have hcard : S.card ≤ 4 := by simpa using Finset.card_le_card hS
  have hm : (∑ i∈S,(i:ℤ)) ≤ 3*S.card := by
    calc
      _ ≤ ∑ _i∈S,(3:ℤ) := Finset.sum_le_sum fun i hi => by have := Finset.mem_range.mp (hS hi); omega
      _ = _ := by simp; ring
  have hn : (∑ i∈S,(i:ℤ)^2) ≤ 9*S.card := by
    calc
      _ ≤ ∑ _i∈S,(9:ℤ) := Finset.sum_le_sum fun i hi => by
        have := Finset.mem_range.mp (hS hi)
        interval_cases i <;> norm_num
      _ = _ := by simp; ring
  have hm0 : 0 ≤ ∑ i∈S,(i:ℤ) := Finset.sum_nonneg fun i hi => by positivity
  have hn0 : 0 ≤ ∑ i∈S,(i:ℤ)^2 := Finset.sum_nonneg fun i hi => by positivity
  obtain ⟨hc,hm',hn'⟩ := target_moments 37 1048 22551 2 3 22 S (fun i=>i)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) hcon
  obtain ⟨d,hd⟩ := pair_target_square S (fun i=>i) 3 22 (by omega) hm' hn'
  have hlim : -6<d ∧ d<6 := by
    constructor <;> by_contra! hh <;> nlinarith
  obtain ⟨hl,hu⟩ := hlim
  interval_cases d <;> norm_num at hd

/-- Explicit gap-valid members of this branch, using four switch bits. -/
def target37List (mask : Nat) : List Nat :=
  (List.range' 120 386).filter fun d =>
    if d == 145 then mask.testBit 0 else if d == 146 then !(mask.testBit 0) else
    if d == 182 then mask.testBit 1 else if d == 183 then !(mask.testBit 1) else
    if d == 219 then mask.testBit 2 else if d == 220 then !(mask.testBit 2) else
    if d == 256 then mask.testBit 3 else if d == 257 then !(mask.testBit 3) else
      !target37Omit.contains d

theorem target37_gap_valid : ∀ mask : Fin 16,
    (target37List mask.val).head? = some 120 ∧
    (target37List mask.val).getLast? = some 505 ∧
    (target37List mask.val).IsChain (fun a b => a < b ∧ b ≤ a+2) := by decide +kernel

theorem target37_switch_mass (mask : Fin 16) :
  ((target37List mask.val).map fun d => (1:ℚ)/d).sum =
    1-target37H + ∑ i ∈ (Finset.range 4).filter (fun i => mask.val.testBit i), target37Weight i := by
  fin_cases mask <;> decide +kernel

theorem target37_branch_excluded (mask : Fin 16) :
    ((target37List mask.val).map fun d => (1:ℚ)/d).sum ≠ 1 := by
  intro h
  have he := target37_switch_mass mask
  rw [h] at he
  apply target37_mass_excluded ((Finset.range 4).filter (fun i=>mask.val.testBit i))
      (Finset.filter_subset _ _)
  linarith

#print axioms target37_branch_excluded
#print axioms target37_gap_valid
#print axioms target37_switch_mass
#print axioms target37_mass_excluded
#print axioms target37_bracket
end Erdos287
