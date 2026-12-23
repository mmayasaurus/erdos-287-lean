module
public import JointMass92
public import Mathlib.Tactic.NormNum
public import RowPropagationActual
public import SplitDenominators
@[expose] public section
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem bounded_bool_sum (b : Nat→Bool) (w : Nat→Nat) (xs : List Nat) : (xs.map (fun d=>if b d then w d else 0)).sum≤(xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : b x <;> simp [h] <;> omega
def massD92 : Nat := 1127045508128896902020104060541317662210121503881712278190339070464805071808486856136058134773218835496189985056000
def massFree92 : List Nat := [93, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 137, 139, 140, 142, 143, 144, 146, 147, 149, 150, 151, 154, 155, 156, 157, 158, 159, 160, 162, 163, 164, 165, 166, 167, 168, 169, 172, 173, 175, 176, 177, 178, 179, 180, 181, 182, 183, 186, 189, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 205, 206, 208, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 223, 224, 225, 226, 227, 229, 231, 233, 234, 236, 237, 239, 240, 241, 242, 243, 244, 245, 246, 248, 249, 250, 251, 252, 254, 256, 257, 258, 260, 262, 263, 264]
theorem joint_mass92_bound (b : Nat→Bool)
    (h17 : 17 ∣ ((if b 102 then 60060 else 0)+(if b 119 then 51480 else 0)+(if b 136 then 45045 else 0)+(if b 153 then 40040 else 0)+(if b 170 then 36036 else 0)+(if b 187 then 32760 else 0)+(if b 204 then 30030 else 0)+(if b 221 then 27720 else 0)+(if b 238 then 25740 else 0)+(if b 255 then 24024 else 0) : Nat))
    (h19 : 19 ∣ ((if b 95 then 72072 else 0)+(if b 114 then 60060 else 0)+(if b 133 then 51480 else 0)+(if b 152 then 45045 else 0)+(if b 171 then 40040 else 0)+(if b 190 then 36036 else 0)+(if b 209 then 32760 else 0)+(if b 228 then 30030 else 0)+(if b 247 then 27720 else 0) : Nat))
    (h23 : 23 ∣ ((if b 92 then 6930 else 0)+(if b 115 then 5544 else 0)+(if b 138 then 4620 else 0)+(if b 161 then 3960 else 0)+(if b 184 then 3465 else 0)+(if b 207 then 3080 else 0)+(if b 230 then 2772 else 0)+(if b 253 then 2520 else 0) : Nat))
    (h29 : 29 ∣ ((if b 116 then 630 else 0)+(if b 145 then 504 else 0)+(if b 174 then 420 else 0)+(if b 203 then 360 else 0)+(if b 232 then 315 else 0)+(if b 261 then 280 else 0) : Nat))
    (h37 : 37 ∣ ((if b 111 then 140 else 0)+(if b 148 then 105 else 0)+(if b 185 then 84 else 0)+(if b 222 then 70 else 0)+(if b 259 then 60 else 0) : Nat))
    (h47 : 47 ∣ ((if b 94 then 30 else 0)+(if b 141 then 20 else 0)+(if b 188 then 15 else 0)+(if b 235 then 12 else 0) : Nat))
    (hg : b 94=true ∨ b 95=true) :
    ((List.range' 92 173).map (fun d=>if b d then massD92/d else 0)).sum < massD92 := by
  have h17b := mass92_row17 (b 102) (b 119) (b 136) (b 153) (b 170) (b 187) (b 204) (b 221) (b 238) (b 255) h17
  have h23b := mass92_row23 (b 92) (b 115) (b 138) (b 161) (b 184) (b 207) (b 230) (b 253) h23
  have h29b := mass92_row29 (b 116) (b 145) (b 174) (b 203) (b 232) (b 261) h29
  have h37b := mass92_row37 (b 111) (b 148) (b 185) (b 222) (b 259) h37
  have hpair := mass92_pair (b 95) (b 114) (b 133) (b 152) (b 171) (b 190) (b 209) (b 228) (b 247) (b 94) (b 141) (b 188) (b 235) (by simpa using h19) (by simpa using h47) (hg.symm)
  have hf := bounded_bool_sum b (fun d=>massD92/d) massFree92
  have hfree : (massFree92.map (fun d=>massD92/d)).sum = 901785843579451802120344462411079584759800611433943077403923099694917253570497036024442443591973212388612878393907 := by decide +kernel
  rw [hfree] at hf
  have hp : (List.range' 92 173).Perm (massFree92 ++ [102, 119, 136, 153, 170, 187, 204, 221, 238, 255] ++ [92, 115, 138, 161, 184, 207, 230, 253] ++ [116, 145, 174, 203, 232, 261] ++ [111, 148, 185, 222, 259] ++ [95, 114, 133, 152, 171, 190, 209, 228, 247, 94, 141, 188, 235]) := by decide +kernel
  rw [(hp.map (fun d=>if b d then massD92/d else 0)).sum_eq]
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,massD92] at *
  norm_num at *
  omega
#print axioms joint_mass92_bound
end Erdos287

namespace Erdos287
theorem joint_mass92_actual (xs : List Nat)
    (hs : xs.Sublist (List.range' 92 173))
    (hpos : ∀ d∈xs,0<d) (hg : 94∈xs ∨ 95∈xs) : numer xs ≠ denom xs := by
  intro he
  let b : Nat→Bool := fun n=>decide (n∈xs)
  have rowMem (q c : Nat) (hq : 0<q) : c∈((xs.filter (fun d=>decide (q∣d))).map (fun d=>d/q)) ↔ q*c∈xs := by
    constructor
    · intro hm
      obtain ⟨d,hd,heq⟩ := List.mem_map.mp hm
      obtain ⟨hm,hdiv⟩ := List.mem_filter.mp hd
      have hh : q∣d := of_decide_eq_true hdiv
      have hprod := Nat.div_mul_cancel hh
      rw [heq,Nat.mul_comm] at hprod
      exact hprod ▸ hm
    · intro hm
      refine List.mem_map.mpr ⟨q*c, List.mem_filter.mpr ⟨hm,decide_eq_true (dvd_mul_right q c)⟩,?_⟩
      exact Nat.mul_div_cancel_left c hq
  have sub17 := (hs.filter (fun d=>decide (17^1∣d))).map (fun d=>d/(17^1))
  rw [show ((List.range' 92 173).filter (fun d=>decide (17^1∣d))).map (fun d=>d/(17^1))=[6, 7, 8, 9, 10, 11, 12, 13, 14, 15] by decide +kernel] at sub17
  have p17 : ∀ r : Nat,r∣17 → 1<r → r<17 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 17 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh17 := top_layer_membership_sum 17 0 360360 xs [6, 7, 8, 9, 10, 11, 12, 13, 14, 15] (by decide) p17 hpos he (by decide) sub17 (by decide)
  have hb17 : 17 ∣ ((if b 102 then 60060 else 0)+(if b 119 then 51480 else 0)+(if b 136 then 45045 else 0)+(if b 153 then 40040 else 0)+(if b 170 then 36036 else 0)+(if b 187 then 32760 else 0)+(if b 204 then 30030 else 0)+(if b 221 then 27720 else 0)+(if b 238 then 25740 else 0)+(if b 255 then 24024 else 0)) := by
    simpa [b,rowMem, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hh17
  have sub19 := (hs.filter (fun d=>decide (19^1∣d))).map (fun d=>d/(19^1))
  rw [show ((List.range' 92 173).filter (fun d=>decide (19^1∣d))).map (fun d=>d/(19^1))=[5, 6, 7, 8, 9, 10, 11, 12, 13] by decide +kernel] at sub19
  have p19 : ∀ r : Nat,r∣19 → 1<r → r<19 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 19 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh19 := top_layer_membership_sum 19 0 360360 xs [5, 6, 7, 8, 9, 10, 11, 12, 13] (by decide) p19 hpos he (by decide) sub19 (by decide)
  have hb19 : 19 ∣ ((if b 95 then 72072 else 0)+(if b 114 then 60060 else 0)+(if b 133 then 51480 else 0)+(if b 152 then 45045 else 0)+(if b 171 then 40040 else 0)+(if b 190 then 36036 else 0)+(if b 209 then 32760 else 0)+(if b 228 then 30030 else 0)+(if b 247 then 27720 else 0)) := by
    simpa [b,rowMem, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hh19
  have sub23 := (hs.filter (fun d=>decide (23^1∣d))).map (fun d=>d/(23^1))
  rw [show ((List.range' 92 173).filter (fun d=>decide (23^1∣d))).map (fun d=>d/(23^1))=[4, 5, 6, 7, 8, 9, 10, 11] by decide +kernel] at sub23
  have p23 : ∀ r : Nat,r∣23 → 1<r → r<23 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 23 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh23 := top_layer_membership_sum 23 0 27720 xs [4, 5, 6, 7, 8, 9, 10, 11] (by decide) p23 hpos he (by decide) sub23 (by decide)
  have hb23 : 23 ∣ ((if b 92 then 6930 else 0)+(if b 115 then 5544 else 0)+(if b 138 then 4620 else 0)+(if b 161 then 3960 else 0)+(if b 184 then 3465 else 0)+(if b 207 then 3080 else 0)+(if b 230 then 2772 else 0)+(if b 253 then 2520 else 0)) := by
    simpa [b,rowMem, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hh23
  have sub29 := (hs.filter (fun d=>decide (29^1∣d))).map (fun d=>d/(29^1))
  rw [show ((List.range' 92 173).filter (fun d=>decide (29^1∣d))).map (fun d=>d/(29^1))=[4, 5, 6, 7, 8, 9] by decide +kernel] at sub29
  have p29 : ∀ r : Nat,r∣29 → 1<r → r<29 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 29 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh29 := top_layer_membership_sum 29 0 2520 xs [4, 5, 6, 7, 8, 9] (by decide) p29 hpos he (by decide) sub29 (by decide)
  have hb29 : 29 ∣ ((if b 116 then 630 else 0)+(if b 145 then 504 else 0)+(if b 174 then 420 else 0)+(if b 203 then 360 else 0)+(if b 232 then 315 else 0)+(if b 261 then 280 else 0)) := by
    simpa [b,rowMem, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hh29
  have sub37 := (hs.filter (fun d=>decide (37^1∣d))).map (fun d=>d/(37^1))
  rw [show ((List.range' 92 173).filter (fun d=>decide (37^1∣d))).map (fun d=>d/(37^1))=[3, 4, 5, 6, 7] by decide +kernel] at sub37
  have p37 : ∀ r : Nat,r∣37 → 1<r → r<37 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 37 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh37 := top_layer_membership_sum 37 0 420 xs [3, 4, 5, 6, 7] (by decide) p37 hpos he (by decide) sub37 (by decide)
  have hb37 : 37 ∣ ((if b 111 then 140 else 0)+(if b 148 then 105 else 0)+(if b 185 then 84 else 0)+(if b 222 then 70 else 0)+(if b 259 then 60 else 0)) := by
    simpa [b,rowMem, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hh37
  have sub47 := (hs.filter (fun d=>decide (47^1∣d))).map (fun d=>d/(47^1))
  rw [show ((List.range' 92 173).filter (fun d=>decide (47^1∣d))).map (fun d=>d/(47^1))=[2, 3, 4, 5] by decide +kernel] at sub47
  have p47 : ∀ r : Nat,r∣47 → 1<r → r<47 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 47 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh47 := top_layer_membership_sum 47 0 60 xs [2, 3, 4, 5] (by decide) p47 hpos he (by decide) sub47 (by decide)
  have hb47 : 47 ∣ ((if b 94 then 30 else 0)+(if b 141 then 20 else 0)+(if b 188 then 15 else 0)+(if b 235 then 12 else 0)) := by
    simpa [b,rowMem, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hh47
  have H := joint_mass92_bound b hb17 hb19 hb23 hb29 hb37 hb47 (by simpa [b] using hg)
  have hn : (List.range' 92 173).Nodup := by decide +kernel
  have hm := mem_weight_sum_eq xs (List.range' 92 173) (fun d=>massD92/d) (hn.sublist hs) hs hn
  have hDpos : 0<massD92 := by decide
  have hd : ∀ d∈xs,d∣massD92 := fun d hd => (show ∀ d∈List.range' 92 173,d∣massD92 by decide +kernel) d (hs.subset hd)
  have hsum := unitSum_of_common_multiple xs massD92 hDpos hpos hd
  have hone := (unitSum_one_iff xs hpos).mpr he
  rw [hone] at hsum
  have hcross := (Rat.divInt_eq_divInt_iff (by decide : (1:Int)≠0) (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hDpos))).mp (show Rat.divInt 1 1 = Rat.divInt (↑((xs.map fun d => massD92/d).sum)) (↑massD92) from hsum)
  simp at hcross
  have heq : (xs.map (fun d=>massD92/d)).sum=massD92 := by exact_mod_cast hcross.symm
  rw [heq] at hm
  have hh : massD92=((List.range' 92 173).map (fun d=>if b d then massD92/d else 0)).sum := by simpa [b] using hm
  omega
#print axioms joint_mass92_actual
end Erdos287
