module
public import JointMass92Actual
@[expose] public section
namespace Erdos287
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem JointMass66_187_row17 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Bool, 17 ∣ ((if x0 then 6930 else 0)+(if x1 then 5544 else 0)+(if x2 then 4620 else 0)+(if x3 then 3960 else 0)+(if x4 then 3465 else 0)+(if x5 then 3080 else 0)+(if x6 then 2772 else 0)+(if x7 then 2520 else 0) : Nat) → ((if x0 then 3432331253074249270060687667700864949181374406897818945061275764751042739196000 else 0)+(if x1 then 2745865002459399416048550134160691959345099525518255156049020611800834191356800 else 0)+(if x2 then 2288220835382832846707125111800576632787582937931879296707517176500695159464000 else 0)+(if x3 then 1961332144613856725748964381543351399532213946798753682892157579857738708112000 else 0)+(if x4 then 1716165626537124635030343833850432474590687203448909472530637882375521369598000 else 0)+(if x5 then 1525480556921888564471416741200384421858388625287919531138344784333796772976000 else 0)+(if x6 then 1372932501229699708024275067080345979672549762759127578024510305900417095678400 else 0)+(if x7 then 1248120455663363370931159151891223617884136147962843252749554823545833723344000 else 0) : Nat)≤14002227540499581690315396977427294802064449618673627618445501752565184600261200 := by decide +kernel
theorem JointMass66_187_pair : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : Bool, 19 ∣ ((if x0 then 630 else 0)+(if x1 then 504 else 0)+(if x2 then 420 else 0)+(if x3 then 360 else 0)+(if x4 then 315 else 0)+(if x5 then 280 else 0)+(if x6 then 0 else 0)+(if x7 then 0 else 0)+(if x8 then 0 else 0)+(if x9 then 0 else 0)+(if x10 then 0 else 0)+(if x11 then 0 else 0) : Nat) → 23 ∣ ((if x0 then 0 else 0)+(if x1 then 0 else 0)+(if x2 then 0 else 0)+(if x3 then 0 else 0)+(if x4 then 0 else 0)+(if x5 then 0 else 0)+(if x6 then 280 else 0)+(if x7 then 210 else 0)+(if x8 then 168 else 0)+(if x9 then 140 else 0)+(if x10 then 120 else 0)+(if x11 then 105 else 0) : Nat) → (x2=true ∨ x8=true) → ((if x0 then 3071033226434854610054299492153405480846492890382259056107457263198301398228000 else 0)+(if x1 then 2456826581147883688043439593722724384677194312305807244885965810558641118582400 else 0)+(if x2 then 2047355484289903073369532994768936987230995260254839370738304842132200932152000 else 0)+(if x3 then 1754876129391345491459599709801945989055138794504148032061404150399029370416000 else 0)+(if x4 then 1535516613217427305027149746076702740423246445191129528053728631599150699114000 else 0)+(if x5 then 1364903656193268715579688663179291324820663506836559580492203228088133954768000 else 0)+(if x6 then 3382587321870274642958358860922591544120774777812343308176329739174940670512000 else 0)+(if x7 then 2536940491402705982218769145691943658090581083359257481132247304381205502884000 else 0)+(if x8 then 2029552393122164785775015316553554926472464866687405984905797843504964402307200 else 0)+(if x9 then 1691293660935137321479179430461295772060387388906171654088164869587470335256000 else 0)+(if x10 then 1449680280801546275553582368966824947480332047633861417789855602503546001648000 else 0)+(if x11 then 1268470245701352991109384572845971829045290541679628740566123652190602751442000 else 0) : Nat)≤14263243207219658077807746530223594344375933646442047616143523733520999827325600 := by decide +kernel
def JointMass66_187D : Nat := 233398525209048950364126761403658816544333459669051688264166752003070906265328000
def JointMass66_187Free : List Nat := [66, 67, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 137, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 154, 155, 156, 157, 158, 159, 160, 162, 163, 164, 165, 166, 167, 168, 169, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 185, 186]
theorem JointMass66_187_bound (b : Nat→Bool)
    (h17 : 17 ∣ ((if b 68 then 6930 else 0)+(if b 85 then 5544 else 0)+(if b 102 then 4620 else 0)+(if b 119 then 3960 else 0)+(if b 136 then 3465 else 0)+(if b 153 then 3080 else 0)+(if b 170 then 2772 else 0)+(if b 187 then 2520 else 0) : Nat))
    (h19 : 19 ∣ ((if b 76 then 630 else 0)+(if b 95 then 504 else 0)+(if b 114 then 420 else 0)+(if b 133 then 360 else 0)+(if b 152 then 315 else 0)+(if b 171 then 280 else 0) : Nat))
    (h23 : 23 ∣ ((if b 69 then 280 else 0)+(if b 92 then 210 else 0)+(if b 115 then 168 else 0)+(if b 138 then 140 else 0)+(if b 161 then 120 else 0)+(if b 184 then 105 else 0) : Nat))
    (hg : b 114=true ∨ b 115=true) : ((List.range' 66 122).map (fun d=>if b d then JointMass66_187D/d else 0)).sum < JointMass66_187D := by
  have h17b := JointMass66_187_row17 (b 68) (b 85) (b 102) (b 119) (b 136) (b 153) (b 170) (b 187) h17
  have hp := JointMass66_187_pair (b 76) (b 95) (b 114) (b 133) (b 152) (b 171) (b 69) (b 92) (b 115) (b 138) (b 161) (b 184) (by simpa using h19) (by simpa using h23) hg
  have hf := bounded_bool_sum b (fun d=>JointMass66_187D/d) JointMass66_187Free
  have hfree : (JointMass66_187Free.map (fun d=>JointMass66_187D/d)).sum = 204590453644180504402665991043023554436327350272869421250195967181854929275426499 := by decide +kernel
  rw [hfree] at hf
  have hperm : (List.range' 66 122).Perm (JointMass66_187Free ++ [68, 85, 102, 119, 136, 153, 170, 187] ++ [76, 95, 114, 133, 152, 171, 69, 92, 115, 138, 161, 184]) := by decide +kernel
  rw [(hperm.map (fun d=>if b d then JointMass66_187D/d else 0)).sum_eq]
  simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,JointMass66_187D] at *
  norm_num at *
  omega
#print axioms JointMass66_187_bound
end Erdos287

namespace Erdos287
theorem JointMass66_187_actual (xs : List Nat)
    (hs : xs.Sublist (List.range' 66 122))
    (hpos : ∀ d∈xs,0<d) (hg : 114∈xs ∨ 115∈xs) : numer xs ≠ denom xs := by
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
  rw [show ((List.range' 66 122).filter (fun d=>decide (17^1∣d))).map (fun d=>d/(17^1))=[4, 5, 6, 7, 8, 9, 10, 11] by decide +kernel] at sub17
  have p17 : ∀ r : Nat,r∣17 → 1<r → r<17 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 17 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh17 := top_layer_membership_sum 17 0 27720 xs [4, 5, 6, 7, 8, 9, 10, 11] (by decide) p17 hpos he (by decide) sub17 (by decide)
  have hb17 : 17 ∣ ((if b 68 then 6930 else 0)+(if b 85 then 5544 else 0)+(if b 102 then 4620 else 0)+(if b 119 then 3960 else 0)+(if b 136 then 3465 else 0)+(if b 153 then 3080 else 0)+(if b 170 then 2772 else 0)+(if b 187 then 2520 else 0)) := by
    simpa [b,rowMem, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hh17
  have sub19 := (hs.filter (fun d=>decide (19^1∣d))).map (fun d=>d/(19^1))
  rw [show ((List.range' 66 122).filter (fun d=>decide (19^1∣d))).map (fun d=>d/(19^1))=[4, 5, 6, 7, 8, 9] by decide +kernel] at sub19
  have p19 : ∀ r : Nat,r∣19 → 1<r → r<19 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 19 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh19 := top_layer_membership_sum 19 0 2520 xs [4, 5, 6, 7, 8, 9] (by decide) p19 hpos he (by decide) sub19 (by decide)
  have hb19 : 19 ∣ ((if b 76 then 630 else 0)+(if b 95 then 504 else 0)+(if b 114 then 420 else 0)+(if b 133 then 360 else 0)+(if b 152 then 315 else 0)+(if b 171 then 280 else 0)) := by
    simpa [b,rowMem, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hh19
  have sub23 := (hs.filter (fun d=>decide (23^1∣d))).map (fun d=>d/(23^1))
  rw [show ((List.range' 66 122).filter (fun d=>decide (23^1∣d))).map (fun d=>d/(23^1))=[3, 4, 5, 6, 7, 8] by decide +kernel] at sub23
  have p23 : ∀ r : Nat,r∣23 → 1<r → r<23 → False := by
    intro r hr h1 hlt
    have hp : Nat.Prime 23 := by decide
    have hh := (Nat.dvd_prime hp).mp hr
    omega
  have hh23 := top_layer_membership_sum 23 0 840 xs [3, 4, 5, 6, 7, 8] (by decide) p23 hpos he (by decide) sub23 (by decide)
  have hb23 : 23 ∣ ((if b 69 then 280 else 0)+(if b 92 then 210 else 0)+(if b 115 then 168 else 0)+(if b 138 then 140 else 0)+(if b 161 then 120 else 0)+(if b 184 then 105 else 0)) := by
    simpa [b,rowMem, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_assoc] using hh23
  have H := JointMass66_187_bound b hb17 hb19 hb23 (by simpa [b] using hg)
  have hn : (List.range' 66 122).Nodup := by decide +kernel
  have hm := mem_weight_sum_eq xs (List.range' 66 122) (fun d=>JointMass66_187D/d) (hn.sublist hs) hs hn
  have hDpos : 0<JointMass66_187D := by decide
  have hd : ∀ d∈xs,d∣JointMass66_187D := fun d hd => (show ∀ d∈List.range' 66 122,d∣JointMass66_187D by decide +kernel) d (hs.subset hd)
  have hsum := unitSum_of_common_multiple xs JointMass66_187D hDpos hpos hd
  have hone := (unitSum_one_iff xs hpos).mpr he
  rw [hone] at hsum
  have hcross := (Rat.divInt_eq_divInt_iff (by decide : (1:Int)≠0) (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hDpos))).mp (show Rat.divInt 1 1 = Rat.divInt (↑((xs.map fun d => JointMass66_187D/d).sum)) (↑JointMass66_187D) from hsum)
  simp at hcross
  have heq : (xs.map (fun d=>JointMass66_187D/d)).sum=JointMass66_187D := by exact_mod_cast hcross.symm
  rw [heq] at hm
  have hh : JointMass66_187D=((List.range' 66 122).map (fun d=>if b d then JointMass66_187D/d else 0)).sum := by simpa [b] using hm
  omega
#print axioms JointMass66_187_actual
end Erdos287
