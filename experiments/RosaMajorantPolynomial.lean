module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic
@[expose] public section
namespace Erdos287

noncomputable def rosaQ (y : ℝ) : ℝ := 136-624*y-96*y^2+2424*y^3+96*y^4-1920*y^5

private theorem rosa_neg16 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((-16+t)/16) := by
  have he : rosaQ ((-16+t)/16) = (256/1:ℝ)*t^0*(1-t)^5 + (2167/2:ℝ)*t^1*(1-t)^4 + (58319/32:ℝ)*t^2*(1-t)^3 + (779375/512:ℝ)*t^3*(1-t)^2 + (1292647/2048:ℝ)*t^4*(1-t)^1 + (851357/8192:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_neg15 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((-15+t)/16) := by
  have he : rosaQ ((-15+t)/16) = (851357/8192:ℝ)*t^0*(1-t)^5 + (1671491/4096:ℝ)*t^1*(1-t)^4 + (644947/1024:ℝ)*t^2*(1-t)^3 + (244049/512:ℝ)*t^3*(1-t)^2 + (90445/512:ℝ)*t^4*(1-t)^1 + (6571/256:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_neg14 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((-14+t)/16) := by
  have he : rosaQ ((-14+t)/16) = (6571/256:ℝ)*t^0*(1-t)^5 + (40975/512:ℝ)*t^1*(1-t)^4 + (46169/512:ℝ)*t^2*(1-t)^3 + (45001/1024:ℝ)*t^3*(1-t)^2 + (38003/4096:ℝ)*t^4*(1-t)^1 + (9359/8192:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_neg13 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((-13+t)/16) := by
  have he : rosaQ ((-13+t)/16) = (9359/8192:ℝ)*t^0*(1-t)^5 + (1099/512:ℝ)*t^1*(1-t)^4 + (7895/512:ℝ)*t^2*(1-t)^3 + (5405/128:ℝ)*t^3*(1-t)^2 + (659/16:ℝ)*t^4*(1-t)^1 + (107/8:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_neg12 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((-12+t)/16) := by
  have he : rosaQ ((-12+t)/16) = (107/8:ℝ)*t^0*(1-t)^5 + (1481/16:ℝ)*t^1*(1-t)^4 + (31709/128:ℝ)*t^2*(1-t)^3 + (163553/512:ℝ)*t^3*(1-t)^2 + (101983/512:ℝ)*t^4*(1-t)^1 + (395537/8192:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_neg11 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((-11+t)/16) := by
  have he : rosaQ ((-11+t)/16) = (395537/8192:ℝ)*t^0*(1-t)^5 + (1161821/4096:ℝ)*t^1*(1-t)^4 + (673063/1024:ℝ)*t^2*(1-t)^3 + (384575/512:ℝ)*t^3*(1-t)^2 + (216913/512:ℝ)*t^4*(1-t)^1 + (24181/256:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_neg10 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((-10+t)/16) := by
  have he : rosaQ ((-10+t)/16) = (24181/256:ℝ)*t^0*(1-t)^5 + (266707/512:ℝ)*t^1*(1-t)^4 + (583751/512:ℝ)*t^2*(1-t)^3 + (1267933/1024:ℝ)*t^3*(1-t)^2 + (2733965/4096:ℝ)*t^4*(1-t)^1 + (1170947/8192:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_neg9 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((-9+t)/16) := by
  have he : rosaQ ((-9+t)/16) = (1170947/8192:ℝ)*t^0*(1-t)^5 + (1560385/2048:ℝ)*t^1*(1-t)^4 + (827369/512:ℝ)*t^2*(1-t)^3 + (109111/64:ℝ)*t^3*(1-t)^2 + (7159/8:ℝ)*t^4*(1-t)^1 + (187/1:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_neg8 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((-8+t)/16) := by
  have he : rosaQ ((-8+t)/16) = (187/1:ℝ)*t^0*(1-t)^5 + (7801/8:ℝ)*t^1*(1-t)^4 + (129655/64:ℝ)*t^2*(1-t)^3 + (1073255/512:ℝ)*t^3*(1-t)^2 + (2212657/2048:ℝ)*t^4*(1-t)^1 + (1818053/8192:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_neg7 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((-7+t)/16) := by
  have he : rosaQ ((-7+t)/16) = (1818053/8192:ℝ)*t^0*(1-t)^5 + (4664951/4096:ℝ)*t^1*(1-t)^4 + (2386147/1024:ℝ)*t^2*(1-t)^3 + (1216613/512:ℝ)*t^3*(1-t)^2 + (618373/512:ℝ)*t^4*(1-t)^1 + (62671/256:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_neg6 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((-6+t)/16) := by
  have he : rosaQ ((-6+t)/16) = (62671/256:ℝ)*t^0*(1-t)^5 + (635047/512:ℝ)*t^1*(1-t)^4 + (1283309/512:ℝ)*t^2*(1-t)^3 + (2586025/1024:ℝ)*t^3*(1-t)^2 + (5196839/4096:ℝ)*t^4*(1-t)^1 + (2083127/8192:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_neg5 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((-5+t)/16) := by
  have he : rosaQ ((-5+t)/16) = (2083127/8192:ℝ)*t^0*(1-t)^5 + (1304699/1024:ℝ)*t^1*(1-t)^4 + (1303991/512:ℝ)*t^2*(1-t)^3 + (324971/128:ℝ)*t^3*(1-t)^2 + (20195/16:ℝ)*t^4*(1-t)^1 + (2003/8:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_neg4 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((-4+t)/16) := by
  have he : rosaQ ((-4+t)/16) = (2003/8:ℝ)*t^0*(1-t)^5 + (19865/16:ℝ)*t^1*(1-t)^4 + (314411/128:ℝ)*t^2*(1-t)^3 + (1240913/512:ℝ)*t^3*(1-t)^2 + (1221347/1024:ℝ)*t^4*(1-t)^1 + (1918649/8192:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_neg3 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((-3+t)/16) := by
  have he : rosaQ ((-3+t)/16) = (1918649/8192:ℝ)*t^0*(1-t)^5 + (4707857/4096:ℝ)*t^1*(1-t)^4 + (2304295/1024:ℝ)*t^2*(1-t)^3 + (1124915/512:ℝ)*t^3*(1-t)^2 + (547753/512:ℝ)*t^4*(1-t)^1 + (53209/256:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_neg2 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((-2+t)/16) := by
  have he : rosaQ ((-2+t)/16) = (53209/256:ℝ)*t^0*(1-t)^5 + (516427/512:ℝ)*t^1*(1-t)^4 + (999611/512:ℝ)*t^2*(1-t)^3 + (1929421/1024:ℝ)*t^3*(1-t)^2 + (3713729/4096:ℝ)*t^4*(1-t)^1 + (1425707/8192:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_neg1 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((-1+t)/16) := by
  have he : rosaQ ((-1+t)/16) = (1425707/8192:ℝ)*t^0*(1-t)^5 + (1707403/2048:ℝ)*t^1*(1-t)^4 + (815249/512:ℝ)*t^2*(1-t)^3 + (12125/8:ℝ)*t^3*(1-t)^2 + (719/1:ℝ)*t^4*(1-t)^1 + (136/1:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_pos0 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((0+t)/16) := by
  have he : rosaQ ((0+t)/16) = (136/1:ℝ)*t^0*(1-t)^5 + (641/1:ℝ)*t^1*(1-t)^4 + (9629/8:ℝ)*t^2*(1-t)^3 + (576239/512:ℝ)*t^3*(1-t)^2 + (1073275/2048:ℝ)*t^4*(1-t)^1 + (796397/8192:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_pos1 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((1+t)/16) := by
  have he : rosaQ ((1+t)/16) = (796397/8192:ℝ)*t^0*(1-t)^5 + (1835435/4096:ℝ)*t^1*(1-t)^4 + (841363/1024:ℝ)*t^2*(1-t)^3 + (383513/512:ℝ)*t^3*(1-t)^2 + (173821/512:ℝ)*t^4*(1-t)^1 + (15667/256:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_pos2 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((2+t)/16) := by
  have he : rosaQ ((2+t)/16) = (15667/256:ℝ)*t^0*(1-t)^5 + (139519/512:ℝ)*t^1*(1-t)^4 + (246305/512:ℝ)*t^2*(1-t)^3 + (430825/1024:ℝ)*t^3*(1-t)^2 + (746459/4096:ℝ)*t^4*(1-t)^1 + (256223/8192:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_pos3 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((3+t)/16) := by
  have he : rosaQ ((3+t)/16) = (256223/8192:ℝ)*t^0*(1-t)^5 + (4177/32:ℝ)*t^1*(1-t)^4 + (109511/512:ℝ)*t^2*(1-t)^3 + (21977/128:ℝ)*t^3*(1-t)^2 + (1079/16:ℝ)*t^4*(1-t)^1 + (83/8:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_pos4 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((4+t)/16) := by
  have he : rosaQ ((4+t)/16) = (83/8:ℝ)*t^0*(1-t)^5 + (581/16:ℝ)*t^1*(1-t)^4 + (6041/128:ℝ)*t^2*(1-t)^3 + (14225/512:ℝ)*t^3*(1-t)^2 + (937/128:ℝ)*t^4*(1-t)^1 + (6497/8192:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_pos5 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((5+t)/16) := by
  have he : rosaQ ((5+t)/16) = (6497/8192:ℝ)*t^0*(1-t)^5 + (2501/4096:ℝ)*t^1*(1-t)^4 + (967/1024:ℝ)*t^2*(1-t)^3 + (3719/512:ℝ)*t^3*(1-t)^2 + (5185/512:ℝ)*t^4*(1-t)^1 + (1021/256:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_pos6 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((6+t)/16) := by
  have he : rosaQ ((6+t)/16) = (1021/256:ℝ)*t^0*(1-t)^5 + (15235/512:ℝ)*t^1*(1-t)^4 + (43919/512:ℝ)*t^2*(1-t)^3 + (121501/1024:ℝ)*t^3*(1-t)^2 + (323573/4096:ℝ)*t^4*(1-t)^1 + (166739/8192:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_pos7 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((7+t)/16) := by
  have he : rosaQ ((7+t)/16) = (166739/8192:ℝ)*t^0*(1-t)^5 + (255061/2048:ℝ)*t^1*(1-t)^4 + (154025/512:ℝ)*t^2*(1-t)^3 + (22945/64:ℝ)*t^3*(1-t)^2 + (1687/8:ℝ)*t^4*(1-t)^1 + (49/1:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_pos8 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((8+t)/16) := by
  have he : rosaQ ((8+t)/16) = (49/1:ℝ)*t^0*(1-t)^5 + (2233/8:ℝ)*t^1*(1-t)^4 + (40417/64:ℝ)*t^2*(1-t)^3 + (363143/512:ℝ)*t^3*(1-t)^2 + (809797/2048:ℝ)*t^4*(1-t)^1 + (717077/8192:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_pos9 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((9+t)/16) := by
  have he : rosaQ ((9+t)/16) = (717077/8192:ℝ)*t^0*(1-t)^5 + (1965791/4096:ℝ)*t^1*(1-t)^4 + (1072483/1024:ℝ)*t^2*(1-t)^3 + (582125/512:ℝ)*t^3*(1-t)^2 + (314293/512:ℝ)*t^4*(1-t)^1 + (33751/256:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_pos10 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((10+t)/16) := by
  have he : rosaQ ((10+t)/16) = (33751/256:ℝ)*t^0*(1-t)^5 + (360727/512:ℝ)*t^1*(1-t)^4 + (767861/512:ℝ)*t^2*(1-t)^3 + (1627273/1024:ℝ)*t^3*(1-t)^2 + (3432335/4096:ℝ)*t^4*(1-t)^1 + (1440647/8192:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_pos11 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((11+t)/16) := by
  have he : rosaQ ((11+t)/16) = (1440647/8192:ℝ)*t^0*(1-t)^5 + (942725/1024:ℝ)*t^1*(1-t)^4 + (982919/512:ℝ)*t^2*(1-t)^3 + (255047/128:ℝ)*t^3*(1-t)^2 + (16463/16:ℝ)*t^4*(1-t)^1 + (1691/8:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_pos12 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((12+t)/16) := by
  have he : rosaQ ((12+t)/16) = (1691/8:ℝ)*t^0*(1-t)^5 + (17357/16:ℝ)*t^1*(1-t)^4 + (283655/128:ℝ)*t^2*(1-t)^3 + (1152545/512:ℝ)*t^3*(1-t)^2 + (1163501/1024:ℝ)*t^4*(1-t)^1 + (1865993/8192:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_pos13 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((13+t)/16) := by
  have he : rosaQ ((13+t)/16) = (1865993/8192:ℝ)*t^0*(1-t)^5 + (4675961/4096:ℝ)*t^1*(1-t)^4 + (2327047/1024:ℝ)*t^2*(1-t)^3 + (1148603/512:ℝ)*t^3*(1-t)^2 + (561433/512:ℝ)*t^4*(1-t)^1 + (54241/256:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_pos14 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((14+t)/16) := by
  have he : rosaQ ((14+t)/16) = (54241/256:ℝ)*t^0*(1-t)^5 + (523387/512:ℝ)*t^1*(1-t)^4 + (996419/512:ℝ)*t^2*(1-t)^3 + (1864525/1024:ℝ)*t^3*(1-t)^2 + (3410729/4096:ℝ)*t^4*(1-t)^1 + (1209467/8192:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

private theorem rosa_pos15 (t : ℝ) (ht : 0≤t) (h1 : t≤1) : 0≤rosaQ ((15+t)/16) := by
  have he : rosaQ ((15+t)/16) = (1209467/8192:ℝ)*t^0*(1-t)^5 + (1318303/2048:ℝ)*t^1*(1-t)^4 + (545201/512:ℝ)*t^2*(1-t)^3 + (25769/32:ℝ)*t^3*(1-t)^2 + (505/2:ℝ)*t^4*(1-t)^1 + (16/1:ℝ)*t^5*(1-t)^0 := by unfold rosaQ; ring
  rw [he]
  have hnon : 0≤1-t := by linarith
  positivity

theorem rosaQ_nonneg (y : ℝ) (hlo : -1≤y) (hhi : y≤1) : 0≤rosaQ y := by
  by_cases h0 : y≤(-15/16:ℝ)
  · have ht : 0≤16*y-(-16:ℝ) := by linarith
    have h1 : 16*y-(-16:ℝ)≤1 := by linarith
    have h := rosa_neg16 (16*y-(-16:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h1 : y≤(-14/16:ℝ)
  · have ht : 0≤16*y-(-15:ℝ) := by linarith
    have h1 : 16*y-(-15:ℝ)≤1 := by linarith
    have h := rosa_neg15 (16*y-(-15:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h2 : y≤(-13/16:ℝ)
  · have ht : 0≤16*y-(-14:ℝ) := by linarith
    have h1 : 16*y-(-14:ℝ)≤1 := by linarith
    have h := rosa_neg14 (16*y-(-14:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h3 : y≤(-12/16:ℝ)
  · have ht : 0≤16*y-(-13:ℝ) := by linarith
    have h1 : 16*y-(-13:ℝ)≤1 := by linarith
    have h := rosa_neg13 (16*y-(-13:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h4 : y≤(-11/16:ℝ)
  · have ht : 0≤16*y-(-12:ℝ) := by linarith
    have h1 : 16*y-(-12:ℝ)≤1 := by linarith
    have h := rosa_neg12 (16*y-(-12:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h5 : y≤(-10/16:ℝ)
  · have ht : 0≤16*y-(-11:ℝ) := by linarith
    have h1 : 16*y-(-11:ℝ)≤1 := by linarith
    have h := rosa_neg11 (16*y-(-11:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h6 : y≤(-9/16:ℝ)
  · have ht : 0≤16*y-(-10:ℝ) := by linarith
    have h1 : 16*y-(-10:ℝ)≤1 := by linarith
    have h := rosa_neg10 (16*y-(-10:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h7 : y≤(-8/16:ℝ)
  · have ht : 0≤16*y-(-9:ℝ) := by linarith
    have h1 : 16*y-(-9:ℝ)≤1 := by linarith
    have h := rosa_neg9 (16*y-(-9:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h8 : y≤(-7/16:ℝ)
  · have ht : 0≤16*y-(-8:ℝ) := by linarith
    have h1 : 16*y-(-8:ℝ)≤1 := by linarith
    have h := rosa_neg8 (16*y-(-8:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h9 : y≤(-6/16:ℝ)
  · have ht : 0≤16*y-(-7:ℝ) := by linarith
    have h1 : 16*y-(-7:ℝ)≤1 := by linarith
    have h := rosa_neg7 (16*y-(-7:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h10 : y≤(-5/16:ℝ)
  · have ht : 0≤16*y-(-6:ℝ) := by linarith
    have h1 : 16*y-(-6:ℝ)≤1 := by linarith
    have h := rosa_neg6 (16*y-(-6:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h11 : y≤(-4/16:ℝ)
  · have ht : 0≤16*y-(-5:ℝ) := by linarith
    have h1 : 16*y-(-5:ℝ)≤1 := by linarith
    have h := rosa_neg5 (16*y-(-5:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h12 : y≤(-3/16:ℝ)
  · have ht : 0≤16*y-(-4:ℝ) := by linarith
    have h1 : 16*y-(-4:ℝ)≤1 := by linarith
    have h := rosa_neg4 (16*y-(-4:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h13 : y≤(-2/16:ℝ)
  · have ht : 0≤16*y-(-3:ℝ) := by linarith
    have h1 : 16*y-(-3:ℝ)≤1 := by linarith
    have h := rosa_neg3 (16*y-(-3:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h14 : y≤(-1/16:ℝ)
  · have ht : 0≤16*y-(-2:ℝ) := by linarith
    have h1 : 16*y-(-2:ℝ)≤1 := by linarith
    have h := rosa_neg2 (16*y-(-2:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h15 : y≤(0/16:ℝ)
  · have ht : 0≤16*y-(-1:ℝ) := by linarith
    have h1 : 16*y-(-1:ℝ)≤1 := by linarith
    have h := rosa_neg1 (16*y-(-1:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h16 : y≤(1/16:ℝ)
  · have ht : 0≤16*y-(0:ℝ) := by linarith
    have h1 : 16*y-(0:ℝ)≤1 := by linarith
    have h := rosa_pos0 (16*y-(0:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h17 : y≤(2/16:ℝ)
  · have ht : 0≤16*y-(1:ℝ) := by linarith
    have h1 : 16*y-(1:ℝ)≤1 := by linarith
    have h := rosa_pos1 (16*y-(1:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h18 : y≤(3/16:ℝ)
  · have ht : 0≤16*y-(2:ℝ) := by linarith
    have h1 : 16*y-(2:ℝ)≤1 := by linarith
    have h := rosa_pos2 (16*y-(2:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h19 : y≤(4/16:ℝ)
  · have ht : 0≤16*y-(3:ℝ) := by linarith
    have h1 : 16*y-(3:ℝ)≤1 := by linarith
    have h := rosa_pos3 (16*y-(3:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h20 : y≤(5/16:ℝ)
  · have ht : 0≤16*y-(4:ℝ) := by linarith
    have h1 : 16*y-(4:ℝ)≤1 := by linarith
    have h := rosa_pos4 (16*y-(4:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h21 : y≤(6/16:ℝ)
  · have ht : 0≤16*y-(5:ℝ) := by linarith
    have h1 : 16*y-(5:ℝ)≤1 := by linarith
    have h := rosa_pos5 (16*y-(5:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h22 : y≤(7/16:ℝ)
  · have ht : 0≤16*y-(6:ℝ) := by linarith
    have h1 : 16*y-(6:ℝ)≤1 := by linarith
    have h := rosa_pos6 (16*y-(6:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h23 : y≤(8/16:ℝ)
  · have ht : 0≤16*y-(7:ℝ) := by linarith
    have h1 : 16*y-(7:ℝ)≤1 := by linarith
    have h := rosa_pos7 (16*y-(7:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h24 : y≤(9/16:ℝ)
  · have ht : 0≤16*y-(8:ℝ) := by linarith
    have h1 : 16*y-(8:ℝ)≤1 := by linarith
    have h := rosa_pos8 (16*y-(8:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h25 : y≤(10/16:ℝ)
  · have ht : 0≤16*y-(9:ℝ) := by linarith
    have h1 : 16*y-(9:ℝ)≤1 := by linarith
    have h := rosa_pos9 (16*y-(9:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h26 : y≤(11/16:ℝ)
  · have ht : 0≤16*y-(10:ℝ) := by linarith
    have h1 : 16*y-(10:ℝ)≤1 := by linarith
    have h := rosa_pos10 (16*y-(10:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h27 : y≤(12/16:ℝ)
  · have ht : 0≤16*y-(11:ℝ) := by linarith
    have h1 : 16*y-(11:ℝ)≤1 := by linarith
    have h := rosa_pos11 (16*y-(11:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h28 : y≤(13/16:ℝ)
  · have ht : 0≤16*y-(12:ℝ) := by linarith
    have h1 : 16*y-(12:ℝ)≤1 := by linarith
    have h := rosa_pos12 (16*y-(12:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h29 : y≤(14/16:ℝ)
  · have ht : 0≤16*y-(13:ℝ) := by linarith
    have h1 : 16*y-(13:ℝ)≤1 := by linarith
    have h := rosa_pos13 (16*y-(13:ℝ)) ht h1
    convert h using 1 <;> ring
  by_cases h30 : y≤(15/16:ℝ)
  · have ht : 0≤16*y-(14:ℝ) := by linarith
    have h1 : 16*y-(14:ℝ)≤1 := by linarith
    have h := rosa_pos14 (16*y-(14:ℝ)) ht h1
    convert h using 1 <;> ring
  have ht : 0≤16*y-15 := by linarith
  have h1 : 16*y-15≤1 := by linarith
  have h := rosa_pos15 (16*y-15) ht h1
  convert h using 1 <;> ring
#print axioms rosaQ_nonneg
end Erdos287
