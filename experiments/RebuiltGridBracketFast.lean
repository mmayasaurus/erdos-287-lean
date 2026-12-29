import TargetGridBracket
import RebuiltGridData
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def rbHList : List ℕ := [541, 557, 563, 569, 571, 587, 599, 613, 617, 631, 643, 647, 673, 677, 709, 739, 751, 769, 773, 787, 809, 811, 821, 823, 827, 829, 839, 841, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 961, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1024, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1082, 1087, 1091, 1093, 1097, 1103, 1109, 1114, 1117, 1123, 1126, 1129, 1138, 1142, 1151, 1153, 1163, 1171, 1174, 1181, 1187, 1193, 1198, 1201, 1213, 1217, 1223, 1226, 1229, 1231, 1234, 1237, 1249, 1259, 1262, 1277, 1279, 1283, 1286, 1289, 1291, 1294, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1331, 1346, 1354, 1361, 1367, 1369, 1373, 1381, 1399, 1409, 1418, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1478, 1481, 1483, 1487, 1489, 1493, 1499, 1502, 1511, 1523, 1531, 1538, 1543, 1546, 1549, 1553, 1559, 1567, 1571, 1574, 1579, 1583, 1597]
theorem rbH_list_eq : rbHList.toFinset=rbH := by decide +kernel
def rbOList : List ℕ := [354, 356, 358, 362, 366, 368, 370, 376, 380, 382, 388, 392, 394, 398, 402, 404, 410, 412, 414, 418, 422, 426, 428, 430, 434, 436, 438, 442, 444, 456, 458, 464, 466, 470, 472, 474, 484, 486, 490, 492, 494, 496, 498, 500, 506, 508, 510, 512, 514, 522, 524, 526, 530, 534, 536, 538, 544, 548, 552, 574, 578, 580, 582, 584, 590, 592, 596, 602, 604, 606, 608, 610, 620, 622, 628, 634, 636, 652, 656, 658, 662, 664, 666, 668, 670, 680, 682, 684, 686, 694, 696, 698, 706, 712, 714, 716, 718, 722, 724, 726, 734, 736, 742, 744, 748, 754, 760, 764, 766, 778, 782, 790, 794, 796, 802, 804, 806, 814, 816, 818, 834, 836, 844, 846, 850, 866, 872, 874, 890, 894, 898, 902, 904, 914, 916, 922, 926, 932, 934, 944, 950, 956, 958, 964, 974, 980, 988, 994, 1000, 1002, 1004, 1016, 1026, 1028, 1036, 1042, 1044, 1046, 1054, 1058, 1066, 1072, 1074, 1078, 1106, 1112, 1132, 1134, 1136, 1140, 1146, 1148, 1156, 1158, 1160, 1166, 1168, 1176, 1178, 1184, 1196, 1204, 1208, 1220, 1240, 1242, 1246, 1254, 1256, 1264, 1266, 1268, 1270, 1274, 1310, 1312, 1314, 1316, 1334, 1336, 1338, 1340, 1342, 1348, 1352, 1358, 1364, 1376, 1378, 1384, 1388, 1390, 1392, 1394, 1396, 1402, 1406, 1412, 1414, 1416, 1420, 1436, 1442, 1444, 1462, 1464, 1466, 1468, 1474, 1476, 1496, 1504, 1506, 1508, 1514, 1516, 1518, 1526, 1534, 1536, 1556, 1562, 1564, 1576, 1586, 1588, 1590, 1594]
theorem rbO_list_eq : rbOList.toFinset=rbO := by decide +kernel
def rbUList : List ℕ := [364, 396, 432, 440, 462, 468, 504, 520, 528, 546, 550, 594, 660, 700, 702, 720, 728, 800, 832, 896, 900, 924, 1080, 1144, 1350, 1540]
theorem rbU_list_eq : rbUList.toFinset=(rbPairs.toFinset.biUnion rbU) := by decide +kernel
def rbIncluded (d:ℕ) : Bool :=
  !(rbHList.contains d || rbOList.contains d || rbUList.contains d)
theorem rb_included_iff (d:ℕ) :
    rbIncluded d = true ↔ d∉rbH ∧ d∉rbO ∧ d∉rbPairs.toFinset.biUnion rbU := by
  simp [rbIncluded, ←List.mem_toFinset, rbH_list_eq, rbO_list_eq, rbU_list_eq, and_assoc]
def rbL : List ℕ := (List.range' 350 1251).filter rbIncluded
theorem rbL_eq : rbL.toFinset = rbBase := by
  ext d
  simp only [rbL,List.mem_toFinset,List.mem_filter,List.mem_range'_1,rb_included_iff,rbBase,rbA,Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_union]
  have hi : d < 350+1251 ↔ d ≤ 1600 := by omega
  rw [hi]
  tauto
theorem rbL_nodup : rbL.Nodup := (List.nodup_range' (s:=350) (n:=1251)).filter _
def rbFloor (a n:ℕ) : ℕ := (((List.range' a n).filter rbIncluded).map (fun d=>10000000000/d)).sum
theorem rbFloor_add (a m n:ℕ) : rbFloor a (m+n) = rbFloor a m + rbFloor (a+m) n := by
  unfold rbFloor
  rw [←List.range'_append_1,List.filter_append,List.map_append,List.sum_append]
theorem rbFloor_0 : rbFloor 350 100 = 1689308048 := by decide +kernel
theorem rbFloor_1 : rbFloor 450 100 = 1291351281 := by decide +kernel
theorem rbFloor_2 : rbFloor 550 100 = 1135872471 := by decide +kernel
theorem rbFloor_3 : rbFloor 650 100 = 901892839 := by decide +kernel
theorem rbFloor_4 : rbFloor 750 100 = 841227457 := by decide +kernel
theorem rbFloor_5 : rbFloor 850 100 = 734841283 := by decide +kernel
theorem rbFloor_6 : rbFloor 950 100 = 651478016 := by decide +kernel
theorem rbFloor_7 : rbFloor 1050 100 = 601423290 := by decide +kernel
theorem rbFloor_8 : rbFloor 1150 100 = 550183866 := by decide +kernel
theorem rbFloor_9 : rbFloor 1250 100 = 500627575 := by decide +kernel
theorem rbFloor_10 : rbFloor 1350 100 = 457302804 := by decide +kernel
theorem rbFloor_11 : rbFloor 1450 100 = 427025594 := by decide +kernel
theorem rbFloor_12 : rbFloor 1550 51 = 222239006 := by decide +kernel
theorem rb_fast_floor : (∑ d∈rbBase,10000000000/d)=10004773530 := by
  rw [←rbL_eq,List.sum_toFinset _ rbL_nodup]
  change rbFloor 350 1251 = 10004773530
  rw [show 1251 = 100+1151 by decide, rbFloor_add, rbFloor_0]
  norm_num only [Nat.reduceAdd]
  rw [show 1151 = 100+1051 by decide, rbFloor_add, rbFloor_1]
  norm_num only [Nat.reduceAdd]
  rw [show 1051 = 100+951 by decide, rbFloor_add, rbFloor_2]
  norm_num only [Nat.reduceAdd]
  rw [show 951 = 100+851 by decide, rbFloor_add, rbFloor_3]
  norm_num only [Nat.reduceAdd]
  rw [show 851 = 100+751 by decide, rbFloor_add, rbFloor_4]
  norm_num only [Nat.reduceAdd]
  rw [show 751 = 100+651 by decide, rbFloor_add, rbFloor_5]
  norm_num only [Nat.reduceAdd]
  rw [show 651 = 100+551 by decide, rbFloor_add, rbFloor_6]
  norm_num only [Nat.reduceAdd]
  rw [show 551 = 100+451 by decide, rbFloor_add, rbFloor_7]
  norm_num only [Nat.reduceAdd]
  rw [show 451 = 100+351 by decide, rbFloor_add, rbFloor_8]
  norm_num only [Nat.reduceAdd]
  rw [show 351 = 100+251 by decide, rbFloor_add, rbFloor_9]
  norm_num only [Nat.reduceAdd]
  rw [show 251 = 100+151 by decide, rbFloor_add, rbFloor_10]
  norm_num only [Nat.reduceAdd]
  rw [show 151 = 100+51 by decide, rbFloor_add, rbFloor_11]
  norm_num only [Nat.reduceAdd]
  rw [rbFloor_12]
theorem rb_fast_pos : ∀ d∈rbBase,0 < d := by
  intro d hd
  have h := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hd).1).1).1
  omega
theorem rb_fast_card_bound : rbBase.card ≤ 1251 := by
  have h : rbBase ⊆ Finset.Icc 350 1600 :=
    Finset.sdiff_subset.trans Finset.sdiff_subset
  have hh := Finset.card_le_card h
  simpa using hh
theorem rb_brackets_one_fast : 1 < rbMass ∧ rbMass-10377*(1/4324320:ℚ) < 1 := by
  obtain ⟨hl,hu⟩:=floor_reciprocal_sum_bounds rbBase 10000000000 (by decide) rb_fast_pos
  rw [rb_fast_floor] at hl hu
  have hc : (rbBase.card:ℚ)≤1251 := by exact_mod_cast rb_fast_card_bound
  change 1 < (∑ d∈rbBase,(1:ℚ)/d) ∧ (∑ d∈rbBase,(1:ℚ)/d)-10377*(1/4324320:ℚ) < 1
  push_cast at hu
  norm_num at hl hu ⊢
  constructor <;> linarith only [hl,hu,hc]
#print axioms rb_brackets_one_fast
end Erdos287
