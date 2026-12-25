module
public import CutCountEnvelope
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def cutD27:ℕ:=80313433200
def cutT27_27:CountTable:=#[#[(some (0,0),some (0,0)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]]
theorem cutTEq27_27:countTable cutD27 16 6 16 (List.range' 27 0)=cutT27_27:=by decide +kernel
def cutT27_26:CountTable:=#[#[(some (0,0),none),(some (3088978200,3088978200),some (3088978200,3088978200)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]]
theorem cutTEq27_26:countTable cutD27 16 6 16 (List.range' 26 1)=cutT27_26:=by
  change countTable cutD27 16 6 16 (26::List.range' 27 0)=_
  rw [countTable_cons_eq cutD27 16 6 16 26 _ _ cutTEq27_27]
  decide +kernel
def cutT27_25:CountTable:=#[#[(none,none),(some (3088978200,3212537328),some (3212537328,3212537328)),(some (6301515528,6301515528),some (6301515528,6301515528)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]]
theorem cutTEq27_25:countTable cutD27 16 6 16 (List.range' 25 2)=cutT27_25:=by
  change countTable cutD27 16 6 16 (25::List.range' 26 1)=_
  rw [countTable_cons_eq cutD27 16 6 16 25 _ _ cutTEq27_26]
  decide +kernel
def cutT27_24:CountTable:=#[#[(none,none),(some (3212537328,3212537328),none),(some (6301515528,6558930378),some (6435371250,6558930378)),(some (9647908578,9647908578),some (9647908578,9647908578)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]]
theorem cutTEq27_24:countTable cutD27 16 6 16 (List.range' 24 3)=cutT27_24:=by
  change countTable cutD27 16 6 16 (24::List.range' 25 2)=_
  rw [countTable_cons_eq cutD27 16 6 16 24 _ _ cutTEq27_25]
  decide +kernel
def cutT27_23:CountTable:=#[#[(none,none),(none,none),(some (6435371250,6704425728),some (6704425728,6704425728)),(some (9647908578,10050818778),some (9793403928,10050818778)),(some (13139796978,13139796978),some (13139796978,13139796978)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]]
theorem cutTEq27_23:countTable cutD27 16 6 16 (List.range' 23 4)=cutT27_23:=by
  change countTable cutD27 16 6 16 (23::List.range' 24 3)=_
  rw [countTable_cons_eq cutD27 16 6 16 23 _ _ cutTEq27_24]
  decide +kernel
def cutT27_22:CountTable:=#[#[(none,none),(none,none),(some (6704425728,6704425728),none),(some (9793403928,10355036328),some (10085981850,10355036328)),(some (13139796978,13701429378),some (13298519178,13701429378)),(some (16790407578,16790407578),some (16790407578,16790407578)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]]
theorem cutTEq27_22:countTable cutD27 16 6 16 (List.range' 22 5)=cutT27_22:=by
  change countTable cutD27 16 6 16 (22::List.range' 23 4)=_
  rw [countTable_cons_eq cutD27 16 6 16 22 _ _ cutTEq27_23]
  decide +kernel
def cutT27_21:CountTable:=#[#[(none,none),(none,none),(none,none),(some (10085981850,10528874928),some (10528874928,10528874928)),(some (13298519178,14179485528),some (13617853128,14179485528)),(some (16790407578,17525878578),some (16964246178,17525878578)),(some (20614856778,20614856778),some (20614856778,20614856778)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]]
theorem cutTEq27_21:countTable cutD27 16 6 16 (List.range' 21 6)=cutT27_21:=by
  change countTable cutD27 16 6 16 (21::List.range' 22 5)=_
  rw [countTable_cons_eq cutD27 16 6 16 21 _ _ cutTEq27_22]
  decide +kernel
def cutT27_20:CountTable:=#[#[(none,none),(none,none),(none,none),(some (10528874928,10528874928),none),(some (13617853128,14544546588),some (14101653510,14544546588)),(some (16964246178,18195157188),some (17314190838,18195157188)),(some (20614856778,21541550238),some (20806079238,21541550238)),(some (24630528438,24630528438),some (24630528438,24630528438)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]]
theorem cutTEq27_20:countTable cutD27 16 6 16 (List.range' 20 7)=cutT27_20:=by
  change countTable cutD27 16 6 16 (20::List.range' 21 6)=_
  rw [countTable_cons_eq cutD27 16 6 16 20 _ _ cutTEq27_21]
  decide +kernel
def cutT27_19:CountTable:=#[#[(none,none),(none,none),(none,none),(none,none),(some (14101653510,14755897728),some (14755897728,14755897728)),(some (17314190838,18771569388),some (17844875928,18771569388)),(some (20806079238,22422179988),some (21191268978,22422179988)),(some (24630528438,25768573038),some (24841879578,25768573038)),(some (28857551238,28857551238),some (28857551238,28857551238)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]]
theorem cutTEq27_19:countTable cutD27 16 6 16 (List.range' 19 8)=cutT27_19:=by
  change countTable cutD27 16 6 16 (19::List.range' 20 7)=_
  rw [countTable_cons_eq cutD27 16 6 16 19 _ _ cutTEq27_20]
  decide +kernel
def cutT27_18:CountTable:=#[#[(none,none),(none,none),(none,none),(none,none),(some (14755897728,14755897728),none),(some (17844875928,19217755128),some (18563510910,19217755128)),(some (21191268978,23233426788),some (21776048238,23233426788)),(some (24841879578,26884037388),some (25267936638,26884037388)),(some (28857551238,30230430438),some (29092385838,30230430438)),(some (33319408638,33319408638),some (33319408638,33319408638)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]]
theorem cutTEq27_18:countTable cutD27 16 6 16 (List.range' 18 9)=cutT27_18:=by
  change countTable cutD27 16 6 16 (18::List.range' 19 8)=_
  rw [countTable_cons_eq cutD27 16 6 16 18 _ _ cutTEq27_19]
  decide +kernel
def cutT27_17:CountTable:=#[#[(none,none),(none,none),(none,none),(none,none),(none,none),(some (18563510910,19480217328),some (19480217328,19480217328)),(some (21776048238,23942074728),some (22569195528,23942074728)),(some (25267936638,27957746388),some (25915588578,27957746388)),(some (29092385838,31608356988),some (29566199178,31608356988)),(some (33319408638,34954750038),some (33581870838,34954750038)),(some (38043728238,38043728238),some (38043728238,38043728238)),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]]
theorem cutTEq27_17:countTable cutD27 16 6 16 (List.range' 17 10)=cutT27_17:=by
  change countTable cutD27 16 6 16 (17::List.range' 18 9)=_
  rw [countTable_cons_eq cutD27 16 6 16 17 _ _ cutTEq27_18]
  decide +kernel
def cutT27_16:CountTable:=#[#[(none,none),(none,none),(none,none),(none,none),(none,none),(some (19480217328,19480217328),none),(some (22569195528,23942074728),none),(some (25915588578,27957746388),none),(some (29566199178,31608356988),none),(some (33581870838,34954750038),none),(some (38043728238,38043728238),none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(some (23583100485,24499806903),some (23583100485,24499806903)),(some (26795637813,28961664303),some (26795637813,28961664303)),(some (30287526213,32977335963),some (30287526213,32977335963)),(some (34111975413,36627946563),some (34111975413,36627946563)),(some (38338998213,39974339613),some (38338998213,39974339613)),(some (43063317813,43063317813),some (43063317813,43063317813)),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]]
theorem cutTEq27_16:countTable cutD27 16 6 16 (List.range' 16 11)=cutT27_16:=by
  change countTable cutD27 16 6 16 (16::List.range' 17 10)=_
  rw [countTable_cons_eq cutD27 16 6 16 16 _ _ cutTEq27_17]
  decide +kernel
def cutT27_15:CountTable:=#[#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(some (23583100485,24834446208),some (24834446208,24834446208)),(some (26795637813,29296303608),some (27923424408,29296303608)),(some (30287526213,33311975268),some (31269817458,33311975268)),(some (34111975413,36962585868),some (34920428058,36962585868)),(some (38338998213,40308978918),some (38936099718,40308978918)),(some (43063317813,43397957118),some (43397957118,43397957118)),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(some (28937329365,29854035783),some (28937329365,29854035783)),(some (32149866693,34315893183),some (32149866693,34315893183)),(some (35641755093,38331564843),some (35641755093,38331564843)),(some (39466204293,41982175443),some (39466204293,41982175443)),(some (43693227093,45328568493),some (43693227093,45328568493)),(some (48417546693,48417546693),some (48417546693,48417546693)),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]]
theorem cutTEq27_15:countTable cutD27 16 6 16 (List.range' 15 12)=cutT27_15:=by
  change countTable cutD27 16 6 16 (15::List.range' 16 11)=_
  rw [countTable_cons_eq cutD27 16 6 16 15 _ _ cutTEq27_16]
  decide +kernel
def cutT27_14:CountTable:=#[#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(some (24834446208,24834446208),none),(some (27923424408,29296303608),none),(some (31269817458,33311975268),none),(some (34920428058,36962585868),none),(some (38936099718,40308978918),none),(some (43397957118,43397957118),none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(some (28937329365,30571120008),some (29319774285,30571120008)),(some (32149866693,35032977408),some (32532311613,35032977408)),(some (35641755093,39048649068),some (36024200013,39048649068)),(some (39466204293,42699259668),some (39848649213,42699259668)),(some (43693227093,46045652718),some (44075672013,46045652718)),(some (48417546693,49134630918),some (48799991613,49134630918)),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(some (34674003165,35590709583),some (34674003165,35590709583)),(some (37886540493,40052566983),some (37886540493,40052566983)),(some (41378428893,44068238643),some (41378428893,44068238643)),(some (45202878093,47718849243),some (45202878093,47718849243)),(some (49429900893,51065242293),some (49429900893,51065242293)),(some (54154220493,54154220493),some (54154220493,54154220493)),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]]
theorem cutTEq27_14:countTable cutD27 16 6 16 (List.range' 14 13)=cutT27_14:=by
  change countTable cutD27 16 6 16 (14::List.range' 15 12)=_
  rw [countTable_cons_eq cutD27 16 6 16 14 _ _ cutTEq27_15]
  decide +kernel
def cutT27_13:CountTable:=#[#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(some (29319774285,31012402608),some (31012402608,31012402608)),(some (32532311613,35474260008),some (34101380808,35474260008)),(some (36024200013,39489931668),some (37447773858,39489931668)),(some (39848649213,43140542268),some (41098384458,43140542268)),(some (44075672013,46486935318),some (45114056118,46486935318)),(some (48799991613,49575913518),some (49575913518,49575913518)),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(some (34674003165,36749076408),some (35115285765,36749076408)),(some (37886540493,41210933808),some (38327823093,41210933808)),(some (41378428893,45226605468),some (41819711493,45226605468)),(some (45202878093,48877216068),some (45644160693,48877216068)),(some (49429900893,52223609118),some (49871183493,52223609118)),(some (54154220493,55312587318),some (54595503093,55312587318)),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(some (40851959565,41768665983),some (40851959565,41768665983)),(some (44064496893,46230523383),some (44064496893,46230523383)),(some (47556385293,50246195043),some (47556385293,50246195043)),(some (51380834493,53896805643),some (51380834493,53896805643)),(some (55607857293,57243198693),some (55607857293,57243198693)),(some (60332176893,60332176893),some (60332176893,60332176893)),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]]
theorem cutTEq27_13:countTable cutD27 16 6 16 (List.range' 13 14)=cutT27_13:=by
  change countTable cutD27 16 6 16 (13::List.range' 14 13)=_
  rw [countTable_cons_eq cutD27 16 6 16 13 _ _ cutTEq27_14]
  decide +kernel
def cutT27_12:CountTable:=#[#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(some (31012402608,31012402608),none),(some (34101380808,35474260008),none),(some (37447773858,39489931668),none),(some (41098384458,43140542268),none),(some (45114056118,46486935318),none),(some (49575913518,49575913518),none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(some (35115285765,37705188708),some (36012560385,37705188708)),(some (38327823093,42167046108),some (39225097713,42167046108)),(some (41819711493,46182717768),some (42716986113,46182717768)),(some (45644160693,49833328368),some (46541435313,49833328368)),(some (49871183493,53179721418),some (50768458113,53179721418)),(some (54595503093,56268699618),some (55492777713,56268699618)),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(some (40851959565,43441862508),some (41366789265,43441862508)),(some (44064496893,47903719908),some (44579326593,47903719908)),(some (47556385293,51919391568),some (48071214993,51919391568)),(some (51380834493,55570002168),some (51895664193,55570002168)),(some (55607857293,58916395218),some (56122686993,58916395218)),(some (60332176893,62005373418),some (60847006593,62005373418)),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(some (47544745665,48461452083),some (47544745665,48461452083)),(some (50757282993,52923309483),some (50757282993,52923309483)),(some (54249171393,56938981143),some (54249171393,56938981143)),(some (58073620593,60589591743),some (58073620593,60589591743)),(some (62300643393,63935984793),some (62300643393,63935984793)),(some (67024962993,67024962993),some (67024962993,67024962993)),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)]]
theorem cutTEq27_12:countTable cutD27 16 6 16 (List.range' 12 15)=cutT27_12:=by
  change countTable cutD27 16 6 16 (12::List.range' 13 14)=_
  rw [countTable_cons_eq cutD27 16 6 16 12 _ _ cutTEq27_13]
  decide +kernel
def cutT27_11:CountTable:=#[#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(some (36012560385,38313623808),some (38313623808,38313623808)),(some (39225097713,42775481208),some (41402602008,42775481208)),(some (42716986113,46791152868),some (44748995058,46791152868)),(some (46541435313,50441763468),some (48399605658,50441763468)),(some (50768458113,53788156518),some (52415277318,53788156518)),(some (55492777713,56877134718),some (56877134718,56877134718)),(none,none),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(some (41366789265,45006409908),some (42416506965,45006409908)),(some (44579326593,49468267308),some (45629044293,49468267308)),(some (48071214993,53483938968),some (49120932693,53483938968)),(some (51895664193,57134549568),some (52945381893,57134549568)),(some (56122686993,60480942618),some (57172404693,60480942618)),(some (60847006593,63569920818),some (61896724293,63569920818)),(none,none),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(some (47544745665,50743083708),some (48153180765,50743083708)),(some (50757282993,55204941108),some (51365718093,55204941108)),(some (54249171393,59220612768),some (54857606493,59220612768)),(some (58073620593,62871223368),some (58682055693,62871223368)),(some (62300643393,66217616418),some (62909078493,66217616418)),(some (67024962993,69306594618),some (67633398093,69306594618)),(none,none)],
#[(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(none,none),(some (54845966865,55762673283),some (54845966865,55762673283)),(some (58058504193,60224530683),some (58058504193,60224530683)),(some (61550392593,64240202343),some (61550392593,64240202343)),(some (65374841793,67890812943),some (65374841793,67890812943)),(some (69601864593,71237205993),some (69601864593,71237205993)),(some (74326184193,74326184193),some (74326184193,74326184193))]]
theorem cutTEq27_11:countTable cutD27 16 6 16 (List.range' 11 16)=cutT27_11:=by
  change countTable cutD27 16 6 16 (11::List.range' 12 15)=_
  rw [countTable_cons_eq cutD27 16 6 16 11 _ _ cutTEq27_12]
  decide +kernel
theorem cutCheck27:allCountsExcluded (countTable cutD27 16 6 16 (List.range' 11 16)) true 6 16 (cutD27-cutD27/10-cutD27/27)=true:=by
  rw [cutTEq27_11]
  decide +kernel
theorem cutExclusion27 (B:List ℕ) (ho:B.Pairwise (·<·)) (hb:∀ d∈B,10≤d∧d≤27) (hends:10∈B∧27∈B) (hg:∀ d,10≤d→d<27→d∈B∨d+1∈B) (hs:unitSum B=1):False:=by
  exact count_gap_interval_obstruction 10 27 16 cutD27 6 16 B (by decide) (by decide +kernel) ho hb hends hg (by decide) (by decide) cutCheck27 hs
#print axioms cutExclusion27
end Erdos287
