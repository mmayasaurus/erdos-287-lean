module

public import LucasHalf
public import WideReplay30

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw30 : intervalExcluded (runQ 74745667 90 3) 1850613078847839039919567956774748170 :=
  replay_one 74745667 90 3 3 3 8646 120 24 1850613078847839039919567956774748170
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 74745667 (runP 74745667 90) 3 120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74745667 90) (runQ 74745667 90 3) 3 120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain30 : intervalExcluded (runQ 95357623 52 1) 1850613078847839039919567956774748170 :=
  intervalExcluded_join _ 740570313355511917542635417831997435 _ _ widereplayChain29 rw30 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw31 : intervalExcluded (runQ 93401381 93 1) 4625012370577950831429513528486133755 :=
  replay_one 93401381 93 1 3 2 9665 121 6 4625012370577950831429513528486133755
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 93401381 (runP 93401381 93) 3 121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93401381 93) (runQ 93401381 93 1) 2 121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain31 : intervalExcluded (runQ 95357623 52 1) 4625012370577950831429513528486133755 :=
  intervalExcluded_join _ 1850613078847839039919567956774748170 _ _ widereplayChain30 rw31 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw32 : intervalExcluded (runQ 116741641 92 3) 11561532131662380848060389709808926730 :=
  replay_one 116741641 92 3 3 3 10805 122 24 11561532131662380848060389709808926730
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 116741641 (runP 116741641 92) 3 122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 116741641 92) (runQ 116741641 92 3) 3 122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain32 : intervalExcluded (runQ 95357623 52 1) 11561532131662380848060389709808926730 :=
  intervalExcluded_join _ 4625012370577950831429513528486133755 _ _ widereplayChain31 rw32 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw33 : intervalExcluded (runQ 72959527 96 1) 28902246310599284118966424351130255355 :=
  replay_one 72959527 96 1 3 2 8542 124 6 28902246310599284118966424351130255355
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 72959527 (runP 72959527 96) 3 124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72959527 96) (runQ 72959527 96 1) 2 124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain33 : intervalExcluded (runQ 95357623 52 1) 28902246310599284118966424351130255355 :=
  intervalExcluded_join _ 11561532131662380848060389709808926730 _ _ widereplayChain32 rw33 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw34 : intervalExcluded (runQ 91188659 97 1) 72247098947098333166785598887024394235 :=
  replay_one 91188659 97 1 3 2 9550 125 6 72247098947098333166785598887024394235
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 91188659 (runP 91188659 97) 3 125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91188659 97) (runQ 91188659 97 1) 2 125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain34 : intervalExcluded (runQ 95357623 52 1) 72247098947098333166785598887024394235 :=
  intervalExcluded_join _ 28902246310599284118966424351130255355 _ _ widereplayChain33 rw34 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw35 : intervalExcluded (runQ 113947567 98 1) 180557127127620481273019360967120650235 :=
  replay_one 113947567 98 1 3 2 10675 126 6 180557127127620481273019360967120650235
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 113947567 (runP 113947567 98) 3 126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 113947567 98) (runQ 113947567 98 1) 2 126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain35 : intervalExcluded (runQ 95357623 52 1) 180557127127620481273019360967120650235 :=
  intervalExcluded_join _ 72247098947098333166785598887024394235 _ _ widereplayChain34 rw35 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw36 : intervalExcluded (runQ 71207809 98 3) 451333109098935578149807779890509905930 :=
  replay_one 71207809 98 3 3 3 8439 128 24 451333109098935578149807779890509905930
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 71207809 (runP 71207809 98) 3 128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71207809 98) (runQ 71207809 98 3) 3 128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain36 : intervalExcluded (runQ 95357623 52 1) 451333109098935578149807779890509905930 :=
  intervalExcluded_join _ 180557127127620481273019360967120650235 _ _ widereplayChain35 rw36 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw37 : intervalExcluded (runQ 88987919 101 1) 1128055889334110594938071036070398525435 :=
  replay_one 88987919 101 1 3 2 9434 129 6 1128055889334110594938071036070398525435
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 88987919 (runP 88987919 101) 3 129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 88987919 101) (runQ 88987919 101 1) 2 129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain37 : intervalExcluded (runQ 95357623 52 1) 1128055889334110594938071036070398525435 :=
  intervalExcluded_join _ 451333109098935578149807779890509905930 _ _ widereplayChain36 rw37 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw38 : intervalExcluded (runQ 111215893 100 3) 2819657870327370733926227670837084815370 :=
  replay_one 111215893 100 3 3 3 10546 130 24 2819657870327370733926227670837084815370
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 111215893 (runP 111215893 100) 3 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 111215893 100) (runQ 111215893 100 3) 3 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain38 : intervalExcluded (runQ 95357623 52 1) 2819657870327370733926227670837084815370 :=
  intervalExcluded_join _ 1128055889334110594938071036070398525435 _ _ widereplayChain37 rw38 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw39 : intervalExcluded (runQ 69506443 104 1) 7048790735094337110884377282590739005435 :=
  replay_one 69506443 104 1 3 2 8338 132 6 7048790735094337110884377282590739005435
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 69506443 (runP 69506443 104) 3 132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69506443 104) (runQ 69506443 104 1) 2 132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain39 : intervalExcluded (runQ 95357623 52 1) 7048790735094337110884377282590739005435 :=
  intervalExcluded_join _ 2819657870327370733926227670837084815370 _ _ widereplayChain38 rw39 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw40 : intervalExcluded (runQ 86867621 105 1) 17618846704167735224043591487054004879355 :=
  replay_one 86867621 105 1 3 2 9321 133 6 17618846704167735224043591487054004879355
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 86867621 (runP 86867621 105) 3 133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 86867621 105) (runQ 86867621 105 1) 2 133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain40 : intervalExcluded (runQ 95357623 52 1) 17618846704167735224043591487054004879355 :=
  intervalExcluded_join _ 7048790735094337110884377282590739005435 _ _ widereplayChain39 rw40 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw41 : intervalExcluded (runQ 108573523 104 3) 44042653311949910455257132765780755087370 :=
  replay_one 108573523 104 3 3 3 10420 134 24 44042653311949910455257132765780755087370
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 108573523 (runP 108573523 104) 3 134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 108573523 104) (runQ 108573523 104 3) 3 134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain41 : intervalExcluded (runQ 95357623 52 1) 44042653311949910455257132765780755087370 :=
  intervalExcluded_join _ 17618846704167735224043591487054004879355 _ _ widereplayChain40 rw41 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw42 : intervalExcluded (runQ 67836007 106 3) 110070214388014555235246296469515230248970 :=
  replay_one 67836007 106 3 3 3 8237 136 24 110070214388014555235246296469515230248970
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 67836007 (runP 67836007 106) 3 136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67836007 106) (runQ 67836007 106 3) 3 136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain42 : intervalExcluded (runQ 95357623 52 1) 110070214388014555235246296469515230248970 :=
  intervalExcluded_join _ 44042653311949910455257132765780755087370 _ _ widereplayChain41 rw42 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw43 : intervalExcluded (runQ 84789167 107 3) 275156578407428046944803886156956062187530 :=
  replay_one 84789167 107 3 3 3 9209 137 24 275156578407428046944803886156956062187530
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 84789167 (runP 84789167 107) 3 137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 84789167 107) (runQ 84789167 107 3) 3 137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain43 : intervalExcluded (runQ 95357623 52 1) 275156578407428046944803886156956062187530 :=
  intervalExcluded_join _ 110070214388014555235246296469515230248970 _ _ widereplayChain42 rw43 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw44 : intervalExcluded (runQ 105927607 110 1) 687509476322764771059650503345711181987835 :=
  replay_one 105927607 110 1 3 2 10293 138 6 687509476322764771059650503345711181987835
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 105927607 (runP 105927607 110) 3 138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 105927607 110) (runQ 105927607 110 1) 2 138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain44 : intervalExcluded (runQ 95357623 52 1) 687509476322764771059650503345711181987835 :=
  intervalExcluded_join _ 275156578407428046944803886156956062187530 _ _ widereplayChain43 rw44 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw45 : intervalExcluded (runQ 132409139 109 3) 1718768891177503319517837135486733632143370 :=
  replay_one 132409139 109 3 3 3 11507 139 24 1718768891177503319517837135486733632143370
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 132409139 (runP 132409139 109) 3 139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 132409139 109) (runQ 132409139 109 3) 3 139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain45 : intervalExcluded (runQ 95357623 52 1) 1718768891177503319517837135486733632143370 :=
  intervalExcluded_join _ 687509476322764771059650503345711181987835 _ _ widereplayChain44 rw45 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw46 : intervalExcluded (runQ 82706711 113 1) 4294377957050478721076871145873673352642555 :=
  replay_one 82706711 113 1 3 2 9095 141 6 4294377957050478721076871145873673352642555
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 82706711 (runP 82706711 113) 3 141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 82706711 113) (runQ 82706711 113 1) 2 141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain46 : intervalExcluded (runQ 95357623 52 1) 4294377957050478721076871145873673352642555 :=
  intervalExcluded_join _ 1718768891177503319517837135486733632143370 _ _ widereplayChain45 rw46 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw47 : intervalExcluded (runQ 103367527 114 1) 10734297714332279506649440992681183244451835 :=
  replay_one 103367527 114 1 3 2 10167 142 6 10734297714332279506649440992681183244451835
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 103367527 (runP 103367527 114) 3 142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 103367527 114) (runQ 103367527 114 1) 2 142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain47 : intervalExcluded (runQ 95357623 52 1) 10734297714332279506649440992681183244451835 :=
  intervalExcluded_join _ 4294377957050478721076871145873673352642555 _ _ widereplayChain46 rw47 (by decide +kernel)
#print axioms widereplayChain47
end Erdos287
