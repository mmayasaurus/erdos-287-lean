module

public import LucasHalf
public import WideReplay12

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw12 : intervalExcluded (runQ 86519287 66 3) 127679931578306068072481423370 :=
  replay_one 86519287 66 3 3 3 9302 96 24 127679931578306068072481423370
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 86519287 (runP 86519287 66) 3 96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 86519287 66) (runQ 86519287 66 3) 3 96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain12 : intervalExcluded (runQ 95357623 52 1) 127679931578306068072481423370 :=
  intervalExcluded_join _ 51090035240397545852905717770 _ _ widereplayChain11 rw12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw13 : intervalExcluded (runQ 108141107 67 3) 319176211948262481316460625930 :=
  replay_one 108141107 67 3 3 3 10400 97 24 319176211948262481316460625930
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 108141107 (runP 108141107 67) 3 97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 108141107 67) (runQ 108141107 67 3) 3 97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain13 : intervalExcluded (runQ 95357623 52 1) 319176211948262481316460625930 :=
  intervalExcluded_join _ 127679931578306068072481423370 _ _ widereplayChain12 rw13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw14 : intervalExcluded (runQ 67582643 69 3) 797875020317362120034688696330 :=
  replay_one 67582643 69 3 3 3 8221 99 24 797875020317362120034688696330
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 67582643 (runP 67582643 69) 3 99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67582643 69) (runQ 67582643 69 3) 3 99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain14 : intervalExcluded (runQ 95357623 52 1) 797875020317362120034688696330 :=
  intervalExcluded_join _ 319176211948262481316460625930 _ _ widereplayChain13 rw14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw15 : intervalExcluded (runQ 84453547 72 1) 1994102998561281384641000898555 :=
  replay_one 84453547 72 1 3 2 9190 100 6 1994102998561281384641000898555
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 84453547 (runP 84453547 72) 3 100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 84453547 72) (runQ 84453547 72 1) 2 100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain15 : intervalExcluded (runQ 95357623 52 1) 1994102998561281384641000898555 :=
  intervalExcluded_join _ 797875020317362120034688696330 _ _ widereplayChain14 rw15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw16 : intervalExcluded (runQ 105558587 71 3) 4984863332278794539490628075530 :=
  replay_one 105558587 71 3 3 3 10275 101 24 4984863332278794539490628075530
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 105558587 (runP 105558587 71) 3 101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 105558587 71) (runQ 105558587 71 3) 3 101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain16 : intervalExcluded (runQ 95357623 52 1) 4984863332278794539490628075530 :=
  intervalExcluded_join _ 1994102998561281384641000898555 _ _ widereplayChain15 rw16 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw17 : intervalExcluded (runQ 131939893 74 1) 12461370569132146448860247490555 :=
  replay_one 131939893 74 1 3 2 11487 102 6 12461370569132146448860247490555
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 131939893 (runP 131939893 74) 3 102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 131939893 74) (runQ 131939893 74 1) 2 102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain17 : intervalExcluded (runQ 95357623 52 1) 12461370569132146448860247490555 :=
  intervalExcluded_join _ 4984863332278794539490628075530 _ _ widereplayChain16 rw17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw18 : intervalExcluded (runQ 82455577 74 3) 31150836252038176950447358607370 :=
  replay_one 82455577 74 3 3 3 9081 104 24 31150836252038176950447358607370
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 82455577 (runP 82455577 74) 3 104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 82455577 74) (runQ 82455577 74 3) 3 104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain18 : intervalExcluded (runQ 95357623 52 1) 31150836252038176950447358607370 :=
  intervalExcluded_join _ 12461370569132146448860247490555 _ _ widereplayChain17 rw18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw19 : intervalExcluded (runQ 103056269 77 1) 77867115292031687852354793635835 :=
  replay_one 103056269 77 1 3 2 10152 105 6 77867115292031687852354793635835
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 103056269 (runP 103056269 77) 3 105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 103056269 77) (runQ 103056269 77 1) 2 105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain19 : intervalExcluded (runQ 95357623 52 1) 77867115292031687852354793635835 :=
  intervalExcluded_join _ 31150836252038176950447358607370 _ _ widereplayChain18 rw19 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw20 : intervalExcluded (runQ 128787391 76 3) 194618002775880896053614498283530 :=
  replay_one 128787391 76 3 3 3 11349 106 24 194618002775880896053614498283530
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 128787391 (runP 128787391 76) 3 106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 128787391 76) (runQ 128787391 76 3) 3 106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain20 : intervalExcluded (runQ 95357623 52 1) 194618002775880896053614498283530 :=
  intervalExcluded_join _ 77867115292031687852354793635835 _ _ widereplayChain19 rw20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw21 : intervalExcluded (runQ 80475607 80 1) 486445195757298944571942801244155 :=
  replay_one 80475607 80 1 3 2 8971 108 6 486445195757298944571942801244155
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 80475607 (runP 80475607 80) 3 108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80475607 80) (runQ 80475607 80 1) 2 108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain21 : intervalExcluded (runQ 95357623 52 1) 486445195757298944571942801244155 :=
  intervalExcluded_join _ 194618002775880896053614498283530 _ _ widereplayChain20 rw21 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw22 : intervalExcluded (runQ 100555067 79 3) 1215636167893789508427342329937930 :=
  replay_one 100555067 79 3 3 3 10028 109 24 1215636167893789508427342329937930
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 100555067 (runP 100555067 79) 3 109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100555067 79) (runQ 100555067 79 3) 3 109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain22 : intervalExcluded (runQ 95357623 52 1) 1215636167893789508427342329937930 :=
  intervalExcluded_join _ 486445195757298944571942801244155 _ _ widereplayChain21 rw22 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw23 : intervalExcluded (runQ 125678491 80 3) 3038719454802095924032951361208330 :=
  replay_one 125678491 80 3 3 3 11211 110 24 3038719454802095924032951361208330
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 125678491 (runP 125678491 80) 3 110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 125678491 80) (runQ 125678491 80 3) 3 110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain23 : intervalExcluded (runQ 95357623 52 1) 3038719454802095924032951361208330 :=
  intervalExcluded_join _ 1215636167893789508427342329937930 _ _ widereplayChain22 rw23 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw24 : intervalExcluded (runQ 78532687 82 3) 7595215439841130687861474941992970 :=
  replay_one 78532687 82 3 3 3 8862 112 24 7595215439841130687861474941992970
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 78532687 (runP 78532687 82) 3 112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78532687 82) (runQ 78532687 82 3) 3 112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain24 : intervalExcluded (runQ 95357623 52 1) 7595215439841130687861474941992970 :=
  intervalExcluded_join _ 3038719454802095924032951361208330 _ _ widereplayChain23 rw24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw25 : intervalExcluded (runQ 98151227 83 3) 18985208407545043303585366220472330 :=
  replay_one 98151227 83 3 3 3 9908 113 24 18985208407545043303585366220472330
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 98151227 (runP 98151227 83) 3 113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 98151227 83) (runQ 98151227 83 3) 3 113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain25 : intervalExcluded (runQ 95357623 52 1) 18985208407545043303585366220472330 :=
  intervalExcluded_join _ 7595215439841130687861474941992970 _ _ widereplayChain24 rw25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw26 : intervalExcluded (runQ 122661247 86 1) 47452271540616791683852930163671035 :=
  replay_one 122661247 86 1 3 2 11076 114 6 47452271540616791683852930163671035
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 122661247 (runP 122661247 86) 3 114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 122661247 86) (runQ 122661247 86 1) 2 114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain26 : intervalExcluded (runQ 95357623 52 1) 47452271540616791683852930163671035 :=
  intervalExcluded_join _ 18985208407545043303585366220472330 _ _ widereplayChain25 rw26 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw27 : intervalExcluded (runQ 76610179 86 3) 118548510001150018678863892179845130 :=
  replay_one 76610179 86 3 3 3 8753 116 24 118548510001150018678863892179845130
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 76610179 (runP 76610179 86) 3 116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 76610179 86) (runQ 76610179 86 3) 3 116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain27 : intervalExcluded (runQ 95357623 52 1) 118548510001150018678863892179845130 :=
  intervalExcluded_join _ 47452271540616791683852930163671035 _ _ widereplayChain26 rw27 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw28 : intervalExcluded (runQ 95760281 87 3) 296363715057797635790493455860367370 :=
  replay_one 95760281 87 3 3 3 9786 117 24 296363715057797635790493455860367370
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95760281 (runP 95760281 87) 3 117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95760281 87) (runQ 95760281 87 3) 3 117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain28 : intervalExcluded (runQ 95357623 52 1) 296363715057797635790493455860367370 :=
  intervalExcluded_join _ 118548510001150018678863892179845130 _ _ widereplayChain27 rw28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw29 : intervalExcluded (runQ 119645587 90 1) 740570313355511917542635417831997435 :=
  replay_one 119645587 90 1 3 2 10939 118 6 740570313355511917542635417831997435
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 119645587 (runP 119645587 90) 3 118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 119645587 90) (runQ 119645587 90 1) 2 118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain29 : intervalExcluded (runQ 95357623 52 1) 740570313355511917542635417831997435 :=
  intervalExcluded_join _ 296363715057797635790493455860367370 _ _ widereplayChain28 rw29 (by decide +kernel)
#print axioms widereplayChain29
end Erdos287
