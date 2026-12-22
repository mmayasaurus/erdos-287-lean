module

public import LucasHalf

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw0 : intervalExcluded (runQ 47826313 2 1) 765221013 :=
  replay_one 47826313 2 1 2 2 6916 29 4 765221013
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 47826313 (runP 47826313 2) 2 29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 47826313 2) (runQ 47826313 2 1) 2 29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain0 : intervalExcluded (runQ 47826313 2 1) 765221013 :=
  rw0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw1 : intervalExcluded (runQ 95652307 2 1) 1530436917 :=
  replay_one 95652307 2 1 2 2 9781 30 4 1530436917
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95652307 (runP 95652307 2) 2 30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95652307 2) (runQ 95652307 2 1) 2 30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain1 : intervalExcluded (runQ 47826313 2 1) 1530436917 :=
  intervalExcluded_join _ 765221013 _ _ earlyreplayChain0 rw1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw2 : intervalExcluded (runQ 95650601 3 1) 3060819237 :=
  replay_one 95650601 3 1 3 2 9781 31 4 3060819237
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95650601 (runP 95650601 3) 3 31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95650601 3) (runQ 95650601 3 1) 2 31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain2 : intervalExcluded (runQ 47826313 2 1) 3060819237 :=
  intervalExcluded_join _ 1530436917 _ _ earlyreplayChain1 rw2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw3 : intervalExcluded (runQ 95637673 4 1) 6120811077 :=
  replay_one 95637673 4 1 3 2 9780 32 4 6120811077
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95637673 (runP 95637673 4) 3 32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95637673 4) (runQ 95637673 4 1) 2 32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain3 : intervalExcluded (runQ 47826313 2 1) 6120811077 :=
  intervalExcluded_join _ 3060819237 _ _ earlyreplayChain2 rw3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw4 : intervalExcluded (runQ 95635571 5 1) 12241353093 :=
  replay_one 95635571 5 1 3 2 9780 33 4 12241353093
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95635571 (runP 95635571 5) 3 33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95635571 5) (runQ 95635571 5 1) 2 33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain4 : intervalExcluded (runQ 47826313 2 1) 12241353093 :=
  intervalExcluded_join _ 6120811077 _ _ earlyreplayChain3 rw4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw5 : intervalExcluded (runQ 95632507 6 1) 24481921797 :=
  replay_one 95632507 6 1 3 2 9780 34 4 24481921797
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95632507 (runP 95632507 6) 3 34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95632507 6) (runQ 95632507 6 1) 2 34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain5 : intervalExcluded (runQ 47826313 2 1) 24481921797 :=
  intervalExcluded_join _ 12241353093 _ _ earlyreplayChain4 rw5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw6 : intervalExcluded (runQ 95630609 7 1) 48962871813 :=
  replay_one 95630609 7 1 3 2 9780 35 4 48962871813
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95630609 (runP 95630609 7) 3 35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95630609 7) (runQ 95630609 7 1) 2 35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain6 : intervalExcluded (runQ 47826313 2 1) 48962871813 :=
  intervalExcluded_join _ 24481921797 _ _ earlyreplayChain5 rw6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw7 : intervalExcluded (runQ 95616247 8 1) 97911036933 :=
  replay_one 95616247 8 1 3 2 9779 36 4 97911036933
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95616247 (runP 95616247 8) 3 36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95616247 8) (runQ 95616247 8 1) 2 36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain7 : intervalExcluded (runQ 47826313 2 1) 97911036933 :=
  intervalExcluded_join _ 48962871813 _ _ earlyreplayChain6 rw7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw8 : intervalExcluded (runQ 95614139 9 1) 195817756677 :=
  replay_one 95614139 9 1 3 2 9779 37 4 195817756677
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95614139 (runP 95614139 9) 3 37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95614139 9) (runQ 95614139 9 1) 2 37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain8 : intervalExcluded (runQ 47826313 2 1) 195817756677 :=
  intervalExcluded_join _ 97911036933 _ _ earlyreplayChain7 rw8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw9 : intervalExcluded (runQ 95610787 10 1) 391621783557 :=
  replay_one 95610787 10 1 3 2 9779 38 4 391621783557
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95610787 (runP 95610787 10) 3 38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95610787 10) (runQ 95610787 10 1) 2 38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain9 : intervalExcluded (runQ 47826313 2 1) 391621783557 :=
  intervalExcluded_join _ 195817756677 _ _ earlyreplayChain8 rw9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw10 : intervalExcluded (runQ 95610731 11 1) 783243108357 :=
  replay_one 95610731 11 1 3 2 9779 39 4 783243108357
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95610731 (runP 95610731 11) 3 39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95610731 11) (runQ 95610731 11 1) 2 39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain10 : intervalExcluded (runQ 47826313 2 1) 783243108357 :=
  intervalExcluded_join _ 391621783557 _ _ earlyreplayChain9 rw10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw11 : intervalExcluded (runQ 95610667 12 1) 1566485168133 :=
  replay_one 95610667 12 1 3 2 9779 40 4 1566485168133
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95610667 (runP 95610667 12) 3 40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95610667 12) (runQ 95610667 12 1) 2 40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain11 : intervalExcluded (runQ 47826313 2 1) 1566485168133 :=
  intervalExcluded_join _ 783243108357 _ _ earlyreplayChain10 rw11 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw12 : intervalExcluded (runQ 95609141 13 1) 3132920332293 :=
  replay_one 95609141 13 1 3 2 9778 41 4 3132920332293
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95609141 (runP 95609141 13) 3 41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95609141 13) (runQ 95609141 13 1) 2 41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain12 : intervalExcluded (runQ 47826313 2 1) 3132920332293 :=
  intervalExcluded_join _ 1566485168133 _ _ earlyreplayChain11 rw12 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw13 : intervalExcluded (runQ 95608543 14 1) 6265801474053 :=
  replay_one 95608543 14 1 3 2 9778 42 4 6265801474053
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95608543 (runP 95608543 14) 3 42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95608543 14) (runQ 95608543 14 1) 2 42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain13 : intervalExcluded (runQ 47826313 2 1) 6265801474053 :=
  intervalExcluded_join _ 3132920332293 _ _ earlyreplayChain12 rw13 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw14 : intervalExcluded (runQ 95607569 15 1) 12531475283973 :=
  replay_one 95607569 15 1 3 2 9778 43 4 12531475283973
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95607569 (runP 95607569 15) 3 43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95607569 15) (runQ 95607569 15 1) 2 43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain14 : intervalExcluded (runQ 47826313 2 1) 12531475283973 :=
  intervalExcluded_join _ 6265801474053 _ _ earlyreplayChain13 rw14 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw15 : intervalExcluded (runQ 95604577 16 1) 25062166233093 :=
  replay_one 95604577 16 1 3 2 9778 44 4 25062166233093
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95604577 (runP 95604577 16) 3 44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95604577 16) (runQ 95604577 16 1) 2 44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain15 : intervalExcluded (runQ 47826313 2 1) 25062166233093 :=
  intervalExcluded_join _ 12531475283973 _ _ earlyreplayChain14 rw15 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw16 : intervalExcluded (runQ 95599499 17 1) 50121670131717 :=
  replay_one 95599499 17 1 3 2 9778 45 4 50121670131717
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95599499 (runP 95599499 17) 3 45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95599499 17) (runQ 95599499 17 1) 2 45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain16 : intervalExcluded (runQ 47826313 2 1) 50121670131717 :=
  intervalExcluded_join _ 25062166233093 _ _ earlyreplayChain15 rw16 (by decide +kernel)
#print axioms earlyreplayChain16
end Erdos287
