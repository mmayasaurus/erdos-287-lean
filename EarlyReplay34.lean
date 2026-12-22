module

public import LucasHalf
public import EarlyReplay17

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw17 : intervalExcluded (runQ 95592907 18 1) 100236428050437 :=
  replay_one 95592907 18 1 3 2 9778 46 4 100236428050437
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95592907 (runP 95592907 18) 3 46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95592907 18) (runQ 95592907 18 1) 2 46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain17 : intervalExcluded (runQ 47826313 2 1) 100236428050437 :=
  intervalExcluded_join _ 50121670131717 _ _ earlyreplayChain16 rw17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw18 : intervalExcluded (runQ 95576609 19 1) 200438676717573 :=
  replay_one 95576609 19 1 3 2 9777 47 4 200438676717573
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95576609 (runP 95576609 19) 3 47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95576609 19) (runQ 95576609 19 1) 2 47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain18 : intervalExcluded (runQ 47826313 2 1) 200438676717573 :=
  intervalExcluded_join _ 100236428050437 _ _ earlyreplayChain17 rw18 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw19 : intervalExcluded (runQ 95561647 20 1) 400814598258693 :=
  replay_one 95561647 20 1 3 2 9776 48 4 400814598258693
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95561647 (runP 95561647 20) 3 48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95561647 20) (runQ 95561647 20 1) 2 48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain19 : intervalExcluded (runQ 47826313 2 1) 400814598258693 :=
  intervalExcluded_join _ 200438676717573 _ _ earlyreplayChain18 rw19 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw20 : intervalExcluded (runQ 95558681 21 1) 801604315906053 :=
  replay_one 95558681 21 1 3 2 9776 49 4 801604315906053
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95558681 (runP 95558681 21) 3 49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95558681 21) (runQ 95558681 21 1) 2 49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain20 : intervalExcluded (runQ 47826313 2 1) 801604315906053 :=
  intervalExcluded_join _ 400814598258693 _ _ earlyreplayChain19 rw20 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw21 : intervalExcluded (runQ 95543293 22 1) 1602950464012293 :=
  replay_one 95543293 22 1 3 2 9775 50 4 1602950464012293
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95543293 (runP 95543293 22) 3 50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95543293 22) (runQ 95543293 22 1) 2 50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain21 : intervalExcluded (runQ 47826313 2 1) 1602950464012293 :=
  intervalExcluded_join _ 801604315906053 _ _ earlyreplayChain20 rw21 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw22 : intervalExcluded (runQ 95528861 23 1) 3205416670461957 :=
  replay_one 95528861 23 1 3 2 9774 51 4 3205416670461957
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95528861 (runP 95528861 23) 3 51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95528861 23) (runQ 95528861 23 1) 2 51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain22 : intervalExcluded (runQ 47826313 2 1) 3205416670461957 :=
  intervalExcluded_join _ 1602950464012293 _ _ earlyreplayChain21 rw22 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw23 : intervalExcluded (runQ 95527867 24 1) 6410766634713093 :=
  replay_one 95527867 24 1 3 2 9774 52 4 6410766634713093
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95527867 (runP 95527867 24) 3 52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95527867 24) (runQ 95527867 24 1) 2 52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain23 : intervalExcluded (runQ 47826313 2 1) 6410766634713093 :=
  intervalExcluded_join _ 3205416670461957 _ _ earlyreplayChain22 rw23 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw24 : intervalExcluded (runQ 95527469 25 1) 12821479850770437 :=
  replay_one 95527469 25 1 3 2 9774 53 4 12821479850770437
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95527469 (runP 95527469 25) 3 53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95527469 25) (runQ 95527469 25 1) 2 53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain24 : intervalExcluded (runQ 47826313 2 1) 12821479850770437 :=
  intervalExcluded_join _ 6410766634713093 _ _ earlyreplayChain23 rw24 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw25 : intervalExcluded (runQ 95525161 24 3) 25642340152508433 :=
  replay_one 95525161 24 3 3 3 9774 54 16 25642340152508433
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95525161 (runP 95525161 24) 3 54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95525161 24) (runQ 95525161 24 3) 3 54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain25 : intervalExcluded (runQ 47826313 2 1) 25642340152508433 :=
  intervalExcluded_join _ 12821479850770437 _ _ earlyreplayChain24 rw25 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw26 : intervalExcluded (runQ 95524469 27 1) 51284308790345733 :=
  replay_one 95524469 27 1 3 2 9774 55 4 51284308790345733
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95524469 (runP 95524469 27) 3 55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95524469 27) (runQ 95524469 27 1) 2 55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain26 : intervalExcluded (runQ 47826313 2 1) 51284308790345733 :=
  intervalExcluded_join _ 25642340152508433 _ _ earlyreplayChain25 rw26 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw27 : intervalExcluded (runQ 95521117 28 1) 102565018398097413 :=
  replay_one 95521117 28 1 3 2 9774 56 4 102565018398097413
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95521117 (runP 95521117 28) 3 56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95521117 28) (runQ 95521117 28 1) 2 56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain27 : intervalExcluded (runQ 47826313 2 1) 102565018398097413 :=
  intervalExcluded_join _ 51284308790345733 _ _ earlyreplayChain26 rw27 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw28 : intervalExcluded (runQ 95505791 29 1) 205097124461805573 :=
  replay_one 95505791 29 1 3 2 9773 57 4 205097124461805573
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95505791 (runP 95505791 29) 3 57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95505791 29) (runQ 95505791 29 1) 2 57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain28 : intervalExcluded (runQ 47826313 2 1) 205097124461805573 :=
  intervalExcluded_join _ 102565018398097413 _ _ earlyreplayChain27 rw28 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw29 : intervalExcluded (runQ 95505673 28 3) 410193742117470225 :=
  replay_one 95505673 28 3 3 3 9773 58 16 410193742117470225
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95505673 (runP 95505673 28) 3 58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95505673 28) (runQ 95505673 28 3) 3 58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain29 : intervalExcluded (runQ 47826313 2 1) 410193742117470225 :=
  intervalExcluded_join _ 205097124461805573 _ _ earlyreplayChain28 rw29 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw30 : intervalExcluded (runQ 95505593 29 3) 820386797040173073 :=
  replay_one 95505593 29 3 3 3 9773 59 16 820386797040173073
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95505593 (runP 95505593 29) 3 59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95505593 29) (runQ 95505593 29 3) 3 59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain30 : intervalExcluded (runQ 47826313 2 1) 820386797040173073 :=
  intervalExcluded_join _ 410193742117470225 _ _ earlyreplayChain29 rw30 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw31 : intervalExcluded (runQ 95503537 30 3) 1640738272269303825 :=
  replay_one 95503537 30 3 3 3 9773 60 16 1640738272269303825
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95503537 (runP 95503537 30) 3 60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95503537 30) (runQ 95503537 30 3) 3 60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain31 : intervalExcluded (runQ 47826313 2 1) 1640738272269303825 :=
  intervalExcluded_join _ 820386797040173073 _ _ earlyreplayChain30 rw31 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw32 : intervalExcluded (runQ 95494211 33 1) 3281156105618587653 :=
  replay_one 95494211 33 1 3 2 9773 61 4 3281156105618587653
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95494211 (runP 95494211 33) 3 61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95494211 33) (runQ 95494211 33 1) 2 61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain32 : intervalExcluded (runQ 47826313 2 1) 3281156105618587653 :=
  intervalExcluded_join _ 1640738272269303825 _ _ earlyreplayChain31 rw32 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw33 : intervalExcluded (runQ 95483497 34 1) 6561575950763425797 :=
  replay_one 95483497 34 1 3 2 9772 62 4 6561575950763425797
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95483497 (runP 95483497 34) 3 62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95483497 34) (runQ 95483497 34 1) 2 62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain33 : intervalExcluded (runQ 47826313 2 1) 6561575950763425797 :=
  intervalExcluded_join _ 3281156105618587653 _ _ earlyreplayChain32 rw33 (by decide +kernel)
#print axioms earlyreplayChain33
end Erdos287
