module

public import LucasHalf

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw0 : intervalExcluded (runQ 95357623 52 1) 2147262777048681194455035 :=
  replay_one 95357623 52 1 3 2 9766 80 6 2147262777048681194455035
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95357623 (runP 95357623 52) 3 80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95357623 52) (runQ 95357623 52 1) 2 80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain0 : intervalExcluded (runQ 95357623 52 1) 2147262777048681194455035 :=
  rw0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw1 : intervalExcluded (runQ 119131979 53 1) 5365227362323097546915835 :=
  replay_one 119131979 53 1 3 2 10915 81 6 5365227362323097546915835
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 119131979 (runP 119131979 53) 3 81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 119131979 53) (runQ 119131979 53 1) 2 81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain1 : intervalExcluded (runQ 95357623 52 1) 5365227362323097546915835 :=
  intervalExcluded_join _ 2147262777048681194455035 _ _ widereplayChain0 rw1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw2 : intervalExcluded (runQ 74427611 55 1) 13407686446627049166602235 :=
  replay_one 74427611 55 1 3 2 8628 83 6 13407686446627049166602235
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 74427611 (runP 74427611 55) 3 83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74427611 55) (runQ 74427611 55 1) 2 83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain2 : intervalExcluded (runQ 95357623 52 1) 13407686446627049166602235 :=
  intervalExcluded_join _ 5365227362323097546915835 _ _ widereplayChain1 rw2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw3 : intervalExcluded (runQ 93029743 56 1) 33517497272733840693002235 :=
  replay_one 93029743 56 1 3 2 9646 84 6 33517497272733840693002235
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 93029743 (runP 93029743 56) 3 84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93029743 56) (runQ 93029743 56 1) 2 84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain3 : intervalExcluded (runQ 95357623 52 1) 33517497272733840693002235 :=
  intervalExcluded_join _ 13407686446627049166602235 _ _ widereplayChain2 rw3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw4 : intervalExcluded (runQ 116273309 57 1) 83783748973685526222602235 :=
  replay_one 116273309 57 1 3 2 10784 85 6 83783748973685526222602235
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 116273309 (runP 116273309 57) 3 85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 116273309 57) (runQ 116273309 57 1) 2 85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain4 : intervalExcluded (runQ 95357623 52 1) 83783748973685526222602235 :=
  intervalExcluded_join _ 33517497272733840693002235 _ _ widereplayChain3 rw4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw5 : intervalExcluded (runQ 72643301 59 1) 209380059721320178846269435 :=
  replay_one 72643301 59 1 3 2 8524 87 6 209380059721320178846269435
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 72643301 (runP 72643301 59) 3 87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72643301 59) (runQ 72643301 59 1) 2 87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain5 : intervalExcluded (runQ 95357623 52 1) 209380059721320178846269435 :=
  intervalExcluded_join _ 83783748973685526222602235 _ _ widereplayChain4 rw5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw6 : intervalExcluded (runQ 90777373 60 1) 523295927317084831471370235 :=
  replay_one 90777373 60 1 3 2 9528 88 6 523295927317084831471370235
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 90777373 (runP 90777373 60) 3 88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 90777373 60) (runQ 90777373 60 1) 2 88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain6 : intervalExcluded (runQ 95357623 52 1) 523295927317084831471370235 :=
  intervalExcluded_join _ 209380059721320178846269435 _ _ widereplayChain5 rw6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw7 : intervalExcluded (runQ 113467421 59 3) 1308190297431785453083688970 :=
  replay_one 113467421 59 3 3 3 10653 89 24 1308190297431785453083688970
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 113467421 (runP 113467421 59) 3 89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 113467421 59) (runQ 113467421 59 3) 3 89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain7 : intervalExcluded (runQ 95357623 52 1) 1308190297431785453083688970 :=
  intervalExcluded_join _ 523295927317084831471370235 _ _ widereplayChain6 rw7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw8 : intervalExcluded (runQ 70906169 61 3) 3269969881975494809495797770 :=
  replay_one 70906169 61 3 3 3 8421 91 24 3269969881975494809495797770
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 70906169 (runP 70906169 61) 3 91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 70906169 61) (runQ 70906169 61 3) 3 91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain8 : intervalExcluded (runQ 95357623 52 1) 3269969881975494809495797770 :=
  intervalExcluded_join _ 1308190297431785453083688970 _ _ widereplayChain7 rw8 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw9 : intervalExcluded (runQ 88630777 64 1) 8174746301865114160238428155 :=
  replay_one 88630777 64 1 3 2 9415 92 6 8174746301865114160238428155
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 88630777 (runP 88630777 64) 3 92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 88630777 64) (runQ 88630777 64 1) 2 92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain9 : intervalExcluded (runQ 95357623 52 1) 8174746301865114160238428155 :=
  intervalExcluded_join _ 3269969881975494809495797770 _ _ widereplayChain8 rw9 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw10 : intervalExcluded (runQ 110786201 65 1) 20436446967455452009500508155 :=
  replay_one 110786201 65 1 3 2 10526 93 6 20436446967455452009500508155
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 110786201 (runP 110786201 65) 3 93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 110786201 65) (runQ 110786201 65 1) 2 93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain10 : intervalExcluded (runQ 95357623 52 1) 20436446967455452009500508155 :=
  intervalExcluded_join _ 8174746301865114160238428155 _ _ widereplayChain9 rw10 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw11 : intervalExcluded (runQ 69239909 65 3) 51090035240397545852905717770 :=
  replay_one 69239909 65 3 3 3 8322 95 24 51090035240397545852905717770
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 69239909 (runP 69239909 65) 3 95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69239909 65) (runQ 69239909 65 3) 3 95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain11 : intervalExcluded (runQ 95357623 52 1) 51090035240397545852905717770 :=
  intervalExcluded_join _ 20436446967455452009500508155 _ _ widereplayChain10 rw11 (by decide +kernel)
#print axioms widereplayChain11
end Erdos287
