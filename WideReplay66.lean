module

public import LucasHalf
public import WideReplay48

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw48 : intervalExcluded (runQ 129170033 113 3) 26827566262509600657063838094069546583326730 :=
  replay_one 129170033 113 3 3 3 11366 143 24 26827566262509600657063838094069546583326730
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 129170033 (runP 129170033 113) 3 143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 129170033 113) (runQ 129170033 113 3) 3 143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain48 : intervalExcluded (runQ 95357623 52 1) 26827566262509600657063838094069546583326730 :=
  intervalExcluded_join _ 10734297714332279506649440992681183244451835 _ _ widereplayChain47 rw48 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw49 : intervalExcluded (runQ 80707799 117 1) 67049416193113648438893754097429333556592635 :=
  replay_one 80707799 117 1 3 2 8984 145 6 67049416193113648438893754097429333556592635
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 80707799 (runP 80707799 117) 3 145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80707799 117) (runQ 80707799 117 1) 2 145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain49 : intervalExcluded (runQ 95357623 52 1) 67049416193113648438893754097429333556592635 :=
  intervalExcluded_join _ 26827566262509600657063838094069546583326730 _ _ widereplayChain48 rw49 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw50 : intervalExcluded (runQ 100881871 116 3) 167618759000453033545167824080113681689477130 :=
  replay_one 100881871 116 3 3 3 10044 146 24 167618759000453033545167824080113681689477130
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 100881871 (runP 100881871 116) 3 146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100881871 116) (runQ 100881871 116 3) 3 146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain50 : intervalExcluded (runQ 95357623 52 1) 167618759000453033545167824080113681689477130 :=
  intervalExcluded_join _ 67049416193113648438893754097429333556592635 _ _ widereplayChain49 rw50 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw51 : intervalExcluded (runQ 126099119 119 1) 419036198046534012655715105118328360125071355 :=
  replay_one 126099119 119 1 3 2 11230 147 6 419036198046534012655715105118328360125071355
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 126099119 (runP 126099119 119) 3 147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 126099119 119) (runQ 126099119 119 1) 2 147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain51 : intervalExcluded (runQ 95357623 52 1) 419036198046534012655715105118328360125071355 :=
  intervalExcluded_join _ 167618759000453033545167824080113681689477130 _ _ widereplayChain50 rw51 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw52 : intervalExcluded (runQ 78783707 119 3) 1047215089561160471505027746216580049346232330 :=
  replay_one 78783707 119 3 3 3 8877 149 24 1047215089561160471505027746216580049346232330
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 78783707 (runP 78783707 119) 3 149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78783707 119) (runQ 78783707 119 3) 3 149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain52 : intervalExcluded (runQ 95357623 52 1) 1047215089561160471505027746216580049346232330 :=
  intervalExcluded_join _ 419036198046534012655715105118328360125071355 _ _ widereplayChain51 rw52 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw53 : intervalExcluded (runQ 98463193 122 1) 2617600653799467161649820500222924041863823355 :=
  replay_one 98463193 122 1 3 2 9923 150 6 2617600653799467161649820500222924041863823355
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 98463193 (runP 98463193 122) 3 150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 98463193 122) (runQ 98463193 122 1) 2 150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain53 : intervalExcluded (runQ 95357623 52 1) 2617600653799467161649820500222924041863823355 :=
  intervalExcluded_join _ 1047215089561160471505027746216580049346232330 _ _ widereplayChain52 rw53 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw54 : intervalExcluded (runQ 123056729 121 3) 6542817970260701394388889139408201060618076170 :=
  replay_one 123056729 121 3 3 3 11094 151 24 6542817970260701394388889139408201060618076170
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 123056729 (runP 123056729 121) 3 151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 123056729 121) (runQ 123056729 121 3) 3 151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain54 : intervalExcluded (runQ 95357623 52 1) 6542817970260701394388889139408201060618076170 :=
  intervalExcluded_join _ 2617600653799467161649820500222924041863823355 _ _ widereplayChain53 rw54 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw55 : intervalExcluded (runQ 76890659 125 1) 16352834649144224596341434955809347071314493435 :=
  replay_one 76890659 125 1 3 2 8769 153 6 16352834649144224596341434955809347071314493435
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 76890659 (runP 76890659 125) 3 153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 76890659 125) (runQ 76890659 125 1) 2 153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain55 : intervalExcluded (runQ 95357623 52 1) 16352834649144224596341434955809347071314493435 :=
  intervalExcluded_join _ 6542817970260701394388889139408201060618076170 _ _ widereplayChain54 rw55 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw56 : intervalExcluded (runQ 96044023 124 3) 40852609343811316208076263067240896289686159370 :=
  replay_one 96044023 124 3 3 3 9801 154 24 40852609343811316208076263067240896289686159370
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 96044023 (runP 96044023 124) 3 154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 96044023 124) (runQ 96044023 124 3) 3 154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain56 : intervalExcluded (runQ 95357623 52 1) 40852609343811316208076263067240896289686159370 :=
  intervalExcluded_join _ 16352834649144224596341434955809347071314493435 _ _ widereplayChain55 rw56 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw57 : intervalExcluded (runQ 120052319 125 3) 102129218159168880487687232969746020139437916170 :=
  replay_one 120052319 125 3 3 3 10957 155 24 102129218159168880487687232969746020139437916170
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 120052319 (runP 120052319 125) 3 155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 120052319 125) (runQ 120052319 125 3) 3 155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain57 : intervalExcluded (runQ 95357623 52 1) 102129218159168880487687232969746020139437916170 :=
  intervalExcluded_join _ 40852609343811316208076263067240896289686159370 _ _ widereplayChain56 rw57 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw58 : intervalExcluded (runQ 75020831 129 1) 255282659410557148288855011138300270228128399355 :=
  replay_one 75020831 129 1 3 2 8662 157 6 255282659410557148288855011138300270228128399355
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 75020831 (runP 75020831 129) 3 157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75020831 129) (runQ 75020831 129 1) 2 157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain58 : intervalExcluded (runQ 95357623 52 1) 255282659410557148288855011138300270228128399355 :=
  intervalExcluded_join _ 102129218159168880487687232969746020139437916170 _ _ widereplayChain57 rw58 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw59 : intervalExcluded (runQ 93751561 128 3) 638040061592254890692656715489809416283561656330 :=
  replay_one 93751561 128 3 3 3 9683 158 24 638040061592254890692656715489809416283561656330
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 93751561 (runP 93751561 128) 3 158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93751561 128) (runQ 93751561 128 3) 3 158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain59 : intervalExcluded (runQ 95357623 52 1) 638040061592254890692656715489809416283561656330 :=
  intervalExcluded_join _ 255282659410557148288855011138300270228128399355 _ _ widereplayChain58 rw59 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw60 : intervalExcluded (runQ 117123989 129 3) 1594209128005678418574447576948709529964888719370 :=
  replay_one 117123989 129 3 3 3 10823 159 24 1594209128005678418574447576948709529964888719370
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 117123989 (runP 117123989 129) 3 159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 117123989 129) (runQ 117123989 129 3) 3 159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain60 : intervalExcluded (runQ 95357623 52 1) 1594209128005678418574447576948709529964888719370 :=
  intervalExcluded_join _ 638040061592254890692656715489809416283561656330 _ _ widereplayChain59 rw60 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw61 : intervalExcluded (runQ 73185611 131 3) 3984603669701611222714919482684655578525529538570 :=
  replay_one 73185611 131 3 3 3 8555 161 24 3984603669701611222714919482684655578525529538570
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 73185611 (runP 73185611 131) 3 161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73185611 131) (runQ 73185611 131 3) 3 161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain61 : intervalExcluded (runQ 95357623 52 1) 3984603669701611222714919482684655578525529538570 :=
  intervalExcluded_join _ 1594209128005678418574447576948709529964888719370 _ _ widereplayChain60 rw61 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw62 : intervalExcluded (runQ 91422283 132 3) 9955005071537879946346813918605125317802967695370 :=
  replay_one 91422283 132 3 3 3 9562 162 24 9955005071537879946346813918605125317802967695370
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 91422283 (runP 91422283 132) 3 162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91422283 132) (runQ 91422283 132 3) 3 162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain62 : intervalExcluded (runQ 95357623 52 1) 9955005071537879946346813918605125317802967695370 :=
  intervalExcluded_join _ 3984603669701611222714919482684655578525529538570 _ _ widereplayChain61 rw62 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw63 : intervalExcluded (runQ 114252839 133 3) 24882064948708421116792525708537610847232207093770 :=
  replay_one 114252839 133 3 3 3 10689 163 24 24882064948708421116792525708537610847232207093770
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 114252839 (runP 114252839 133) 3 163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 114252839 133) (runQ 114252839 133 3) 3 163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain63 : intervalExcluded (runQ 95357623 52 1) 24882064948708421116792525708537610847232207093770 :=
  intervalExcluded_join _ 9955005071537879946346813918605125317802967695370 _ _ widereplayChain62 rw63 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw64 : intervalExcluded (runQ 71361221 137 1) 62164390881915338799642369962820233621725050306555 :=
  replay_one 71361221 137 1 3 2 8448 165 6 62164390881915338799642369962820233621725050306555
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 71361221 (runP 71361221 137) 3 165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71361221 137) (runQ 71361221 137 1) 2 165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain64 : intervalExcluded (runQ 95357623 52 1) 62164390881915338799642369962820233621725050306555 :=
  intervalExcluded_join _ 24882064948708421116792525708537610847232207093770 _ _ widereplayChain63 rw64 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw65 : intervalExcluded (runQ 89187187 138 1) 155385994707867407136771372872031750224802889072635 :=
  replay_one 89187187 138 1 3 2 9444 166 6 155385994707867407136771372872031750224802889072635
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 89187187 (runP 89187187 138) 3 166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 89187187 138) (runQ 89187187 138 1) 2 166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain65 : intervalExcluded (runQ 95357623 52 1) 155385994707867407136771372872031750224802889072635 :=
  intervalExcluded_join _ 62164390881915338799642369962820233621725050306555 _ _ widereplayChain64 rw65 (by decide +kernel)
#print axioms widereplayChain65
end Erdos287
