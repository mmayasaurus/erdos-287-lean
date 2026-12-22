module

public import CompactPrime
public import WideReplay102

@[expose] public section

namespace Erdos287
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime271 : IsPrimeNat 271 :=
  primeNatOfCompact 271 6 9 [2,3,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime40738889 : IsPrimeNat 40738889 :=
  primeNatOfCompact 40738889 3 26 [2,2,2,19,23,43,271]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime271 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime81477779 : IsPrimeNat 81477779 :=
  primeNatOfCompact 81477779 2 27 [2,40738889]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime40738889 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw102 : intervalExcluded (runQ 81477779 187 1) 79913173118180071065525569205414330524517149731794902732830146555 :=
  replay_one_prime 81477779 187 1 3 2 215 6 79913173118180071065525569205414330524517149731794902732830146555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime81477779.2 (lucasChecks_of_half (81477779) (runP 81477779 187) 3 215 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 81477779 187) (runQ 81477779 187 1) 2 215 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain102 : intervalExcluded (runQ 95357623 52 1) 79913173118180071065525569205414330524517149731794902732830146555 :=
  intervalExcluded_join _ 32029036901645959792545174910370057697441121323488365833365749770 _ _ widereplayChain101 rw102 (by decide +kernel)
private theorem smallPrime199 : IsPrimeNat 199 :=
  primeNatOfCompact 199 3 8 [2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29453 : IsPrimeNat 29453 :=
  primeNatOfCompact 29453 2 15 [2,2,37,199]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime199 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime58907 : IsPrimeNat 58907 :=
  primeNatOfCompact 58907 2 16 [2,29453]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29453 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime353443 : IsPrimeNat 353443 :=
  primeNatOfCompact 353443 2 19 [2,3,58907]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime58907 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4241317 : IsPrimeNat 4241317 :=
  primeNatOfCompact 4241317 2 23 [2,2,3,353443]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime353443 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101791609 : IsPrimeNat 101791609 :=
  primeNatOfCompact 101791609 7 27 [2,2,2,3,4241317]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime4241317 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw103 : intervalExcluded (runQ 101791609 186 3) 199673839219282022537560630366715720509475709181845067406004715530 :=
  replay_one_prime 101791609 186 3 3 3 216 24 199673839219282022537560630366715720509475709181845067406004715530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime101791609.2 (lucasChecks_of_half (101791609) (runP 101791609 186) 3 216 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 101791609 186) (runQ 101791609 186 3) 3 216 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain103 : intervalExcluded (runQ 95357623 52 1) 199673839219282022537560630366715720509475709181845067406004715530 :=
  intervalExcluded_join _ 79913173118180071065525569205414330524517149731794902732830146555 _ _ widereplayChain102 rw103 (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime15131 : IsPrimeNat 15131 :=
  primeNatOfCompact 15131 2 14 [2,5,17,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime89 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1051 : IsPrimeNat 1051 :=
  primeNatOfCompact 1051 7 11 [2,3,5,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime127221449 : IsPrimeNat 127221449 :=
  primeNatOfCompact 127221449 3 27 [2,2,2,1051,15131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1051 (PrimeFactors.cons smallPrime15131 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw104 : intervalExcluded (runQ 127221449 189 1) 499113736435192563797259955299595968353236619973595936947898941435 :=
  replay_one_prime 127221449 189 1 3 2 217 6 499113736435192563797259955299595968353236619973595936947898941435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime127221449.2 (lucasChecks_of_half (127221449) (runP 127221449 189) 3 217 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 127221449 189) (runQ 127221449 189 1) 2 217 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain104 : intervalExcluded (runQ 95357623 52 1) 499113736435192563797259955299595968353236619973595936947898941435 :=
  intervalExcluded_join _ 199673839219282022537560630366715720509475709181845067406004715530 _ _ widereplayChain103 rw104 (by decide +kernel)
private theorem smallPrime239 : IsPrimeNat 239 :=
  primeNatOfCompact 239 7 8 [2,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1913 : IsPrimeNat 1913 :=
  primeNatOfCompact 1913 3 11 [2,2,2,239]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime239 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime95651 : IsPrimeNat 95651 :=
  primeNatOfCompact 95651 2 17 [2,5,5,1913]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1913 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79390331 : IsPrimeNat 79390331 :=
  primeNatOfCompact 79390331 6 27 [2,5,83,95651]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime83 (PrimeFactors.cons smallPrime95651 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw105 : intervalExcluded (runQ 79390331 191 1) 1245852961232557497080640379886889296279874321539129543935593021435 :=
  replay_one_prime 79390331 191 1 3 2 219 6 1245852961232557497080640379886889296279874321539129543935593021435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime79390331.2 (lucasChecks_of_half (79390331) (runP 79390331 191) 3 219 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 79390331 191) (runQ 79390331 191 1) 2 219 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain105 : intervalExcluded (runQ 95357623 52 1) 1245852961232557497080640379886889296279874321539129543935593021435 :=
  intervalExcluded_join _ 499113736435192563797259955299595968353236619973595936947898941435 _ _ widereplayChain104 rw105 (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime283 : IsPrimeNat 283 :=
  primeNatOfCompact 283 3 9 [2,3,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1699 : IsPrimeNat 1699 :=
  primeNatOfCompact 1699 3 11 [2,3,283]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime283 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime157 : IsPrimeNat 157 :=
  primeNatOfCompact 157 5 8 [2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime99228397 : IsPrimeNat 99228397 :=
  primeNatOfCompact 99228397 2 27 [2,2,3,31,157,1699]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime157 (PrimeFactors.cons smallPrime1699 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw106 : intervalExcluded (runQ 99228397 190 3) 3114333715041692536730804778472256682902858593391943344336729538570 :=
  replay_one_prime 99228397 190 3 3 3 220 24 3114333715041692536730804778472256682902858593391943344336729538570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime99228397.2 (lucasChecks_of_half (99228397) (runP 99228397 190) 3 220 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 99228397 190) (runQ 99228397 190 3) 3 220 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain106 : intervalExcluded (runQ 95357623 52 1) 3114333715041692536730804778472256682902858593391943344336729538570 :=
  intervalExcluded_join _ 1245852961232557497080640379886889296279874321539129543935593021435 _ _ widereplayChain105 rw106 (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime977 : IsPrimeNat 977 :=
  primeNatOfCompact 977 3 10 [2,2,2,2,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime61 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7817 : IsPrimeNat 7817 :=
  primeNatOfCompact 7817 3 13 [2,2,2,977]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime977 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime123977621 : IsPrimeNat 123977621 :=
  primeNatOfCompact 123977621 2 27 [2,2,5,13,61,7817]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime7817 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw107 : intervalExcluded (runQ 123977621 193 1) 7782201399282121961868240073462486712299661205010486189707399004155 :=
  replay_one_prime 123977621 193 1 3 2 221 6 7782201399282121961868240073462486712299661205010486189707399004155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime123977621.2 (lucasChecks_of_half (123977621) (runP 123977621 193) 3 221 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 123977621 193) (runQ 123977621 193 1) 2 221 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain107 : intervalExcluded (runQ 95357623 52 1) 7782201399282121961868240073462486712299661205010486189707399004155 :=
  intervalExcluded_join _ 3114333715041692536730804778472256682902858593391943344336729538570 _ _ widereplayChain106 rw107 (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1423 : IsPrimeNat 1423 :=
  primeNatOfCompact 1423 3 11 [2,3,3,79]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime79 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5693 : IsPrimeNat 5693 :=
  primeNatOfCompact 5693 2 13 [2,2,1423]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1423 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1361 : IsPrimeNat 1361 :=
  primeNatOfCompact 1361 3 11 [2,2,2,2,5,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77481731 : IsPrimeNat 77481731 :=
  primeNatOfCompact 77481731 2 27 [2,5,1361,5693]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1361 (PrimeFactors.cons smallPrime5693 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw108 : intervalExcluded (runQ 77481731 195 1) 19454428324834559197055966570464862655607070920573910452116956119035 :=
  replay_one_prime 77481731 195 1 3 2 223 6 19454428324834559197055966570464862655607070920573910452116956119035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77481731.2 (lucasChecks_of_half (77481731) (runP 77481731 195) 3 223 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77481731 195) (runQ 77481731 195 1) 2 223 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain108 : intervalExcluded (runQ 95357623 52 1) 19454428324834559197055966570464862655607070920573910452116956119035 :=
  intervalExcluded_join _ 7782201399282121961868240073462486712299661205010486189707399004155 _ _ widereplayChain107 rw108 (by decide +kernel)
private theorem smallPrime257 : IsPrimeNat 257 :=
  primeNatOfCompact 257 3 9 [2,2,2,2,2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime336157 : IsPrimeNat 336157 :=
  primeNatOfCompact 336157 2 19 [2,2,3,109,257]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime109 (PrimeFactors.cons smallPrime257 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8067769 : IsPrimeNat 8067769 :=
  primeNatOfCompact 8067769 7 23 [2,2,2,3,336157]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime336157 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime96813229 : IsPrimeNat 96813229 :=
  primeNatOfCompact 96813229 2 27 [2,2,3,8067769]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime8067769 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw109 : intervalExcluded (runQ 96813229 194 3) 48616519021143050267130335985982537863818130006743468444872312094730 :=
  replay_one_prime 96813229 194 3 3 3 224 24 48616519021143050267130335985982537863818130006743468444872312094730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime96813229.2 (lucasChecks_of_half (96813229) (runP 96813229 194) 3 224 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 96813229 194) (runQ 96813229 194 3) 3 224 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain109 : intervalExcluded (runQ 95357623 52 1) 48616519021143050267130335985982537863818130006743468444872312094730 :=
  intervalExcluded_join _ 19454428324834559197055966570464862655607070920573910452116956119035 _ _ widereplayChain108 rw109 (by decide +kernel)
private theorem smallPrime120968849 : IsPrimeNat 120968849 :=
  primeNatOfCompact 120968849 12 27 [2,2,2,2,7,7,11,13,13,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime83 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw110 : intervalExcluded (runQ 120968849 197 1) 121493403517700694709065003445088847093097120688911628307408764272635 :=
  replay_one_prime 120968849 197 1 3 2 225 6 121493403517700694709065003445088847093097120688911628307408764272635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime120968849.2 (lucasChecks_of_half (120968849) (runP 120968849 197) 3 225 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 120968849 197) (runQ 120968849 197 1) 2 225 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain110 : intervalExcluded (runQ 95357623 52 1) 121493403517700694709065003445088847093097120688911628307408764272635 :=
  intervalExcluded_join _ 48616519021143050267130335985982537863818130006743468444872312094730 _ _ widereplayChain109 rw110 (by decide +kernel)
private theorem smallPrime12343 : IsPrimeNat 12343 :=
  primeNatOfCompact 12343 7 14 [2,3,11,11,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1531 : IsPrimeNat 1531 :=
  primeNatOfCompact 1531 2 11 [2,3,3,5,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75588533 : IsPrimeNat 75588533 :=
  primeNatOfCompact 75588533 2 27 [2,2,1531,12343]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1531 (PrimeFactors.cons smallPrime12343 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw111 : intervalExcluded (runQ 75588533 197 3) 303665223468565367473706736254197541597788560570623577658354061803530 :=
  replay_one_prime 75588533 197 3 3 3 227 24 303665223468565367473706736254197541597788560570623577658354061803530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75588533.2 (lucasChecks_of_half (75588533) (runP 75588533 197) 3 227 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75588533 197) (runQ 75588533 197 3) 3 227 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain111 : intervalExcluded (runQ 95357623 52 1) 303665223468565367473706736254197541597788560570623577658354061803530 :=
  intervalExcluded_join _ 121493403517700694709065003445088847093097120688911628307408764272635 _ _ widereplayChain110 rw111 (by decide +kernel)
private theorem smallPrime1709 : IsPrimeNat 1709 :=
  primeNatOfCompact 1709 3 11 [2,2,7,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime61 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85451 : IsPrimeNat 85451 :=
  primeNatOfCompact 85451 2 17 [2,5,5,1709]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1709 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7861493 : IsPrimeNat 7861493 :=
  primeNatOfCompact 7861493 2 23 [2,2,23,85451]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime85451 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime94337917 : IsPrimeNat 94337917 :=
  primeNatOfCompact 94337917 2 27 [2,2,3,7861493]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7861493 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw112 : intervalExcluded (runQ 94337917 200 1) 757975939217234755589423749422134666401217883423163132624279395368955 :=
  replay_one_prime 94337917 200 1 3 2 228 6 757975939217234755589423749422134666401217883423163132624279395368955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime94337917.2 (lucasChecks_of_half (94337917) (runP 94337917 200) 3 228 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 94337917 200) (runQ 94337917 200 1) 2 228 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain112 : intervalExcluded (runQ 95357623 52 1) 757975939217234755589423749422134666401217883423163132624279395368955 :=
  intervalExcluded_join _ 303665223468565367473706736254197541597788560570623577658354061803530 _ _ widereplayChain111 rw112 (by decide +kernel)
private theorem smallPrime1223 : IsPrimeNat 1223 :=
  primeNatOfCompact 1223 5 11 [2,13,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime117836051 : IsPrimeNat 117836051 :=
  primeNatOfCompact 117836051 2 27 [2,5,5,41,47,1223]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime1223 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw113 : intervalExcluded (runQ 117836051 201 1) 1893552333371426353172666977531799458300990406077418594630075427061755 :=
  replay_one_prime 117836051 201 1 3 2 229 6 1893552333371426353172666977531799458300990406077418594630075427061755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime117836051.2 (lucasChecks_of_half (117836051) (runP 117836051 201) 3 229 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 117836051 201) (runQ 117836051 201 1) 2 229 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain113 : intervalExcluded (runQ 95357623 52 1) 1893552333371426353172666977531799458300990406077418594630075427061755 :=
  intervalExcluded_join _ 757975939217234755589423749422134666401217883423163132624279395368955 _ _ widereplayChain112 rw113 (by decide +kernel)
private theorem smallPrime5479 : IsPrimeNat 5479 :=
  primeNatOfCompact 5479 3 13 [2,3,11,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime83 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime164371 : IsPrimeNat 164371 :=
  primeNatOfCompact 164371 7 18 [2,3,5,5479]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5479 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73638209 : IsPrimeNat 73638209 :=
  primeNatOfCompact 73638209 3 27 [2,2,2,2,2,2,7,164371]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime164371 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw114 : intervalExcluded (runQ 73638209 203 1) 4733281582127791041573063713035833241100556447864119976385012155023355 :=
  replay_one_prime 73638209 203 1 3 2 231 6 4733281582127791041573063713035833241100556447864119976385012155023355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73638209.2 (lucasChecks_of_half (73638209) (runP 73638209 203) 3 231 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73638209 203) (runQ 73638209 203 1) 2 231 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain114 : intervalExcluded (runQ 95357623 52 1) 4733281582127791041573063713035833241100556447864119976385012155023355 :=
  intervalExcluded_join _ 1893552333371426353172666977531799458300990406077418594630075427061755 _ _ widereplayChain113 rw114 (by decide +kernel)
private theorem smallPrime1093 : IsPrimeNat 1093 :=
  primeNatOfCompact 1093 5 11 [2,2,3,7,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2,2,2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime91890697 : IsPrimeNat 91890697 :=
  primeNatOfCompact 91890697 7 27 [2,2,2,3,31,113,1093]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime113 (PrimeFactors.cons smallPrime1093 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw115 : intervalExcluded (runQ 91890697 204 1) 11813012553822037194861835953024623466887935285935000019395971655925755 :=
  replay_one_prime 91890697 204 1 3 2 232 6 11813012553822037194861835953024623466887935285935000019395971655925755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91890697.2 (lucasChecks_of_half (91890697) (runP 91890697 204) 3 232 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91890697 204) (runQ 91890697 204 1) 2 232 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain115 : intervalExcluded (runQ 95357623 52 1) 11813012553822037194861835953024623466887935285935000019395971655925755 :=
  intervalExcluded_join _ 4733281582127791041573063713035833241100556447864119976385012155023355 _ _ widereplayChain114 rw115 (by decide +kernel)
private theorem smallPrime13441 : IsPrimeNat 13441 :=
  primeNatOfCompact 13441 11 14 [2,2,2,2,2,2,2,3,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime28709977 : IsPrimeNat 28709977 :=
  primeNatOfCompact 28709977 5 25 [2,2,2,3,89,13441]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime89 (PrimeFactors.cons smallPrime13441 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime114839909 : IsPrimeNat 114839909 :=
  primeNatOfCompact 114839909 2 27 [2,2,28709977]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime28709977 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw116 : intervalExcluded (runQ 114839909 205 1) 29526499003414466508019816378545393636456473965686959195497921186365435 :=
  replay_one_prime 114839909 205 1 3 2 233 6 29526499003414466508019816378545393636456473965686959195497921186365435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime114839909.2 (lucasChecks_of_half (114839909) (runP 114839909 205) 3 233 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 114839909 205) (runQ 114839909 205 1) 2 233 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain116 : intervalExcluded (runQ 95357623 52 1) 29526499003414466508019816378545393636456473965686959195497921186365435 :=
  intervalExcluded_join _ 11813012553822037194861835953024623466887935285935000019395971655925755 _ _ widereplayChain115 rw116 (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6869 : IsPrimeNat 6869 :=
  primeNatOfCompact 6869 2 13 [2,2,17,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime101 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime227 : IsPrimeNat 227 :=
  primeNatOfCompact 227 2 8 [2,113]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime113 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71726099 : IsPrimeNat 71726099 :=
  primeNatOfCompact 71726099 2 27 [2,23,227,6869]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime227 (PrimeFactors.cons smallPrime6869 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw117 : intervalExcluded (runQ 71726099 205 3) 73766014239607499611878433081285997186307316243303029376843001479823370 :=
  replay_one_prime 71726099 205 3 3 3 235 24 73766014239607499611878433081285997186307316243303029376843001479823370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71726099.2 (lucasChecks_of_half (71726099) (runP 71726099 205) 3 235 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71726099 205) (runQ 71726099 205 3) 3 235 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain117 : intervalExcluded (runQ 95357623 52 1) 73766014239607499611878433081285997186307316243303029376843001479823370 :=
  intervalExcluded_join _ 29526499003414466508019816378545393636456473965686959195497921186365435 _ _ widereplayChain116 rw117 (by decide +kernel)
private theorem smallPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70423 : IsPrimeNat 70423 :=
  primeNatOfCompact 70423 5 17 [2,3,11,11,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime97 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89578057 : IsPrimeNat 89578057 :=
  primeNatOfCompact 89578057 5 27 [2,2,2,3,53,70423]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime70423 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw118 : intervalExcluded (runQ 89578057 208 1) 184251376286848452691127790335457186630402871734586447641367387528232955 :=
  replay_one_prime 89578057 208 1 3 2 236 6 184251376286848452691127790335457186630402871734586447641367387528232955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime89578057.2 (lucasChecks_of_half (89578057) (runP 89578057 208) 3 236 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 89578057 208) (runQ 89578057 208 1) 2 236 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain118 : intervalExcluded (runQ 95357623 52 1) 184251376286848452691127790335457186630402871734586447641367387528232955 :=
  intervalExcluded_join _ 73766014239607499611878433081285997186307316243303029376843001479823370 _ _ widereplayChain117 rw118 (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41611 : IsPrimeNat 41611 :=
  primeNatOfCompact 41611 2 16 [2,3,5,19,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime73 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime111767147 : IsPrimeNat 111767147 :=
  primeNatOfCompact 111767147 5 27 [2,17,79,41611]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime79 (PrimeFactors.cons smallPrime41611 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw119 : intervalExcluded (runQ 111767147 207 3) 459783374368222904827056593518393074552324179891101421807809742577336330 :=
  replay_one_prime 111767147 207 3 3 3 237 24 459783374368222904827056593518393074552324179891101421807809742577336330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime111767147.2 (lucasChecks_of_half (111767147) (runP 111767147 207) 3 237 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 111767147 207) (runQ 111767147 207 3) 3 237 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain119 : intervalExcluded (runQ 95357623 52 1) 459783374368222904827056593518393074552324179891101421807809742577336330 :=
  intervalExcluded_join _ 184251376286848452691127790335457186630402871734586447641367387528232955 _ _ widereplayChain118 rw119 (by decide +kernel)
private theorem smallPrime2351 : IsPrimeNat 2351 :=
  primeNatOfCompact 2351 13 12 [2,5,5,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime47 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4703 : IsPrimeNat 4703 :=
  primeNatOfCompact 4703 5 13 [2,2351]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2351 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime150497 : IsPrimeNat 150497 :=
  primeNatOfCompact 150497 3 18 [2,2,2,2,2,4703]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime4703 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime69830609 : IsPrimeNat 69830609 :=
  primeNatOfCompact 69830609 3 27 [2,2,2,2,29,150497]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime150497 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw120 : intervalExcluded (runQ 69830609 209 3) 1149065853500152265381611703942119631894019799833350527077701474488156170 :=
  replay_one_prime 69830609 209 3 3 3 239 24 1149065853500152265381611703942119631894019799833350527077701474488156170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime69830609.2 (lucasChecks_of_half (69830609) (runP 69830609 209) 3 239 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69830609 209) (runQ 69830609 209 3) 3 239 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain120 : intervalExcluded (runQ 95357623 52 1) 1149065853500152265381611703942119631894019799833350527077701474488156170 :=
  intervalExcluded_join _ 459783374368222904827056593518393074552324179891101421807809742577336330 _ _ widereplayChain119 rw120 (by decide +kernel)
private theorem smallPrime84551 : IsPrimeNat 84551 :=
  primeNatOfCompact 84551 19 17 [2,5,5,19,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime89 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87256633 : IsPrimeNat 87256633 :=
  primeNatOfCompact 87256633 5 27 [2,2,2,3,43,84551]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime84551 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw121 : intervalExcluded (runQ 87256633 212 1) 2871623745160078774753973501774334689312865095270531812247994573353123835 :=
  replay_one_prime 87256633 212 1 3 2 240 6 2871623745160078774753973501774334689312865095270531812247994573353123835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87256633.2 (lucasChecks_of_half (87256633) (runP 87256633 212) 3 240 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 87256633 212) (runQ 87256633 212 1) 2 240 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain121 : intervalExcluded (runQ 95357623 52 1) 2871623745160078774753973501774334689312865095270531812247994573353123835 :=
  intervalExcluded_join _ 1149065853500152265381611703942119631894019799833350527077701474488156170 _ _ widereplayChain120 rw121 (by decide +kernel)
private theorem smallPrime191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime18719 : IsPrimeNat 18719 :=
  primeNatOfCompact 18719 7 15 [2,7,7,191]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime191 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime54509729 : IsPrimeNat 54509729 :=
  primeNatOfCompact 54509729 3 26 [2,2,2,2,2,7,13,18719]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime18719 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109019459 : IsPrimeNat 109019459 :=
  primeNatOfCompact 109019459 2 27 [2,54509729]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime54509729 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw122 : intervalExcluded (runQ 109019459 213 1) 7175680664847694877730637377762983541063786736450782757422371367959920635 :=
  replay_one_prime 109019459 213 1 3 2 241 6 7175680664847694877730637377762983541063786736450782757422371367959920635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime109019459.2 (lucasChecks_of_half (109019459) (runP 109019459 213) 3 241 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 109019459 213) (runQ 109019459 213 1) 2 241 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain122 : intervalExcluded (runQ 95357623 52 1) 7175680664847694877730637377762983541063786736450782757422371367959920635 :=
  intervalExcluded_join _ 2871623745160078774753973501774334689312865095270531812247994573353123835 _ _ widereplayChain121 rw122 (by decide +kernel)
private theorem smallPrime1567 : IsPrimeNat 1567 :=
  primeNatOfCompact 1567 3 11 [2,3,3,3,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime194309 : IsPrimeNat 194309 :=
  primeNatOfCompact 194309 2 18 [2,2,31,1567]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime1567 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68008151 : IsPrimeNat 68008151 :=
  primeNatOfCompact 68008151 7 27 [2,5,5,7,194309]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime194309 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw123 : intervalExcluded (runQ 68008151 215 1) 17905235584878197762718001530833097488446744502899873602747450903064739835 :=
  replay_one_prime 68008151 215 1 3 2 243 6 17905235584878197762718001530833097488446744502899873602747450903064739835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68008151.2 (lucasChecks_of_half (68008151) (runP 68008151 215) 3 243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68008151 215) (runQ 68008151 215 1) 2 243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain123 : intervalExcluded (runQ 95357623 52 1) 17905235584878197762718001530833097488446744502899873602747450903064739835 :=
  intervalExcluded_join _ 7175680664847694877730637377762983541063786736450782757422371367959920635 _ _ widereplayChain122 rw123 (by decide +kernel)
private theorem smallPrime293 : IsPrimeNat 293 :=
  primeNatOfCompact 293 2 9 [2,2,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime73 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1759 : IsPrimeNat 1759 :=
  primeNatOfCompact 1759 6 11 [2,3,293]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime293 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime84790837 : IsPrimeNat 84790837 :=
  primeNatOfCompact 84790837 5 27 [2,2,3,3,13,103,1759]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime103 (PrimeFactors.cons smallPrime1759 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw124 : intervalExcluded (runQ 84790837 214 3) 44647586784825452212408678623437935942354830271037047014295738217828188170 :=
  replay_one_prime 84790837 214 3 3 3 244 24 44647586784825452212408678623437935942354830271037047014295738217828188170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime84790837.2 (lucasChecks_of_half (84790837) (runP 84790837 214) 3 244 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 84790837 214) (runQ 84790837 214 3) 3 244 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain124 : intervalExcluded (runQ 95357623 52 1) 44647586784825452212408678623437935942354830271037047014295738217828188170 :=
  intervalExcluded_join _ 17905235584878197762718001530833097488446744502899873602747450903064739835 _ _ widereplayChain123 rw124 (by decide +kernel)
private theorem smallPrime2647 : IsPrimeNat 2647 :=
  primeNatOfCompact 2647 3 12 [2,3,3,3,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime407639 : IsPrimeNat 407639 :=
  primeNatOfCompact 407639 7 19 [2,7,11,2647]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime2647 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime105986141 : IsPrimeNat 105986141 :=
  primeNatOfCompact 105986141 3 27 [2,2,5,13,407639]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime407639 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw125 : intervalExcluded (runQ 105986141 217 1) 111616433938168272559288644885233978372813725453310495828240901229783285755 :=
  replay_one_prime 105986141 217 1 3 2 245 6 111616433938168272559288644885233978372813725453310495828240901229783285755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime105986141.2 (lucasChecks_of_half (105986141) (runP 105986141 217) 3 245 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 105986141 217) (runQ 105986141 217 1) 2 245 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain125 : intervalExcluded (runQ 95357623 52 1) 111616433938168272559288644885233978372813725453310495828240901229783285755 :=
  intervalExcluded_join _ 44647586784825452212408678623437935942354830271037047014295738217828188170 _ _ widereplayChain124 rw125 (by decide +kernel)
#print axioms widereplayChain125
end Erdos287
