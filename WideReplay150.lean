module

public import CompactPrime
public import WideReplay126

@[expose] public section

namespace Erdos287
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime311 : IsPrimeNat 311 :=
  primeNatOfCompact 311 17 9 [2,5,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4414957 : IsPrimeNat 4414957 :=
  primeNatOfCompact 4414957 5 23 [2,2,3,7,13,13,311]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime311 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime132448711 : IsPrimeNat 132448711 :=
  primeNatOfCompact 132448711 3 27 [2,3,5,4414957]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime4414957 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw126 : intervalExcluded (runQ 132448711 216 3) 278969545679128772158511783007289290189007926600495169556581643355863121930 :=
  replay_one_prime 132448711 216 3 3 3 246 24 278969545679128772158511783007289290189007926600495169556581643355863121930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime132448711.2 (lucasChecks_of_half (132448711) (runP 132448711 216) 3 246 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 132448711 216) (runQ 132448711 216 3) 3 246 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain126 : intervalExcluded (runQ 95357623 52 1) 278969545679128772158511783007289290189007926600495169556581643355863121930 :=
  intervalExcluded_join _ 111616433938168272559288644885233978372813725453310495828240901229783285755 _ _ widereplayChain125 rw126 (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8933 : IsPrimeNat 8933 :=
  primeNatOfCompact 8933 2 14 [2,2,7,11,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime29 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime257 : IsPrimeNat 257 :=
  primeNatOfCompact 257 3 9 [2,2,2,2,2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13774687 : IsPrimeNat 13774687 :=
  primeNatOfCompact 13774687 5 24 [2,3,257,8933]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime257 (PrimeFactors.cons smallPrime8933 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime82648123 : IsPrimeNat 82648123 :=
  primeNatOfCompact 82648123 2 27 [2,3,13774687]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13774687 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw127 : intervalExcluded (runQ 82648123 220 1) 696309058818783167899479439673391918540417365500905377158958236131645194235 :=
  replay_one_prime 82648123 220 1 3 2 248 6 696309058818783167899479439673391918540417365500905377158958236131645194235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime82648123.2 (lucasChecks_of_half (82648123) (runP 82648123 220) 3 248 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 82648123 220) (runQ 82648123 220 1) 2 248 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain127 : intervalExcluded (runQ 95357623 52 1) 696309058818783167899479439673391918540417365500905377158958236131645194235 :=
  intervalExcluded_join _ 278969545679128772158511783007289290189007926600495169556581643355863121930 _ _ widereplayChain126 rw127 (by decide +kernel)
private theorem smallPrime1301 : IsPrimeNat 1301 :=
  primeNatOfCompact 1301 2 11 [2,2,5,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime397 : IsPrimeNat 397 :=
  primeNatOfCompact 397 5 9 [2,2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103299401 : IsPrimeNat 103299401 :=
  primeNatOfCompact 103299401 3 27 [2,2,2,5,5,397,1301]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime397 (PrimeFactors.cons smallPrime1301 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw128 : intervalExcluded (runQ 103299401 219 3) 1740591463567879667222416033091931702392464693874332522184429223550920949770 :=
  replay_one_prime 103299401 219 3 3 3 249 24 1740591463567879667222416033091931702392464693874332522184429223550920949770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime103299401.2 (lucasChecks_of_half (103299401) (runP 103299401 219) 3 249 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 103299401 219) (runQ 103299401 219 3) 3 249 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain128 : intervalExcluded (runQ 95357623 52 1) 1740591463567879667222416033091931702392464693874332522184429223550920949770 :=
  intervalExcluded_join _ 696309058818783167899479439673391918540417365500905377158958236131645194235 _ _ widereplayChain127 rw128 (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime21737 : IsPrimeNat 21737 :=
  primeNatOfCompact 21737 6 15 [2,2,2,11,13,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime130423 : IsPrimeNat 130423 :=
  primeNatOfCompact 130423 3 17 [2,3,21737]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime21737 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime129118771 : IsPrimeNat 129118771 :=
  primeNatOfCompact 129118771 2 27 [2,3,3,5,11,130423]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime130423 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw129 : intervalExcluded (runQ 129118771 220 3) 4351293974860045852688871677843040956817412734734929270495648598802217041930 :=
  replay_one_prime 129118771 220 3 3 3 250 24 4351293974860045852688871677843040956817412734734929270495648598802217041930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime129118771.2 (lucasChecks_of_half (129118771) (runP 129118771 220) 3 250 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 129118771 220) (runQ 129118771 220 3) 3 250 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain129 : intervalExcluded (runQ 95357623 52 1) 4351293974860045852688871677843040956817412734734929270495648598802217041930 :=
  intervalExcluded_join _ 1740591463567879667222416033091931702392464693874332522184429223550920949770 _ _ widereplayChain128 rw129 (by decide +kernel)
private theorem smallPrime491 : IsPrimeNat 491 :=
  primeNatOfCompact 491 2 9 [2,5,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime115877 : IsPrimeNat 115877 :=
  primeNatOfCompact 115877 2 17 [2,2,59,491]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime59 (PrimeFactors.cons smallPrime491 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13441733 : IsPrimeNat 13441733 :=
  primeNatOfCompact 13441733 2 24 [2,2,29,115877]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime115877 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80650399 : IsPrimeNat 80650399 :=
  primeNatOfCompact 80650399 3 27 [2,3,13441733]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13441733 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw130 : intervalExcluded (runQ 80650399 222 3) 10871652278622096462725864194535764673307372394492608821447130634698799185930 :=
  replay_one_prime 80650399 222 3 3 3 252 24 10871652278622096462725864194535764673307372394492608821447130634698799185930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80650399.2 (lucasChecks_of_half (80650399) (runP 80650399 222) 3 252 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80650399 222) (runQ 80650399 222 3) 3 252 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain130 : intervalExcluded (runQ 95357623 52 1) 10871652278622096462725864194535764673307372394492608821447130634698799185930 :=
  intervalExcluded_join _ 4351293974860045852688871677843040956817412734734929270495648598802217041930 _ _ widereplayChain129 rw130 (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1291 : IsPrimeNat 1291 :=
  primeNatOfCompact 1291 2 11 [2,3,5,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime211 : IsPrimeNat 211 :=
  primeNatOfCompact 211 2 8 [2,3,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime100788371 : IsPrimeNat 100788371 :=
  primeNatOfCompact 100788371 2 27 [2,5,37,211,1291]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime211 (PrimeFactors.cons smallPrime1291 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw131 : intervalExcluded (runQ 100788371 223 3) 27172491068289921965122629380531318206175204314395999817778611592373846671370 :=
  replay_one_prime 100788371 223 3 3 3 253 24 27172491068289921965122629380531318206175204314395999817778611592373846671370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime100788371.2 (lucasChecks_of_half (100788371) (runP 100788371 223) 3 253 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100788371 223) (runQ 100788371 223 3) 3 253 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain131 : intervalExcluded (runQ 95357623 52 1) 27172491068289921965122629380531318206175204314395999817778611592373846671370 :=
  intervalExcluded_join _ 10871652278622096462725864194535764673307372394492608821447130634698799185930 _ _ widereplayChain130 rw131 (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime443 : IsPrimeNat 443 :=
  primeNatOfCompact 443 2 9 [2,13,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime887 : IsPrimeNat 887 :=
  primeNatOfCompact 887 5 10 [2,443]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime443 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5323 : IsPrimeNat 5323 :=
  primeNatOfCompact 5323 5 13 [2,3,887]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime887 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime125899597 : IsPrimeNat 125899597 :=
  primeNatOfCompact 125899597 2 27 [2,2,3,3,3,3,73,5323]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime73 (PrimeFactors.cons smallPrime5323 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw132 : intervalExcluded (runQ 125899597 226 1) 67884928410715173768814798972973828657995100140573115830404692912427279319035 :=
  replay_one_prime 125899597 226 1 3 2 254 6 67884928410715173768814798972973828657995100140573115830404692912427279319035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime125899597.2 (lucasChecks_of_half (125899597) (runP 125899597 226) 3 254 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 125899597 226) (runQ 125899597 226 1) 2 254 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain132 : intervalExcluded (runQ 95357623 52 1) 67884928410715173768814798972973828657995100140573115830404692912427279319035 :=
  intervalExcluded_join _ 27172491068289921965122629380531318206175204314395999817778611592373846671370 _ _ widereplayChain131 rw132 (by decide +kernel)
private theorem smallPrime1543 : IsPrimeNat 1543 :=
  primeNatOfCompact 1543 5 11 [2,3,257]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime257 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime137 : IsPrimeNat 137 :=
  primeNatOfCompact 137 3 8 [2,2,2,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13106243 : IsPrimeNat 13106243 :=
  primeNatOfCompact 13106243 2 24 [2,31,137,1543]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime137 (PrimeFactors.cons smallPrime1543 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78637459 : IsPrimeNat 78637459 :=
  primeNatOfCompact 78637459 2 27 [2,3,13106243]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13106243 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw133 : intervalExcluded (runQ 78637459 226 3) 169604936054419606694151665404631011143462666032369035545545074057976238571530 :=
  replay_one_prime 78637459 226 3 3 3 256 24 169604936054419606694151665404631011143462666032369035545545074057976238571530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime78637459.2 (lucasChecks_of_half (78637459) (runP 78637459 226) 3 256 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78637459 226) (runQ 78637459 226 3) 3 256 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain133 : intervalExcluded (runQ 95357623 52 1) 169604936054419606694151665404631011143462666032369035545545074057976238571530 :=
  intervalExcluded_join _ 67884928410715173768814798972973828657995100140573115830404692912427279319035 _ _ widereplayChain132 rw133 (by decide +kernel)
private theorem smallPrime9547 : IsPrimeNat 9547 :=
  primeNatOfCompact 9547 2 14 [2,3,37,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime43 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2233999 : IsPrimeNat 2233999 :=
  primeNatOfCompact 2233999 3 22 [2,3,3,13,9547]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime9547 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime49147979 : IsPrimeNat 49147979 :=
  primeNatOfCompact 49147979 6 26 [2,11,2233999]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime2233999 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime98295959 : IsPrimeNat 98295959 :=
  primeNatOfCompact 98295959 11 27 [2,49147979]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime49147979 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw134 : intervalExcluded (runQ 98295959 229 1) 424008609957828149772857173383370087822556660645620286150254199649426514903035 :=
  replay_one_prime 98295959 229 1 3 2 257 6 424008609957828149772857173383370087822556660645620286150254199649426514903035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime98295959.2 (lucasChecks_of_half (98295959) (runP 98295959 229) 3 257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 98295959 229) (runQ 98295959 229 1) 2 257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain134 : intervalExcluded (runQ 95357623 52 1) 424008609957828149772857173383370087822556660645620286150254199649426514903035 :=
  intervalExcluded_join _ 169604936054419606694151665404631011143462666032369035545545074057976238571530 _ _ widereplayChain133 rw134 (by decide +kernel)
private theorem smallPrime1601 : IsPrimeNat 1601 :=
  primeNatOfCompact 1601 3 11 [2,2,2,2,2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3203 : IsPrimeNat 3203 :=
  primeNatOfCompact 3203 2 12 [2,1601]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1601 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19219 : IsPrimeNat 19219 :=
  primeNatOfCompact 19219 2 15 [2,3,3203]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3203 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime122694097 : IsPrimeNat 122694097 :=
  primeNatOfCompact 122694097 5 27 [2,2,2,2,3,7,19,19219]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime19219 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw135 : intervalExcluded (runQ 122694097 230 1) 1058504419678146340025259146171920002168131564986304635658258247349600664944635 :=
  replay_one_prime 122694097 230 1 3 2 258 6 1058504419678146340025259146171920002168131564986304635658258247349600664944635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime122694097.2 (lucasChecks_of_half (122694097) (runP 122694097 230) 3 258 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 122694097 230) (runQ 122694097 230 1) 2 258 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain135 : intervalExcluded (runQ 95357623 52 1) 1058504419678146340025259146171920002168131564986304635658258247349600664944635 :=
  intervalExcluded_join _ 424008609957828149772857173383370087822556660645620286150254199649426514903035 _ _ widereplayChain134 rw135 (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5003 : IsPrimeNat 5003 :=
  primeNatOfCompact 5003 2 13 [2,41,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime61 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1277 : IsPrimeNat 1277 :=
  primeNatOfCompact 1277 2 11 [2,2,11,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime76665973 : IsPrimeNat 76665973 :=
  primeNatOfCompact 76665973 2 27 [2,2,3,1277,5003]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1277 (PrimeFactors.cons smallPrime5003 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw136 : intervalExcluded (runQ 76665973 232 1) 2645645495379469999911253660994610759289647521402363035188265463768213922775035 :=
  replay_one_prime 76665973 232 1 3 2 260 6 2645645495379469999911253660994610759289647521402363035188265463768213922775035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime76665973.2 (lucasChecks_of_half (76665973) (runP 76665973 232) 3 260 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 76665973 232) (runQ 76665973 232 1) 2 260 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain136 : intervalExcluded (runQ 95357623 52 1) 2645645495379469999911253660994610759289647521402363035188265463768213922775035 :=
  intervalExcluded_join _ 1058504419678146340025259146171920002168131564986304635658258247349600664944635 _ _ widereplayChain135 rw136 (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4273 : IsPrimeNat 4273 :=
  primeNatOfCompact 4273 5 13 [2,2,2,2,3,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime89 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime273473 : IsPrimeNat 273473 :=
  primeNatOfCompact 273473 3 19 [2,2,2,2,2,2,4273]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime4273 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime95715551 : IsPrimeNat 95715551 :=
  primeNatOfCompact 95715551 7 27 [2,5,5,7,273473]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime273473 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw137 : intervalExcluded (runQ 95715551 233 1) 6606044544452958945149645339083256058223821958323322150103729006317969300520955 :=
  replay_one_prime 95715551 233 1 3 2 261 6 6606044544452958945149645339083256058223821958323322150103729006317969300520955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime95715551.2 (lucasChecks_of_half (95715551) (runP 95715551 233) 3 261 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95715551 233) (runQ 95715551 233 1) 2 261 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain137 : intervalExcluded (runQ 95357623 52 1) 6606044544452958945149645339083256058223821958323322150103729006317969300520955 :=
  intervalExcluded_join _ 2645645495379469999911253660994610759289647521402363035188265463768213922775035 _ _ widereplayChain136 rw137 (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7867 : IsPrimeNat 7867 :=
  primeNatOfCompact 7867 3 13 [2,3,3,19,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2531 : IsPrimeNat 2531 :=
  primeNatOfCompact 2531 2 12 [2,5,11,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime119468263 : IsPrimeNat 119468263 :=
  primeNatOfCompact 119468263 3 27 [2,3,2531,7867]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2531 (PrimeFactors.cons smallPrime7867 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw138 : intervalExcluded (runQ 119468263 232 3) 16490792954353285609510630173906069112222461626578228435676409034254503074856970 :=
  replay_one_prime 119468263 232 3 3 3 262 24 16490792954353285609510630173906069112222461626578228435676409034254503074856970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime119468263.2 (lucasChecks_of_half (119468263) (runP 119468263 232) 3 262 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 119468263 232) (runQ 119468263 232 3) 3 262 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain138 : intervalExcluded (runQ 95357623 52 1) 16490792954353285609510630173906069112222461626578228435676409034254503074856970 :=
  intervalExcluded_join _ 6606044544452958945149645339083256058223821958323322150103729006317969300520955 _ _ widereplayChain137 rw138 (by decide +kernel)
private theorem smallPrime3257 : IsPrimeNat 3257 :=
  primeNatOfCompact 3257 3 12 [2,2,2,11,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime65141 : IsPrimeNat 65141 :=
  primeNatOfCompact 65141 2 16 [2,2,5,3257]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime3257 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74651587 : IsPrimeNat 74651587 :=
  primeNatOfCompact 74651587 5 27 [2,3,191,65141]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime191 (PrimeFactors.cons smallPrime65141 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw139 : intervalExcluded (runQ 74651587 234 3) 41218105428749435468538814726122670693189465974596655259707638098604849270620170 :=
  replay_one_prime 74651587 234 3 3 3 264 24 41218105428749435468538814726122670693189465974596655259707638098604849270620170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime74651587.2 (lucasChecks_of_half (74651587) (runP 74651587 234) 3 264 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74651587 234) (runQ 74651587 234 3) 3 264 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain139 : intervalExcluded (runQ 95357623 52 1) 41218105428749435468538814726122670693189465974596655259707638098604849270620170 :=
  intervalExcluded_join _ 16490792954353285609510630173906069112222461626578228435676409034254503074856970 _ _ widereplayChain138 rw139 (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3181 : IsPrimeNat 3181 :=
  primeNatOfCompact 3181 7 12 [2,2,3,5,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime53 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19087 : IsPrimeNat 19087 :=
  primeNatOfCompact 19087 19 15 [2,3,3181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3181 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93297257 : IsPrimeNat 93297257 :=
  primeNatOfCompact 93297257 3 27 [2,2,2,13,47,19087]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime19087 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw140 : intervalExcluded (runQ 93297257 235 3) 103026240426452856776191006146418599813259582993853824356214831884244549652971530 :=
  replay_one_prime 93297257 235 3 3 3 265 24 103026240426452856776191006146418599813259582993853824356214831884244549652971530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93297257.2 (lucasChecks_of_half (93297257) (runP 93297257 235) 3 265 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93297257 235) (runQ 93297257 235 3) 3 265 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain140 : intervalExcluded (runQ 95357623 52 1) 103026240426452856776191006146418599813259582993853824356214831884244549652971530 :=
  intervalExcluded_join _ 41218105428749435468538814726122670693189465974596655259707638098604849270620170 _ _ widereplayChain139 rw140 (by decide +kernel)
private theorem smallPrime173 : IsPrimeNat 173 :=
  primeNatOfCompact 173 2 8 [2,2,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime116566363 : IsPrimeNat 116566363 :=
  primeNatOfCompact 116566363 2 27 [2,3,3,11,41,83,173]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime83 (PrimeFactors.cons smallPrime173 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw141 : intervalExcluded (runQ 116566363 238 1) 257443670398052077894647869010739761744209666624822456652606183253658232537743355 :=
  replay_one_prime 116566363 238 1 3 2 266 6 257443670398052077894647869010739761744209666624822456652606183253658232537743355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime116566363.2 (lucasChecks_of_half (116566363) (runP 116566363 238) 3 266 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 116566363 238) (runQ 116566363 238 1) 2 266 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain141 : intervalExcluded (runQ 95357623 52 1) 257443670398052077894647869010739761744209666624822456652606183253658232537743355 :=
  intervalExcluded_join _ 103026240426452856776191006146418599813259582993853824356214831884244549652971530 _ _ widereplayChain140 rw141 (by decide +kernel)
private theorem smallPrime72754867 : IsPrimeNat 72754867 :=
  primeNatOfCompact 72754867 3 27 [2,3,3,17,73,3257]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime73 (PrimeFactors.cons smallPrime3257 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw142 : intervalExcluded (runQ 72754867 240 1) 642733616036458681868584875439917189054329929309136864204080145007098899422248955 :=
  replay_one_prime 72754867 240 1 3 2 268 6 642733616036458681868584875439917189054329929309136864204080145007098899422248955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72754867.2 (lucasChecks_of_half (72754867) (runP 72754867 240) 3 268 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72754867 240) (runQ 72754867 240 1) 2 268 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain142 : intervalExcluded (runQ 95357623 52 1) 642733616036458681868584875439917189054329929309136864204080145007098899422248955 :=
  intervalExcluded_join _ 257443670398052077894647869010739761744209666624822456652606183253658232537743355 _ _ widereplayChain141 rw142 (by decide +kernel)
private theorem smallPrime277 : IsPrimeNat 277 :=
  primeNatOfCompact 277 5 9 [2,2,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1109 : IsPrimeNat 1109 :=
  primeNatOfCompact 1109 2 11 [2,2,277]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime277 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime409 : IsPrimeNat 409 :=
  primeNatOfCompact 409 21 9 [2,2,2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime90716201 : IsPrimeNat 90716201 :=
  primeNatOfCompact 90716201 6 27 [2,2,2,5,5,409,1109]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime409 (PrimeFactors.cons smallPrime1109 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw143 : intervalExcluded (runQ 90716201 241 1) 1602816534646959332977286623201922454084277105132319214043702105993077554161909755 :=
  replay_one_prime 90716201 241 1 3 2 269 6 1602816534646959332977286623201922454084277105132319214043702105993077554161909755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime90716201.2 (lucasChecks_of_half (90716201) (runP 90716201 241) 3 269 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 90716201 241) (runQ 90716201 241 1) 2 269 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain143 : intervalExcluded (runQ 95357623 52 1) 1602816534646959332977286623201922454084277105132319214043702105993077554161909755 :=
  intervalExcluded_join _ 642733616036458681868584875439917189054329929309136864204080145007098899422248955 _ _ widereplayChain142 rw143 (by decide +kernel)
private theorem smallPrime659 : IsPrimeNat 659 :=
  primeNatOfCompact 659 2 10 [2,7,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime21089 : IsPrimeNat 21089 :=
  primeNatOfCompact 21089 3 15 [2,2,2,2,2,659]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime659 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2699393 : IsPrimeNat 2699393 :=
  primeNatOfCompact 2699393 3 22 [2,2,2,2,2,2,2,21089]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime21089 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113374507 : IsPrimeNat 113374507 :=
  primeNatOfCompact 113374507 2 27 [2,3,7,2699393]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime2699393 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw144 : intervalExcluded (runQ 113374507 242 1) 4006308298272927752460637391621210409462253677174242793937814982393870596849008635 :=
  replay_one_prime 113374507 242 1 3 2 270 6 4006308298272927752460637391621210409462253677174242793937814982393870596849008635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime113374507.2 (lucasChecks_of_half (113374507) (runP 113374507 242) 3 270 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 113374507 242) (runQ 113374507 242 1) 2 270 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain144 : intervalExcluded (runQ 95357623 52 1) 4006308298272927752460637391621210409462253677174242793937814982393870596849008635 :=
  intervalExcluded_join _ 1602816534646959332977286623201922454084277105132319214043702105993077554161909755 _ _ widereplayChain143 rw144 (by decide +kernel)
private theorem smallPrime28631 : IsPrimeNat 28631 :=
  primeNatOfCompact 28631 11 15 [2,5,7,409]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime409 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70775833 : IsPrimeNat 70775833 :=
  primeNatOfCompact 70775833 10 27 [2,2,2,3,103,28631]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime103 (PrimeFactors.cons smallPrime28631 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw145 : intervalExcluded (runQ 70775833 244 1) 10004005823463608905632353880151854144705108567636642332131903535556067311893872635 :=
  replay_one_prime 70775833 244 1 3 2 272 6 10004005823463608905632353880151854144705108567636642332131903535556067311893872635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime70775833.2 (lucasChecks_of_half (70775833) (runP 70775833 244) 3 272 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 70775833 244) (runQ 70775833 244 1) 2 272 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain145 : intervalExcluded (runQ 95357623 52 1) 10004005823463608905632353880151854144705108567636642332131903535556067311893872635 :=
  intervalExcluded_join _ 4006308298272927752460637391621210409462253677174242793937814982393870596849008635 _ _ widereplayChain144 rw145 (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime43283 : IsPrimeNat 43283 :=
  primeNatOfCompact 43283 2 16 [2,17,19,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime67 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1021 : IsPrimeNat 1021 :=
  primeNatOfCompact 1021 10 10 [2,2,3,5,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime88383887 : IsPrimeNat 88383887 :=
  primeNatOfCompact 88383887 5 27 [2,1021,43283]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1021 (PrimeFactors.cons smallPrime43283 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw146 : intervalExcluded (runQ 88383887 243 3) 24985729811144704100553747742887124184496647717723897447948443960567385634551889930 :=
  replay_one_prime 88383887 243 3 3 3 273 24 24985729811144704100553747742887124184496647717723897447948443960567385634551889930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime88383887.2 (lucasChecks_of_half (88383887) (runP 88383887 243) 3 273 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 88383887 243) (runQ 88383887 243 3) 3 273 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain146 : intervalExcluded (runQ 95357623 52 1) 24985729811144704100553747742887124184496647717723897447948443960567385634551889930 :=
  intervalExcluded_join _ 10004005823463608905632353880151854144705108567636642332131903535556067311893872635 _ _ widereplayChain145 rw146 (by decide +kernel)
private theorem smallPrime7177 : IsPrimeNat 7177 :=
  primeNatOfCompact 7177 10 13 [2,2,2,3,13,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime110238721 : IsPrimeNat 110238721 :=
  primeNatOfCompact 110238721 7 27 [2,2,2,2,2,2,2,2,2,2,3,5,7177]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7177 PrimeFactors.nil))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw147 : intervalExcluded (runQ 110238721 244 3) 62327987399607435820705657422206683837452826060692521608537097630773424270574878730 :=
  replay_one_prime 110238721 244 3 3 3 274 24 62327987399607435820705657422206683837452826060692521608537097630773424270574878730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime110238721.2 (lucasChecks_of_half (110238721) (runP 110238721 244) 3 274 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 110238721 244) (runQ 110238721 244 3) 3 274 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain147 : intervalExcluded (runQ 95357623 52 1) 62327987399607435820705657422206683837452826060692521608537097630773424270574878730 :=
  intervalExcluded_join _ 24985729811144704100553747742887124184496647717723897447948443960567385634551889930 _ _ widereplayChain146 rw147 (by decide +kernel)
private theorem smallPrime44269 : IsPrimeNat 44269 :=
  primeNatOfCompact 44269 2 16 [2,2,3,7,17,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime31 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68794027 : IsPrimeNat 68794027 :=
  primeNatOfCompact 68794027 2 27 [2,3,7,37,44269]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime44269 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw148 : intervalExcluded (runQ 68794027 246 3) 155582111589420698349734741779380296238893893815969979195813947257717657306723778570 :=
  replay_one_prime 68794027 246 3 3 3 276 24 155582111589420698349734741779380296238893893815969979195813947257717657306723778570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68794027.2 (lucasChecks_of_half (68794027) (runP 68794027 246) 3 276 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68794027 246) (runQ 68794027 246 3) 3 276 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain148 : intervalExcluded (runQ 95357623 52 1) 155582111589420698349734741779380296238893893815969979195813947257717657306723778570 :=
  intervalExcluded_join _ 62327987399607435820705657422206683837452826060692521608537097630773424270574878730 _ _ widereplayChain147 rw148 (by decide +kernel)
private theorem smallPrime3539 : IsPrimeNat 3539 :=
  primeNatOfCompact 3539 2 12 [2,29,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime61 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime49547 : IsPrimeNat 49547 :=
  primeNatOfCompact 49547 2 16 [2,7,3539]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime3539 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85716311 : IsPrimeNat 85716311 :=
  primeNatOfCompact 85716311 7 27 [2,5,173,49547]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime173 (PrimeFactors.cons smallPrime49547 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw149 : intervalExcluded (runQ 85716311 247 3) 387705887984591711416546378186759000448837202053331156305529786801988604734377820170 :=
  replay_one_prime 85716311 247 3 3 3 277 24 387705887984591711416546378186759000448837202053331156305529786801988604734377820170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85716311.2 (lucasChecks_of_half (85716311) (runP 85716311 247) 3 277 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 85716311 247) (runQ 85716311 247 3) 3 277 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain149 : intervalExcluded (runQ 95357623 52 1) 387705887984591711416546378186759000448837202053331156305529786801988604734377820170 :=
  intervalExcluded_join _ 155582111589420698349734741779380296238893893815969979195813947257717657306723778570 _ _ widereplayChain148 rw149 (by decide +kernel)
#print axioms widereplayChain149
end Erdos287
