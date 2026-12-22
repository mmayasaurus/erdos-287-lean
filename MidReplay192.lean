module

public import CompactPrime
public import MidReplay144

@[expose] public section

namespace Erdos287
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime115523 : IsPrimeNat 115523 :=
  primeNatOfCompact 115523 2 17 [2,11,59,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime59 (PrimeFactors.cons smallPrime89 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime20794141 : IsPrimeNat 20794141 :=
  primeNatOfCompact 20794141 6 25 [2,2,3,3,5,115523]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime115523 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime124764847 : IsPrimeNat 124764847 :=
  primeNatOfCompact 124764847 3 27 [2,3,20794141]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime20794141 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw144 : intervalExcluded (runQ 124764847 688 1) 801123109077014018224823602131454067746218647823783513958377091838857663226142189108454372567984951960817251441585498459103466031153623060133240663213771978157828904027244516163768805453958212303438916070492245852155 :=
  replay_one_prime 124764847 688 1 3 2 716 6 801123109077014018224823602131454067746218647823783513958377091838857663226142189108454372567984951960817251441585498459103466031153623060133240663213771978157828904027244516163768805453958212303438916070492245852155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime124764847.2 (lucasChecks_of_half (124764847) (runP 124764847 688) 3 716 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 124764847 688) (runQ 124764847 688 1) 2 716 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain144 : intervalExcluded (runQ 116063459 497 3) 801123109077014018224823602131454067746218647823783513958377091838857663226142189108454372567984951960817251441585498459103466031153623060133240663213771978157828904027244516163768805453958212303438916070492245852155 :=
  intervalExcluded_join _ 322133018141321421346534947299995009221952631603113224387919315564748062246029647034514749272199476760307567928781853666652576149711008883819501414877207154988811436429064185009351059723990029218110288393693655203835 _ _ midreplayChain143 rw144 (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime607 : IsPrimeNat 607 :=
  primeNatOfCompact 607 3 10 [2,3,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime101 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime65557 : IsPrimeNat 65557 :=
  primeNatOfCompact 65557 5 17 [2,2,3,3,3,607]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime607 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75128323 : IsPrimeNat 75128323 :=
  primeNatOfCompact 75128323 2 27 [2,3,191,65557]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime191 (PrimeFactors.cons smallPrime65557 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw145 : intervalExcluded (runQ 75128323 690 1) 1929615180837023461800019173636476936850707526690701746101286453273825197697836552543267003182392005980715443358036609794472877008634890751941964152215358520766360251473552540334709622606089813180641592012334442741755 :=
  replay_one_prime 75128323 690 1 3 2 718 6 1929615180837023461800019173636476936850707526690701746101286453273825197697836552543267003182392005980715443358036609794472877008634890751941964152215358520766360251473552540334709622606089813180641592012334442741755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75128323.2 (lucasChecks_of_half (75128323) (runP 75128323 690) 3 718 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75128323 690) (runQ 75128323 690 1) 2 718 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain145 : intervalExcluded (runQ 116063459 497 3) 1929615180837023461800019173636476936850707526690701746101286453273825197697836552543267003182392005980715443358036609794472877008634890751941964152215358520766360251473552540334709622606089813180641592012334442741755 :=
  intervalExcluded_join _ 801123109077014018224823602131454067746218647823783513958377091838857663226142189108454372567984951960817251441585498459103466031153623060133240663213771978157828904027244516163768805453958212303438916070492245852155 _ _ midreplayChain144 rw145 (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime139 : IsPrimeNat 139 :=
  primeNatOfCompact 139 2 8 [2,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2503 : IsPrimeNat 2503 :=
  primeNatOfCompact 2503 3 12 [2,3,3,139]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime139 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime550661 : IsPrimeNat 550661 :=
  primeNatOfCompact 550661 2 20 [2,2,5,11,2503]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime2503 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93612371 : IsPrimeNat 93612371 :=
  primeNatOfCompact 93612371 2 27 [2,5,17,550661]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime550661 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw146 : intervalExcluded (runQ 93612371 691 1) 4808728452403963039125143860580284698898762976542478503250536579690285087184448966178608944963892276187263036047324228112011197480601279935804240397749450995837927067281815863074843328225794856376254018860218360791035 :=
  replay_one_prime 93612371 691 1 3 2 719 6 4808728452403963039125143860580284698898762976542478503250536579690285087184448966178608944963892276187263036047324228112011197480601279935804240397749450995837927067281815863074843328225794856376254018860218360791035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93612371.2 (lucasChecks_of_half (93612371) (runP 93612371 691) 3 719 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93612371 691) (runQ 93612371 691 1) 2 719 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain146 : intervalExcluded (runQ 116063459 497 3) 4808728452403963039125143860580284698898762976542478503250536579690285087184448966178608944963892276187263036047324228112011197480601279935804240397749450995837927067281815863074843328225794856376254018860218360791035 :=
  intervalExcluded_join _ 1929615180837023461800019173636476936850707526690701746101286453273825197697836552543267003182392005980715443358036609794472877008634890751941964152215358520766360251473552540334709622606089813180641592012334442741755 _ _ midreplayChain145 rw146 (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17317 : IsPrimeNat 17317 :=
  primeNatOfCompact 17317 2 15 [2,2,3,3,13,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime37 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime831217 : IsPrimeNat 831217 :=
  primeNatOfCompact 831217 5 20 [2,2,2,2,3,17317]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17317 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime114707947 : IsPrimeNat 114707947 :=
  primeNatOfCompact 114707947 2 27 [2,3,23,831217]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime831217 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw147 : intervalExcluded (runQ 114707947 690 3) 11784753714992344652437569994393554810959552811215450731388950242584380181880964242143181426152406120139782175028459797265224496963362783472462121698002990312245678696112247132066516839476869577805693182452454454722570 :=
  replay_one_prime 114707947 690 3 3 3 720 24 11784753714992344652437569994393554810959552811215450731388950242584380181880964242143181426152406120139782175028459797265224496963362783472462121698002990312245678696112247132066516839476869577805693182452454454722570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime114707947.2 (lucasChecks_of_half (114707947) (runP 114707947 690) 3 720 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 114707947 690) (runQ 114707947 690 3) 3 720 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain147 : intervalExcluded (runQ 116063459 497 3) 11784753714992344652437569994393554810959552811215450731388950242584380181880964242143181426152406120139782175028459797265224496963362783472462121698002990312245678696112247132066516839476869577805693182452454454722570 :=
  intervalExcluded_join _ 4808728452403963039125143860580284698898762976542478503250536579690285087184448966178608944963892276187263036047324228112011197480601279935804240397749450995837927067281815863074843328225794856376254018860218360791035 _ _ midreplayChain146 rw147 (by decide +kernel)
private theorem smallPrime131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime263 : IsPrimeNat 263 :=
  primeNatOfCompact 263 5 9 [2,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime131 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1579 : IsPrimeNat 1579 :=
  primeNatOfCompact 1579 3 11 [2,3,263]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime263 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime227377 : IsPrimeNat 227377 :=
  primeNatOfCompact 227377 10 18 [2,2,2,2,3,3,1579]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1579 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime69577363 : IsPrimeNat 69577363 :=
  primeNatOfCompact 69577363 2 27 [2,3,3,17,227377]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime227377 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw148 : intervalExcluded (runQ 69577363 694 1) 28592686332137769185381990746912359191382936502685655658939288145998514925726562671917265926213940659033405423353438019258733036228511354539503615913625598478912744618148156987013322879395440133494620316833659444264955 :=
  replay_one_prime 69577363 694 1 3 2 722 6 28592686332137769185381990746912359191382936502685655658939288145998514925726562671917265926213940659033405423353438019258733036228511354539503615913625598478912744618148156987013322879395440133494620316833659444264955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime69577363.2 (lucasChecks_of_half (69577363) (runP 69577363 694) 3 722 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69577363 694) (runQ 69577363 694 1) 2 722 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain148 : intervalExcluded (runQ 116063459 497 3) 28592686332137769185381990746912359191382936502685655658939288145998514925726562671917265926213940659033405423353438019258733036228511354539503615913625598478912744618148156987013322879395440133494620316833659444264955 :=
  intervalExcluded_join _ 11784753714992344652437569994393554810959552811215450731388950242584380181880964242143181426152406120139782175028459797265224496963362783472462121698002990312245678696112247132066516839476869577805693182452454454722570 _ _ midreplayChain147 rw148 (by decide +kernel)
private theorem smallPrime953 : IsPrimeNat 953 :=
  primeNatOfCompact 953 3 10 [2,2,2,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1907 : IsPrimeNat 1907 :=
  primeNatOfCompact 1907 2 11 [2,953]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime953 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85967561 : IsPrimeNat 85967561 :=
  primeNatOfCompact 85967561 12 27 [2,2,2,5,7,7,23,1907]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime1907 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw149 : intervalExcluded (runQ 85967561 695 1) 70656414685101530302269334290137549491179286807801432965628733270265049791749329327654183889234734080273622378297593930955512271273913034346168135483236965114571490346309140598462866218345272521985258776169397081866235 :=
  replay_one_prime 85967561 695 1 3 2 723 6 70656414685101530302269334290137549491179286807801432965628733270265049791749329327654183889234734080273622378297593930955512271273913034346168135483236965114571490346309140598462866218345272521985258776169397081866235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85967561.2 (lucasChecks_of_half (85967561) (runP 85967561 695) 3 723 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 85967561 695) (runQ 85967561 695 1) 2 723 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain149 : intervalExcluded (runQ 116063459 497 3) 70656414685101530302269334290137549491179286807801432965628733270265049791749329327654183889234734080273622378297593930955512271273913034346168135483236965114571490346309140598462866218345272521985258776169397081866235 :=
  intervalExcluded_join _ 28592686332137769185381990746912359191382936502685655658939288145998514925726562671917265926213940659033405423353438019258733036228511354539503615913625598478912744618148156987013322879395440133494620316833659444264955 _ _ midreplayChain148 rw149 (by decide +kernel)
private theorem smallPrime57301 : IsPrimeNat 57301 :=
  primeNatOfCompact 57301 6 16 [2,2,3,5,5,191]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime191 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2979653 : IsPrimeNat 2979653 :=
  primeNatOfCompact 2979653 2 22 [2,2,13,57301]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime57301 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5959307 : IsPrimeNat 5959307 :=
  primeNatOfCompact 5959307 2 23 [2,2979653]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2979653 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107267527 : IsPrimeNat 107267527 :=
  primeNatOfCompact 107267527 5 27 [2,3,3,5959307]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5959307 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw150 : intervalExcluded (runQ 107267527 696 1) 176325553075940467810642993052678449811060951455784211937320641632346752880259463471018725702860218339649555856350080026669746937631644354953364742300593573960423407479315484813915138538680640609878692251714289255055355 :=
  replay_one_prime 107267527 696 1 3 2 724 6 176325553075940467810642993052678449811060951455784211937320641632346752880259463471018725702860218339649555856350080026669746937631644354953364742300593573960423407479315484813915138538680640609878692251714289255055355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime107267527.2 (lucasChecks_of_half (107267527) (runP 107267527 696) 3 724 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 107267527 696) (runQ 107267527 696 1) 2 724 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain150 : intervalExcluded (runQ 116063459 497 3) 176325553075940467810642993052678449811060951455784211937320641632346752880259463471018725702860218339649555856350080026669746937631644354953364742300593573960423407479315484813915138538680640609878692251714289255055355 :=
  intervalExcluded_join _ 70656414685101530302269334290137549491179286807801432965628733270265049791749329327654183889234734080273622378297593930955512271273913034346168135483236965114571490346309140598462866218345272521985258776169397081866235 _ _ midreplayChain149 rw150 (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime14153 : IsPrimeNat 14153 :=
  primeNatOfCompact 14153 3 14 [2,2,2,29,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime61 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime787 : IsPrimeNat 787 :=
  primeNatOfCompact 787 2 10 [2,3,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime131 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4723 : IsPrimeNat 4723 :=
  primeNatOfCompact 4723 2 13 [2,3,787]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime787 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime133689239 : IsPrimeNat 133689239 :=
  primeNatOfCompact 133689239 13 27 [2,4723,14153]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime4723 (PrimeFactors.cons smallPrime14153 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw151 : intervalExcluded (runQ 133689239 697 1) 439514728571613109919255579405589705949694027769275103025636309837182229001754571893669031709197932999827480857714478984018680181086956467866761072763380927968241897917467518491190189959647096314007094606495025767383035 :=
  replay_one_prime 133689239 697 1 3 2 725 6 439514728571613109919255579405589705949694027769275103025636309837182229001754571893669031709197932999827480857714478984018680181086956467866761072763380927968241897917467518491190189959647096314007094606495025767383035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime133689239.2 (lucasChecks_of_half (133689239) (runP 133689239 697) 3 725 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 133689239 697) (runQ 133689239 697 1) 2 725 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain151 : intervalExcluded (runQ 116063459 497 3) 439514728571613109919255579405589705949694027769275103025636309837182229001754571893669031709197932999827480857714478984018680181086956467866761072763380927968241897917467518491190189959647096314007094606495025767383035 :=
  intervalExcluded_join _ 176325553075940467810642993052678449811060951455784211937320641632346752880259463471018725702860218339649555856350080026669746937631644354953364742300593573960423407479315484813915138538680640609878692251714289255055355 _ _ midreplayChain150 rw151 (by decide +kernel)
private theorem smallPrime733 : IsPrimeNat 733 :=
  primeNatOfCompact 733 6 10 [2,2,3,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime61 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime619 : IsPrimeNat 619 :=
  primeNatOfCompact 619 2 10 [2,3,103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime103 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83485769 : IsPrimeNat 83485769 :=
  primeNatOfCompact 83485769 3 27 [2,2,2,23,619,733]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime619 (PrimeFactors.cons smallPrime733 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw152 : intervalExcluded (runQ 83485769 699 1) 1097866226963185632378102771733668691156034816625002601702279838426768909391296117223279140476752173290509166762152722267052121533374988142145990903543577260137213659377903237634817645541006237738908746864180732478095355 :=
  replay_one_prime 83485769 699 1 3 2 727 6 1097866226963185632378102771733668691156034816625002601702279838426768909391296117223279140476752173290509166762152722267052121533374988142145990903543577260137213659377903237634817645541006237738908746864180732478095355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83485769.2 (lucasChecks_of_half (83485769) (runP 83485769 699) 3 727 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83485769 699) (runQ 83485769 699 1) 2 727 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain152 : intervalExcluded (runQ 116063459 497 3) 1097866226963185632378102771733668691156034816625002601702279838426768909391296117223279140476752173290509166762152722267052121533374988142145990903543577260137213659377903237634817645541006237738908746864180732478095355 :=
  intervalExcluded_join _ 439514728571613109919255579405589705949694027769275103025636309837182229001754571893669031709197932999827480857714478984018680181086956467866761072763380927968241897917467518491190189959647096314007094606495025767383035 _ _ midreplayChain151 rw152 (by decide +kernel)
private theorem smallPrime1049 : IsPrimeNat 1049 :=
  primeNatOfCompact 1049 3 11 [2,2,2,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime131 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2099 : IsPrimeNat 2099 :=
  primeNatOfCompact 2099 2 12 [2,1049]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1049 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime102981139 : IsPrimeNat 102981139 :=
  primeNatOfCompact 102981139 3 27 [2,3,13,17,37,2099]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime2099 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw153 : intervalExcluded (runQ 102981139 698 3) 2708473932181216836865509428132361252224620273658829298230794679699833162677185637181608836860254394403003268332053800235383581311286305405887512338313772312103385163262843200100874370459738918340863755333822465777336330 :=
  replay_one_prime 102981139 698 3 3 3 728 24 2708473932181216836865509428132361252224620273658829298230794679699833162677185637181608836860254394403003268332053800235383581311286305405887512338313772312103385163262843200100874370459738918340863755333822465777336330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime102981139.2 (lucasChecks_of_half (102981139) (runP 102981139 698) 3 728 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 102981139 698) (runQ 102981139 698 3) 3 728 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain153 : intervalExcluded (runQ 116063459 497 3) 2708473932181216836865509428132361252224620273658829298230794679699833162677185637181608836860254394403003268332053800235383581311286305405887512338313772312103385163262843200100874370459738918340863755333822465777336330 :=
  intervalExcluded_join _ 1097866226963185632378102771733668691156034816625002601702279838426768909391296117223279140476752173290509166762152722267052121533374988142145990903543577260137213659377903237634817645541006237738908746864180732478095355 _ _ midreplayChain152 rw153 (by decide +kernel)
private theorem smallPrime761 : IsPrimeNat 761 :=
  primeNatOfCompact 761 6 10 [2,2,2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1523 : IsPrimeNat 1523 :=
  primeNatOfCompact 1523 2 11 [2,761]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime761 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime571 : IsPrimeNat 571 :=
  primeNatOfCompact 571 3 10 [2,3,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime126966419 : IsPrimeNat 126966419 :=
  primeNatOfCompact 126966419 2 27 [2,73,571,1523]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime73 (PrimeFactors.cons smallPrime571 (PrimeFactors.cons smallPrime1523 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw154 : intervalExcluded (runQ 126966419 701 1) 6678606188729335394888590554445193429241753089976244751549058629187230325012558141373482510712989956080461837296574743288244469902189496682997047807249756071334910598672122996722894229906554716522855556717576954776125435 :=
  replay_one_prime 126966419 701 1 3 2 729 6 6678606188729335394888590554445193429241753089976244751549058629187230325012558141373482510712989956080461837296574743288244469902189496682997047807249756071334910598672122996722894229906554716522855556717576954776125435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime126966419.2 (lucasChecks_of_half (126966419) (runP 126966419 701) 3 729 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 126966419 701) (runQ 126966419 701 1) 2 729 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain154 : intervalExcluded (runQ 116063459 497 3) 6678606188729335394888590554445193429241753089976244751549058629187230325012558141373482510712989956080461837296574743288244469902189496682997047807249756071334910598672122996722894229906554716522855556717576954776125435 :=
  intervalExcluded_join _ 2708473932181216836865509428132361252224620273658829298230794679699833162677185637181608836860254394403003268332053800235383581311286305405887512338313772312103385163262843200100874370459738918340863755333822465777336330 _ _ midreplayChain153 rw154 (by decide +kernel)
private theorem smallPrime2593 : IsPrimeNat 2593 :=
  primeNatOfCompact 2593 7 12 [2,2,2,2,2,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79293941 : IsPrimeNat 79293941 :=
  primeNatOfCompact 79293941 3 27 [2,2,5,11,139,2593]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime139 (PrimeFactors.cons smallPrime2593 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw155 : intervalExcluded (runQ 79293941 703 1) 16683876233174341501165204982187753299142295074200495257911959021174350655505424927236502784850778330954950605619465323232852711707982871307137160795319950866215174336810491575631139708380710814730784323873407840697712635 :=
  replay_one_prime 79293941 703 1 3 2 731 6 16683876233174341501165204982187753299142295074200495257911959021174350655505424927236502784850778330954950605619465323232852711707982871307137160795319950866215174336810491575631139708380710814730784323873407840697712635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime79293941.2 (lucasChecks_of_half (79293941) (runP 79293941 703) 3 731 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 79293941 703) (runQ 79293941 703 1) 2 731 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain155 : intervalExcluded (runQ 116063459 497 3) 16683876233174341501165204982187753299142295074200495257911959021174350655505424927236502784850778330954950605619465323232852711707982871307137160795319950866215174336810491575631139708380710814730784323873407840697712635 :=
  intervalExcluded_join _ 6678606188729335394888590554445193429241753089976244751549058629187230325012558141373482510712989956080461837296574743288244469902189496682997047807249756071334910598672122996722894229906554716522855556717576954776125435 _ _ midreplayChain154 rw155 (by decide +kernel)
private theorem smallPrime127 : IsPrimeNat 127 :=
  primeNatOfCompact 127 3 7 [2,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime509 : IsPrimeNat 509 :=
  primeNatOfCompact 509 2 9 [2,2,127]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime127 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4073 : IsPrimeNat 4073 :=
  primeNatOfCompact 4073 3 12 [2,2,2,509]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime509 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime98900587 : IsPrimeNat 98900587 :=
  primeNatOfCompact 98900587 2 27 [2,3,3,19,71,4073]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime4073 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw156 : intervalExcluded (runQ 98900587 704 1) 41618442269032667900910611990232478052676422763894092152594840544351016912460469255478736092808823421661558868710299544674513551355992724796496682947579311097170443583271849852650774732910831586845275267664603759205416955 :=
  replay_one_prime 98900587 704 1 3 2 732 6 41618442269032667900910611990232478052676422763894092152594840544351016912460469255478736092808823421661558868710299544674513551355992724796496682947579311097170443583271849852650774732910831586845275267664603759205416955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime98900587.2 (lucasChecks_of_half (98900587) (runP 98900587 704) 3 732 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 98900587 704) (runQ 98900587 704 1) 2 732 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain156 : intervalExcluded (runQ 116063459 497 3) 41618442269032667900910611990232478052676422763894092152594840544351016912460469255478736092808823421661558868710299544674513551355992724796496682947579311097170443583271849852650774732910831586845275267664603759205416955 :=
  intervalExcluded_join _ 16683876233174341501165204982187753299142295074200495257911959021174350655505424927236502784850778330954950605619465323232852711707982871307137160795319950866215174336810491575631139708380710814730784323873407840697712635 _ _ midreplayChain155 rw156 (by decide +kernel)
private theorem smallPrime567937 : IsPrimeNat 567937 :=
  primeNatOfCompact 567937 5 20 [2,2,2,2,2,2,2,3,3,17,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime29 PrimeFactors.nil))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime121538519 : IsPrimeNat 121538519 :=
  primeNatOfCompact 121538519 7 27 [2,107,567937]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime107 (PrimeFactors.cons smallPrime567937 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw157 : intervalExcluded (runQ 121538519 705 1) 102289460354067059668624909833477486806469539133100891162069623040793001798551470262879596876646059720580998859680483932943991810225308319889765330389016682090883056208431074438042382604677625020033392484905767639491543035 :=
  replay_one_prime 121538519 705 1 3 2 733 6 102289460354067059668624909833477486806469539133100891162069623040793001798551470262879596876646059720580998859680483932943991810225308319889765330389016682090883056208431074438042382604677625020033392484905767639491543035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime121538519.2 (lucasChecks_of_half (121538519) (runP 121538519 705) 3 733 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 121538519 705) (runQ 121538519 705 1) 2 733 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain157 : intervalExcluded (runQ 116063459 497 3) 102289460354067059668624909833477486806469539133100891162069623040793001798551470262879596876646059720580998859680483932943991810225308319889765330389016682090883056208431074438042382604677625020033392484905767639491543035 :=
  intervalExcluded_join _ 41618442269032667900910611990232478052676422763894092152594840544351016912460469255478736092808823421661558868710299544674513551355992724796496682947579311097170443583271849852650774732910831586845275267664603759205416955 _ _ midreplayChain156 rw157 (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime269 : IsPrimeNat 269 :=
  primeNatOfCompact 269 2 9 [2,2,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime67 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3229 : IsPrimeNat 3229 :=
  primeNatOfCompact 3229 6 12 [2,2,3,269]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime269 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime174367 : IsPrimeNat 174367 :=
  primeNatOfCompact 174367 6 18 [2,3,3,3,3229]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3229 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73931609 : IsPrimeNat 73931609 :=
  primeNatOfCompact 73931609 3 27 [2,2,2,53,174367]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime174367 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw158 : intervalExcluded (runQ 73931609 705 3) 248889798886487580622911700988191658477542074956454390988446617534620419684620447476419934666533750296978480066005852944816529199694450665818531275934886099272625448935304163079467642884719625192396031751467750399944949770 :=
  replay_one_prime 73931609 705 3 3 3 735 24 248889798886487580622911700988191658477542074956454390988446617534620419684620447476419934666533750296978480066005852944816529199694450665818531275934886099272625448935304163079467642884719625192396031751467750399944949770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73931609.2 (lucasChecks_of_half (73931609) (runP 73931609 705) 3 735 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73931609 705) (runQ 73931609 705 3) 3 735 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain158 : intervalExcluded (runQ 116063459 497 3) 248889798886487580622911700988191658477542074956454390988446617534620419684620447476419934666533750296978480066005852944816529199694450665818531275934886099272625448935304163079467642884719625192396031751467750399944949770 :=
  intervalExcluded_join _ 102289460354067059668624909833477486806469539133100891162069623040793001798551470262879596876646059720580998859680483932943991810225308319889765330389016682090883056208431074438042382604677625020033392484905767639491543035 _ _ midreplayChain157 rw158 (by decide +kernel)
private theorem smallPrime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime89 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime96661 : IsPrimeNat 96661 :=
  primeNatOfCompact 96661 7 17 [2,2,3,3,3,5,179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime179 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime91634629 : IsPrimeNat 91634629 :=
  primeNatOfCompact 91634629 2 27 [2,2,3,79,96661]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime79 (PrimeFactors.cons smallPrime96661 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw159 : intervalExcluded (runQ 91634629 706 3) 616973570339796136818504859533406773427162199879212402198557563763824937548011208854273060968335179190872549299781690032657618104366371902472299630194438642992450032276317481091004389563488943505186367325455273491032965130 :=
  replay_one_prime 91634629 706 3 3 3 736 24 616973570339796136818504859533406773427162199879212402198557563763824937548011208854273060968335179190872549299781690032657618104366371902472299630194438642992450032276317481091004389563488943505186367325455273491032965130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91634629.2 (lucasChecks_of_half (91634629) (runP 91634629 706) 3 736 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91634629 706) (runQ 91634629 706 3) 3 736 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain159 : intervalExcluded (runQ 116063459 497 3) 616973570339796136818504859533406773427162199879212402198557563763824937548011208854273060968335179190872549299781690032657618104366371902472299630194438642992450032276317481091004389563488943505186367325455273491032965130 :=
  intervalExcluded_join _ 248889798886487580622911700988191658477542074956454390988446617534620419684620447476419934666533750296978480066005852944816529199694450665818531275934886099272625448935304163079467642884719625192396031751467750399944949770 _ _ midreplayChain158 rw159 (by decide +kernel)
private theorem smallPrime199 : IsPrimeNat 199 :=
  primeNatOfCompact 199 3 8 [2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime163 : IsPrimeNat 163 :=
  primeNatOfCompact 163 2 8 [2,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime114178241 : IsPrimeNat 114178241 :=
  primeNatOfCompact 114178241 3 27 [2,2,2,2,2,2,5,11,163,199]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime163 (PrimeFactors.cons smallPrime199 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw160 : intervalExcluded (runQ 114178241 709 1) 1537518245528940706477509089090685708508710644834910272805618831452875109063120076041657208762208606932508690229647899855328260027250326148559202940638336457701049260879381220575938428771025534296004053192605988536933416955 :=
  replay_one_prime 114178241 709 1 3 2 737 6 1537518245528940706477509089090685708508710644834910272805618831452875109063120076041657208762208606932508690229647899855328260027250326148559202940638336457701049260879381220575938428771025534296004053192605988536933416955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime114178241.2 (lucasChecks_of_half (114178241) (runP 114178241 709) 3 737 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 114178241 709) (runQ 114178241 709 1) 2 737 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain160 : intervalExcluded (runQ 116063459 497 3) 1537518245528940706477509089090685708508710644834910272805618831452875109063120076041657208762208606932508690229647899855328260027250326148559202940638336457701049260879381220575938428771025534296004053192605988536933416955 :=
  intervalExcluded_join _ 616973570339796136818504859533406773427162199879212402198557563763824937548011208854273060968335179190872549299781690032657618104366371902472299630194438642992450032276317481091004389563488943505186367325455273491032965130 _ _ midreplayChain159 rw160 (by decide +kernel)
private theorem smallPrime13567 : IsPrimeNat 13567 :=
  primeNatOfCompact 13567 3 14 [2,3,7,17,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71281019 : IsPrimeNat 71281019 :=
  primeNatOfCompact 71281019 2 27 [2,37,71,13567]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime13567 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw161 : intervalExcluded (runQ 71281019 709 3) 3839465954722321831820714367184754955586953389480907873476610985154349619162738173190347617608365789860773338272907753514883836903368340240997244560336049779214279143945793647044068863665805387898334028099072156083221954570 :=
  replay_one_prime 71281019 709 3 3 3 739 24 3839465954722321831820714367184754955586953389480907873476610985154349619162738173190347617608365789860773338272907753514883836903368340240997244560336049779214279143945793647044068863665805387898334028099072156083221954570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71281019.2 (lucasChecks_of_half (71281019) (runP 71281019 709) 3 739 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71281019 709) (runQ 71281019 709 3) 3 739 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain161 : intervalExcluded (runQ 116063459 497 3) 3839465954722321831820714367184754955586953389480907873476610985154349619162738173190347617608365789860773338272907753514883836903368340240997244560336049779214279143945793647044068863665805387898334028099072156083221954570 :=
  intervalExcluded_join _ 1537518245528940706477509089090685708508710644834910272805618831452875109063120076041657208762208606932508690229647899855328260027250326148559202940638336457701049260879381220575938428771025534296004053192605988536933416955 _ _ midreplayChain160 rw161 (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime941 : IsPrimeNat 941 :=
  primeNatOfCompact 941 2 10 [2,2,5,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime47 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime14811341 : IsPrimeNat 14811341 :=
  primeNatOfCompact 14811341 2 24 [2,2,5,787,941]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime787 (PrimeFactors.cons smallPrime941 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime88868047 : IsPrimeNat 88868047 :=
  primeNatOfCompact 88868047 3 27 [2,3,14811341]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime14811341 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw162 : intervalExcluded (runQ 88868047 710 3) 9573539932675854942516165206800706961739261510927576007374123493644585642362557039869869201167235799660477033359572625246143353182671872826311151821733592432890281269275753627422574384002265329697443849134863378515817922570 :=
  replay_one_prime 88868047 710 3 3 3 740 24 9573539932675854942516165206800706961739261510927576007374123493644585642362557039869869201167235799660477033359572625246143353182671872826311151821733592432890281269275753627422574384002265329697443849134863378515817922570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime88868047.2 (lucasChecks_of_half (88868047) (runP 88868047 710) 3 740 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 88868047 710) (runQ 88868047 710 3) 3 740 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain162 : intervalExcluded (runQ 116063459 497 3) 9573539932675854942516165206800706961739261510927576007374123493644585642362557039869869201167235799660477033359572625246143353182671872826311151821733592432890281269275753627422574384002265329697443849134863378515817922570 :=
  intervalExcluded_join _ 3839465954722321831820714367184754955586953389480907873476610985154349619162738173190347617608365789860773338272907753514883836903368340240997244560336049779214279143945793647044068863665805387898334028099072156083221954570 _ _ midreplayChain161 rw162 (by decide +kernel)
private theorem smallPrime277 : IsPrimeNat 277 :=
  primeNatOfCompact 277 5 9 [2,2,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime10975849 : IsPrimeNat 10975849 :=
  primeNatOfCompact 10975849 7 24 [2,2,2,3,13,127,277]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime127 (PrimeFactors.cons smallPrime277 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109758491 : IsPrimeNat 109758491 :=
  primeNatOfCompact 109758491 2 27 [2,5,10975849]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime10975849 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw163 : intervalExcluded (runQ 109758491 713 1) 23648033956203480664438727593623128318633942273847668844510303396451996079670343956080044830680058491932702684952744640645139822078234983819545783883950552203382078165423650663408367322921886269633199510691942176180781711355 :=
  replay_one_prime 109758491 713 1 3 2 741 6 23648033956203480664438727593623128318633942273847668844510303396451996079670343956080044830680058491932702684952744640645139822078234983819545783883950552203382078165423650663408367322921886269633199510691942176180781711355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime109758491.2 (lucasChecks_of_half (109758491) (runP 109758491 713) 3 741 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 109758491 713) (runQ 109758491 713 1) 2 741 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain163 : intervalExcluded (runQ 116063459 497 3) 23648033956203480664438727593623128318633942273847668844510303396451996079670343956080044830680058491932702684952744640645139822078234983819545783883950552203382078165423650663408367322921886269633199510691942176180781711355 :=
  intervalExcluded_join _ 9573539932675854942516165206800706961739261510927576007374123493644585642362557039869869201167235799660477033359572625246143353182671872826311151821733592432890281269275753627422574384002265329697443849134863378515817922570 _ _ midreplayChain162 rw163 (by decide +kernel)
private theorem smallPrime255137 : IsPrimeNat 255137 :=
  primeNatOfCompact 255137 5 18 [2,2,2,2,2,7,17,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime67 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime34188359 : IsPrimeNat 34188359 :=
  primeNatOfCompact 34188359 7 26 [2,67,255137]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime255137 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68376719 : IsPrimeNat 68376719 :=
  primeNatOfCompact 68376719 11 27 [2,34188359]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime34188359 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw164 : intervalExcluded (runQ 68376719 715 1) 58928469514974789666678641541699578830549903778145167880857097714433546027112224832545613874914258375015238808250720158758330754746016670531617595663468642910022777494388419657337946261969366047813741025777055398655646760955 :=
  replay_one_prime 68376719 715 1 3 2 743 6 58928469514974789666678641541699578830549903778145167880857097714433546027112224832545613874914258375015238808250720158758330754746016670531617595663468642910022777494388419657337946261969366047813741025777055398655646760955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68376719.2 (lucasChecks_of_half (68376719) (runP 68376719 715) 3 743 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68376719 715) (runQ 68376719 715 1) 2 743 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain164 : intervalExcluded (runQ 116063459 497 3) 58928469514974789666678641541699578830549903778145167880857097714433546027112224832545613874914258375015238808250720158758330754746016670531617595663468642910022777494388419657337946261969366047813741025777055398655646760955 :=
  intervalExcluded_join _ 23648033956203480664438727593623128318633942273847668844510303396451996079670343956080044830680058491932702684952744640645139822078234983819545783883950552203382078165423650663408367322921886269633199510691942176180781711355 _ _ midreplayChain163 rw164 (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime683 : IsPrimeNat 683 :=
  primeNatOfCompact 683 5 10 [2,11,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4099 : IsPrimeNat 4099 :=
  primeNatOfCompact 4099 2 13 [2,3,683]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime683 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85390369 : IsPrimeNat 85390369 :=
  primeNatOfCompact 85390369 19 27 [2,2,2,2,2,3,7,31,4099]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime4099 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw165 : intervalExcluded (runQ 85390369 714 3) 147182369381863681272424791416635709691927299305785936318861266511033883367044765130132470325475791431404938352179467367309988798140807685634821192885736071601097992685221488438687465802848330102498395381081132957685430353930 :=
  replay_one_prime 85390369 714 3 3 3 744 24 147182369381863681272424791416635709691927299305785936318861266511033883367044765130132470325475791431404938352179467367309988798140807685634821192885736071601097992685221488438687465802848330102498395381081132957685430353930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85390369.2 (lucasChecks_of_half (85390369) (runP 85390369 714) 3 744 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 85390369 714) (runQ 85390369 714 3) 3 744 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain165 : intervalExcluded (runQ 116063459 497 3) 147182369381863681272424791416635709691927299305785936318861266511033883367044765130132470325475791431404938352179467367309988798140807685634821192885736071601097992685221488438687465802848330102498395381081132957685430353930 :=
  intervalExcluded_join _ 58928469514974789666678641541699578830549903778145167880857097714433546027112224832545613874914258375015238808250720158758330754746016670531617595663468642910022777494388419657337946261969366047813741025777055398655646760955 _ _ midreplayChain164 rw165 (by decide +kernel)
private theorem smallPrime3163 : IsPrimeNat 3163 :=
  primeNatOfCompact 3163 3 12 [2,3,17,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime31 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime106403321 : IsPrimeNat 106403321 :=
  primeNatOfCompact 106403321 3 27 [2,2,2,5,29,29,3163]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime3163 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw166 : intervalExcluded (runQ 106403321 717 1) 366802323922010756427847349610641316198386530843932016253995897243167747261526061926517544679179805708646817920933516890948431071775332493852297749509055091396797071298316417638140227324629398948026554744554227588366136770555 :=
  replay_one_prime 106403321 717 1 3 2 745 6 366802323922010756427847349610641316198386530843932016253995897243167747261526061926517544679179805708646817920933516890948431071775332493852297749509055091396797071298316417638140227324629398948026554744554227588366136770555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime106403321.2 (lucasChecks_of_half (106403321) (runP 106403321 717) 3 745 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 106403321 717) (runQ 106403321 717 1) 2 745 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain166 : intervalExcluded (runQ 116063459 497 3) 366802323922010756427847349610641316198386530843932016253995897243167747261526061926517544679179805708646817920933516890948431071775332493852297749509055091396797071298316417638140227324629398948026554744554227588366136770555 :=
  intervalExcluded_join _ 147182369381863681272424791416635709691927299305785936318861266511033883367044765130132470325475791431404938352179467367309988798140807685634821192885736071601097992685221488438687465802848330102498395381081132957685430353930 _ _ midreplayChain165 rw166 (by decide +kernel)
private theorem smallPrime4481 : IsPrimeNat 4481 :=
  primeNatOfCompact 4481 3 13 [2,2,2,2,2,2,2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime137 : IsPrimeNat 137 :=
  primeNatOfCompact 137 3 8 [2,2,2,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime132601753 : IsPrimeNat 132601753 :=
  primeNatOfCompact 132601753 5 27 [2,2,2,3,3,3,137,4481]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime137 (PrimeFactors.cons smallPrime4481 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw167 : intervalExcluded (runQ 132601753 716 3) 914231448782175916993955039707358494611899374108707655245165688564399424336375840499241252248415532804017936887281924897717652867565626280455596017775715750315547204385147770481665958585340740931284974642442932430244581212170 :=
  replay_one_prime 132601753 716 3 3 3 746 24 914231448782175916993955039707358494611899374108707655245165688564399424336375840499241252248415532804017936887281924897717652867565626280455596017775715750315547204385147770481665958585340740931284974642442932430244581212170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime132601753.2 (lucasChecks_of_half (132601753) (runP 132601753 716) 3 746 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 132601753 716) (runQ 132601753 716 3) 3 746 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain167 : intervalExcluded (runQ 116063459 497 3) 914231448782175916993955039707358494611899374108707655245165688564399424336375840499241252248415532804017936887281924897717652867565626280455596017775715750315547204385147770481665958585340740931284974642442932430244581212170 :=
  intervalExcluded_join _ 366802323922010756427847349610641316198386530843932016253995897243167747261526061926517544679179805708646817920933516890948431071775332493852297749509055091396797071298316417638140227324629398948026554744554227588366136770555 _ _ midreplayChain166 rw167 (by decide +kernel)
private theorem smallPrime7639 : IsPrimeNat 7639 :=
  primeNatOfCompact 7639 7 13 [2,3,19,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime67 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1783 : IsPrimeNat 1783 :=
  primeNatOfCompact 1783 10 11 [2,3,3,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime81722023 : IsPrimeNat 81722023 :=
  primeNatOfCompact 81722023 3 27 [2,3,1783,7639]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1783 (PrimeFactors.cons smallPrime7639 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw168 : intervalExcluded (runQ 81722023 720 1) 2253751305526113286862084986642089540578517592436275303305273831173881592253280880047591078190159850612750446239274133094622200813565837697509071942461437938569316075160748348710033314441273291258027700954576010778738153226235 :=
  replay_one_prime 81722023 720 1 3 2 748 6 2253751305526113286862084986642089540578517592436275303305273831173881592253280880047591078190159850612750446239274133094622200813565837697509071942461437938569316075160748348710033314441273291258027700954576010778738153226235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime81722023.2 (lucasChecks_of_half (81722023) (runP 81722023 720) 3 748 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 81722023 720) (runQ 81722023 720 1) 2 748 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain168 : intervalExcluded (runQ 116063459 497 3) 2253751305526113286862084986642089540578517592436275303305273831173881592253280880047591078190159850612750446239274133094622200813565837697509071942461437938569316075160748348710033314441273291258027700954576010778738153226235 :=
  intervalExcluded_join _ 914231448782175916993955039707358494611899374108707655245165688564399424336375840499241252248415532804017936887281924897717652867565626280455596017775715750315547204385147770481665958585340740931284974642442932430244581212170 _ _ midreplayChain167 rw168 (by decide +kernel)
private theorem smallPrime827 : IsPrimeNat 827 :=
  primeNatOfCompact 827 2 10 [2,7,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime59 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime173671 : IsPrimeNat 173671 :=
  primeNatOfCompact 173671 3 18 [2,3,5,7,827]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime827 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime293 : IsPrimeNat 293 :=
  primeNatOfCompact 293 2 9 [2,2,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime73 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101771207 : IsPrimeNat 101771207 :=
  primeNatOfCompact 101771207 5 27 [2,293,173671]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime293 (PrimeFactors.cons smallPrime173671 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw169 : intervalExcluded (runQ 101771207 719 3) 5613345882081708114902922352451904660919889701041145498849650534570837937252195650429886236904437461608098039950859741416786674157417206288238829942673716972566651957052313266192076116884647201359467754869021115402324090552330 :=
  replay_one_prime 101771207 719 3 3 3 749 24 5613345882081708114902922352451904660919889701041145498849650534570837937252195650429886236904437461608098039950859741416786674157417206288238829942673716972566651957052313266192076116884647201359467754869021115402324090552330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime101771207.2 (lucasChecks_of_half (101771207) (runP 101771207 719) 3 749 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 101771207 719) (runQ 101771207 719 3) 3 749 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain169 : intervalExcluded (runQ 116063459 497 3) 5613345882081708114902922352451904660919889701041145498849650534570837937252195650429886236904437461608098039950859741416786674157417206288238829942673716972566651957052313266192076116884647201359467754869021115402324090552330 :=
  intervalExcluded_join _ 2253751305526113286862084986642089540578517592436275303305273831173881592253280880047591078190159850612750446239274133094622200813565837697509071942461437938569316075160748348710033314441273291258027700954576010778738153226235 _ _ midreplayChain168 rw169 (by decide +kernel)
private theorem smallPrime373 : IsPrimeNat 373 :=
  primeNatOfCompact 373 2 9 [2,2,3,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime725113 : IsPrimeNat 725113 :=
  primeNatOfCompact 725113 5 20 [2,2,2,3,3,3,3,3,373]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime373 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime126169663 : IsPrimeNat 126169663 :=
  primeNatOfCompact 126169663 3 27 [2,3,29,725113]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime725113 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw170 : intervalExcluded (runQ 126169663 720 3) 13918159745215301442217679327003049787478530220783017277643711066816225775345764961298032981736593489269890800677258551818553497578782530657980189571328405083888112331409822783488920140992030236399125903875562825351876585717770 :=
  replay_one_prime 126169663 720 3 3 3 750 24 13918159745215301442217679327003049787478530220783017277643711066816225775345764961298032981736593489269890800677258551818553497578782530657980189571328405083888112331409822783488920140992030236399125903875562825351876585717770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime126169663.2 (lucasChecks_of_half (126169663) (runP 126169663 720) 3 750 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 126169663 720) (runQ 126169663 720 3) 3 750 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain170 : intervalExcluded (runQ 116063459 497 3) 13918159745215301442217679327003049787478530220783017277643711066816225775345764961298032981736593489269890800677258551818553497578782530657980189571328405083888112331409822783488920140992030236399125903875562825351876585717770 :=
  intervalExcluded_join _ 5613345882081708114902922352451904660919889701041145498849650534570837937252195650429886236904437461608098039950859741416786674157417206288238829942673716972566651957052313266192076116884647201359467754869021115402324090552330 _ _ midreplayChain169 rw170 (by decide +kernel)
private theorem smallPrime4051 : IsPrimeNat 4051 :=
  primeNatOfCompact 4051 10 12 [2,3,3,3,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime809 : IsPrimeNat 809 :=
  primeNatOfCompact 809 3 10 [2,2,2,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime101 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1619 : IsPrimeNat 1619 :=
  primeNatOfCompact 1619 2 11 [2,809]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime809 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78702829 : IsPrimeNat 78702829 :=
  primeNatOfCompact 78702829 2 27 [2,2,3,1619,4051]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1619 (PrimeFactors.cons smallPrime4051 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw171 : intervalExcluded (runQ 78702829 722 3) 34727794950910297274561521079752939021558902162958715516468915828586939845355064652054454890569858791761108231996319558769472339711166083991593838059782810647912303925286338014526756887704507732834317921961600494167147224760330 :=
  replay_one_prime 78702829 722 3 3 3 752 24 34727794950910297274561521079752939021558902162958715516468915828586939845355064652054454890569858791761108231996319558769472339711166083991593838059782810647912303925286338014526756887704507732834317921961600494167147224760330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime78702829.2 (lucasChecks_of_half (78702829) (runP 78702829 722) 3 752 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78702829 722) (runQ 78702829 722 3) 3 752 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain171 : intervalExcluded (runQ 116063459 497 3) 34727794950910297274561521079752939021558902162958715516468915828586939845355064652054454890569858791761108231996319558769472339711166083991593838059782810647912303925286338014526756887704507732834317921961600494167147224760330 :=
  intervalExcluded_join _ 13918159745215301442217679327003049787478530220783017277643711066816225775345764961298032981736593489269890800677258551818553497578782530657980189571328405083888112331409822783488920140992030236399125903875562825351876585717770 _ _ midreplayChain170 rw171 (by decide +kernel)
private theorem smallPrime151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1511 : IsPrimeNat 1511 :=
  primeNatOfCompact 1511 11 11 [2,5,151]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime151 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3023 : IsPrimeNat 3023 :=
  primeNatOfCompact 3023 5 12 [2,1511]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1511 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime461 : IsPrimeNat 461 :=
  primeNatOfCompact 461 2 9 [2,2,5,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97552211 : IsPrimeNat 97552211 :=
  primeNatOfCompact 97552211 6 27 [2,5,7,461,3023]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime461 (PrimeFactors.cons smallPrime3023 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw172 : intervalExcluded (runQ 97552211 723 3) 86090251739640412717584788136472363281915763732693903553366541674164037677435575711156654025101252080635746698293193928785113074961189841894798580028368824162551711629467883077250888987867347030297602388963161293851274782965770 :=
  replay_one_prime 97552211 723 3 3 3 753 24 86090251739640412717584788136472363281915763732693903553366541674164037677435575711156654025101252080635746698293193928785113074961189841894798580028368824162551711629467883077250888987867347030297602388963161293851274782965770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime97552211.2 (lucasChecks_of_half (97552211) (runP 97552211 723) 3 753 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 97552211 723) (runQ 97552211 723 3) 3 753 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain172 : intervalExcluded (runQ 116063459 497 3) 86090251739640412717584788136472363281915763732693903553366541674164037677435575711156654025101252080635746698293193928785113074961189841894798580028368824162551711629467883077250888987867347030297602388963161293851274782965770 :=
  intervalExcluded_join _ 34727794950910297274561521079752939021558902162958715516468915828586939845355064652054454890569858791761108231996319558769472339711166083991593838059782810647912303925286338014526756887704507732834317921961600494167147224760330 _ _ midreplayChain171 rw172 (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6143 : IsPrimeNat 6143 :=
  primeNatOfCompact 6143 5 13 [2,37,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime83 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime122861 : IsPrimeNat 122861 :=
  primeNatOfCompact 122861 2 17 [2,2,5,6143]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime6143 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime119420893 : IsPrimeNat 119420893 :=
  primeNatOfCompact 119420893 2 27 [2,2,3,3,3,3,3,122861]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime122861 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw173 : intervalExcluded (runQ 119420893 724 3) 210778917995875287452429595931420467608812910570224169660263375538466973504578023380637424744163634361657448818499353024355267734892061672730424500211886951795524194966109783240174620910949619540638350740177771384694799870197770 :=
  replay_one_prime 119420893 724 3 3 3 754 24 210778917995875287452429595931420467608812910570224169660263375538466973504578023380637424744163634361657448818499353024355267734892061672730424500211886951795524194966109783240174620910949619540638350740177771384694799870197770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime119420893.2 (lucasChecks_of_half (119420893) (runP 119420893 724) 3 754 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 119420893 724) (runQ 119420893 724 3) 3 754 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain173 : intervalExcluded (runQ 116063459 497 3) 210778917995875287452429595931420467608812910570224169660263375538466973504578023380637424744163634361657448818499353024355267734892061672730424500211886951795524194966109783240174620910949619540638350740177771384694799870197770 :=
  intervalExcluded_join _ 86090251739640412717584788136472363281915763732693903553366541674164037677435575711156654025101252080635746698293193928785113074961189841894798580028368824162551711629467883077250888987867347030297602388963161293851274782965770 _ _ midreplayChain172 rw173 (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73041607 : IsPrimeNat 73041607 :=
  primeNatOfCompact 73041607 3 27 [2,3,3,11,23,43,373]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime373 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw174 : intervalExcluded (runQ 73041607 726 3) 515676294336199625206701267631338604940398238368438919719894608142785134296418322197785949822206595783398780822161297131121566618054552853472240683634749355340245952028041495428577016986518903598780724036026891462508939271208970 :=
  replay_one_prime 73041607 726 3 3 3 756 24 515676294336199625206701267631338604940398238368438919719894608142785134296418322197785949822206595783398780822161297131121566618054552853472240683634749355340245952028041495428577016986518903598780724036026891462508939271208970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73041607.2 (lucasChecks_of_half (73041607) (runP 73041607 726) 3 756 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73041607 726) (runQ 73041607 726 3) 3 756 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain174 : intervalExcluded (runQ 116063459 497 3) 515676294336199625206701267631338604940398238368438919719894608142785134296418322197785949822206595783398780822161297131121566618054552853472240683634749355340245952028041495428577016986518903598780724036026891462508939271208970 :=
  intervalExcluded_join _ 210778917995875287452429595931420467608812910570224169660263375538466973504578023380637424744163634361657448818499353024355267734892061672730424500211886951795524194966109783240174620910949619540638350740177771384694799870197770 _ _ midreplayChain173 rw174 (by decide +kernel)
private theorem smallPrime167 : IsPrimeNat 167 :=
  primeNatOfCompact 167 5 8 [2,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime83 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime91214399 : IsPrimeNat 91214399 :=
  primeNatOfCompact 91214399 19 27 [2,11,11,37,61,167]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime167 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw175 : intervalExcluded (runQ 91214399 729 1) 1287953680055904376727486483136404827871239364529203105579520861995400846287023370443079231366766930202361346459044051395957865357598405186873982582039653042217375502880724849128220851702731920832511827833444224538788800956989435 :=
  replay_one_prime 91214399 729 1 3 2 757 6 1287953680055904376727486483136404827871239364529203105579520861995400846287023370443079231366766930202361346459044051395957865357598405186873982582039653042217375502880724849128220851702731920832511827833444224538788800956989435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91214399.2 (lucasChecks_of_half (91214399) (runP 91214399 729) 3 757 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91214399 729) (runQ 91214399 729 1) 2 757 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain175 : intervalExcluded (runQ 116063459 497 3) 1287953680055904376727486483136404827871239364529203105579520861995400846287023370443079231366766930202361346459044051395957865357598405186873982582039653042217375502880724849128220851702731920832511827833444224538788800956989435 :=
  intervalExcluded_join _ 515676294336199625206701267631338604940398238368438919719894608142785134296418322197785949822206595783398780822161297131121566618054552853472240683634749355340245952028041495428577016986518903598780724036026891462508939271208970 _ _ midreplayChain174 rw175 (by decide +kernel)
private theorem smallPrime113621773 : IsPrimeNat 113621773 :=
  primeNatOfCompact 113621773 6 27 [2,2,3,11,61,103,137]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime103 (PrimeFactors.cons smallPrime137 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw176 : intervalExcluded (runQ 113621773 730 1) 3208694729651764616729798374212670466391825534150619512014793910562426925618006039642457280179399567986180448798305561487323020025064459818564791037925127039681137537157364044751442313532855043833279654057835353137771391494389755 :=
  replay_one_prime 113621773 730 1 3 2 758 6 3208694729651764616729798374212670466391825534150619512014793910562426925618006039642457280179399567986180448798305561487323020025064459818564791037925127039681137537157364044751442313532855043833279654057835353137771391494389755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime113621773.2 (lucasChecks_of_half (113621773) (runP 113621773 730) 3 758 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 113621773 730) (runQ 113621773 730 1) 2 758 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain176 : intervalExcluded (runQ 116063459 497 3) 3208694729651764616729798374212670466391825534150619512014793910562426925618006039642457280179399567986180448798305561487323020025064459818564791037925127039681137537157364044751442313532855043833279654057835353137771391494389755 :=
  intervalExcluded_join _ 1287953680055904376727486483136404827871239364529203105579520861995400846287023370443079231366766930202361346459044051395957865357598405186873982582039653042217375502880724849128220851702731920832511827833444224538788800956989435 _ _ midreplayChain175 rw176 (by decide +kernel)
private theorem smallPrime55501 : IsPrimeNat 55501 :=
  primeNatOfCompact 55501 6 16 [2,2,3,5,5,5,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime211 : IsPrimeNat 211 :=
  primeNatOfCompact 211 2 8 [2,3,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70264267 : IsPrimeNat 70264267 :=
  primeNatOfCompact 70264267 2 27 [2,3,211,55501]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime211 (PrimeFactors.cons smallPrime55501 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw177 : intervalExcluded (runQ 70264267 732 1) 7937090832256046771988154764029073633046361842953348302622145749538074385430078313495432002125829849342894354044060591095693667596173698042976605699964856289474554943779919655244784513375627048952959573985432411617504220319580155 :=
  replay_one_prime 70264267 732 1 3 2 760 6 7937090832256046771988154764029073633046361842953348302622145749538074385430078313495432002125829849342894354044060591095693667596173698042976605699964856289474554943779919655244784513375627048952959573985432411617504220319580155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime70264267.2 (lucasChecks_of_half (70264267) (runP 70264267 732) 3 760 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 70264267 732) (runQ 70264267 732 1) 2 760 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain177 : intervalExcluded (runQ 116063459 497 3) 7937090832256046771988154764029073633046361842953348302622145749538074385430078313495432002125829849342894354044060591095693667596173698042976605699964856289474554943779919655244784513375627048952959573985432411617504220319580155 :=
  intervalExcluded_join _ 3208694729651764616729798374212670466391825534150619512014793910562426925618006039642457280179399567986180448798305561487323020025064459818564791037925127039681137537157364044751442313532855043833279654057835353137771391494389755 _ _ midreplayChain176 rw177 (by decide +kernel)
private theorem smallPrime311 : IsPrimeNat 311 :=
  primeNatOfCompact 311 17 9 [2,5,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime157 : IsPrimeNat 157 :=
  primeNatOfCompact 157 5 8 [2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87400331 : IsPrimeNat 87400331 :=
  primeNatOfCompact 87400331 2 27 [2,5,157,179,311]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime157 (PrimeFactors.cons smallPrime179 (PrimeFactors.cons smallPrime311 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw178 : intervalExcluded (runQ 87400331 733 1) 19745580379177483332267488237096899599098488095517815882359199917075084506018127875878147963140076092510837664939480098634467480391122717965597152345826510310497024559127653577366716214166262672633925582570890035855582589364469755 :=
  replay_one_prime 87400331 733 1 3 2 761 6 19745580379177483332267488237096899599098488095517815882359199917075084506018127875878147963140076092510837664939480098634467480391122717965597152345826510310497024559127653577366716214166262672633925582570890035855582589364469755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87400331.2 (lucasChecks_of_half (87400331) (runP 87400331 733) 3 761 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 87400331 733) (runQ 87400331 733 1) 2 761 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain178 : intervalExcluded (runQ 116063459 497 3) 19745580379177483332267488237096899599098488095517815882359199917075084506018127875878147963140076092510837664939480098634467480391122717965597152345826510310497024559127653577366716214166262672633925582570890035855582589364469755 :=
  intervalExcluded_join _ 7937090832256046771988154764029073633046361842953348302622145749538074385430078313495432002125829849342894354044060591095693667596173698042976605699964856289474554943779919655244784513375627048952959573985432411617504220319580155 _ _ midreplayChain177 rw178 (by decide +kernel)
private theorem smallPrime6679 : IsPrimeNat 6679 :=
  primeNatOfCompact 6679 7 13 [2,3,3,7,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime53 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime673 : IsPrimeNat 673 :=
  primeNatOfCompact 673 5 10 [2,2,2,2,2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2693 : IsPrimeNat 2693 :=
  primeNatOfCompact 2693 2 12 [2,2,673]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime673 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107919283 : IsPrimeNat 107919283 :=
  primeNatOfCompact 107919283 3 27 [2,3,2693,6679]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2693 (PrimeFactors.cons smallPrime6679 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw179 : intervalExcluded (runQ 107919283 734 1) 48762489856925190156608402198349372527152014599402791821239606140722798339376667700882796966752618830910635121728839462573683149337878898601847705771351484586504512529922740899958400429794653990962962608148652190833894315377295355 :=
  replay_one_prime 107919283 734 1 3 2 762 6 48762489856925190156608402198349372527152014599402791821239606140722798339376667700882796966752618830910635121728839462573683149337878898601847705771351484586504512529922740899958400429794653990962962608148652190833894315377295355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime107919283.2 (lucasChecks_of_half (107919283) (runP 107919283 734) 3 762 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 107919283 734) (runQ 107919283 734 1) 2 762 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain179 : intervalExcluded (runQ 116063459 497 3) 48762489856925190156608402198349372527152014599402791821239606140722798339376667700882796966752618830910635121728839462573683149337878898601847705771351484586504512529922740899958400429794653990962962608148652190833894315377295355 :=
  intervalExcluded_join _ 19745580379177483332267488237096899599098488095517815882359199917075084506018127875878147963140076092510837664939480098634467480391122717965597152345826510310497024559127653577366716214166262672633925582570890035855582589364469755 _ _ midreplayChain178 rw179 (by decide +kernel)
private theorem smallPrime5849 : IsPrimeNat 5849 :=
  primeNatOfCompact 5849 3 13 [2,2,2,17,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11699 : IsPrimeNat 11699 :=
  primeNatOfCompact 11699 2 14 [2,5849]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5849 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime313 : IsPrimeNat 313 :=
  primeNatOfCompact 313 10 9 [2,2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime65912167 : IsPrimeNat 65912167 :=
  primeNatOfCompact 65912167 5 26 [2,3,3,313,11699]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime313 (PrimeFactors.cons smallPrime11699 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw180 : intervalExcluded (runQ 65912167 736 1) 119127602980292566995988257605483571137323275977001252493042566524892371082647670941405085543412739688803401120426517117366202425353185987731999757313739116215722499791843880033776294906684915968523151965086703699733049982383554555 :=
  replay_one_prime 65912167 736 1 3 2 763 6 119127602980292566995988257605483571137323275977001252493042566524892371082647670941405085543412739688803401120426517117366202425353185987731999757313739116215722499791843880033776294906684915968523151965086703699733049982383554555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime65912167.2 (lucasChecks_of_half (65912167) (runP 65912167 736) 3 763 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 65912167 736) (runQ 65912167 736 1) 2 763 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain180 : intervalExcluded (runQ 116063459 497 3) 119127602980292566995988257605483571137323275977001252493042566524892371082647670941405085543412739688803401120426517117366202425353185987731999757313739116215722499791843880033776294906684915968523151965086703699733049982383554555 :=
  intervalExcluded_join _ 48762489856925190156608402198349372527152014599402791821239606140722798339376667700882796966752618830910635121728839462573683149337878898601847705771351484586504512529922740899958400429794653990962962608148652190833894315377295355 _ _ midreplayChain179 rw180 (by decide +kernel)
private theorem smallPrime1889 : IsPrimeNat 1889 :=
  primeNatOfCompact 1889 3 11 [2,2,2,2,2,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3779 : IsPrimeNat 3779 :=
  primeNatOfCompact 3779 2 12 [2,1889]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1889 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime181 : IsPrimeNat 181 :=
  primeNatOfCompact 181 2 8 [2,2,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1087 : IsPrimeNat 1087 :=
  primeNatOfCompact 1087 3 11 [2,3,181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime181 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime82155461 : IsPrimeNat 82155461 :=
  primeNatOfCompact 82155461 2 27 [2,2,5,1087,3779]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1087 (PrimeFactors.cons smallPrime3779 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw181 : intervalExcluded (runQ 82155461 735 3) 296970455869578973376153767002236746812256621570969235350532818788242866349030475868512676591668094978781078686627221053181621720135800804147822495776792127815650710390733717014753500030750051144283605145761754348691776382917672970 :=
  replay_one_prime 82155461 735 3 3 3 765 24 296970455869578973376153767002236746812256621570969235350532818788242866349030475868512676591668094978781078686627221053181621720135800804147822495776792127815650710390733717014753500030750051144283605145761754348691776382917672970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime82155461.2 (lucasChecks_of_half (82155461) (runP 82155461 735) 3 765 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 82155461 735) (runQ 82155461 735 3) 3 765 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain181 : intervalExcluded (runQ 116063459 497 3) 296970455869578973376153767002236746812256621570969235350532818788242866349030475868512676591668094978781078686627221053181621720135800804147822495776792127815650710390733717014753500030750051144283605145761754348691776382917672970 :=
  intervalExcluded_join _ 119127602980292566995988257605483571137323275977001252493042566524892371082647670941405085543412739688803401120426517117366202425353185987731999757313739116215722499791843880033776294906684915968523151965086703699733049982383554555 _ _ midreplayChain180 rw181 (by decide +kernel)
private theorem smallPrime8093 : IsPrimeNat 8093 :=
  primeNatOfCompact 8093 2 13 [2,2,7,17,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime16187 : IsPrimeNat 16187 :=
  primeNatOfCompact 16187 2 14 [2,8093]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime8093 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1051 : IsPrimeNat 1051 :=
  primeNatOfCompact 1051 7 11 [2,3,5,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime102075223 : IsPrimeNat 102075223 :=
  primeNatOfCompact 102075223 3 27 [2,3,1051,16187]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1051 (PrimeFactors.cons smallPrime16187 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw182 : intervalExcluded (runQ 102075223 736 3) 737950347751050477909970188081431554006023623434680623958646416618086541093999379008403352308409558725359933775261043374190521469644128887962014021705328016391437427470404220552054544631410888871140390058734588075987616515290562570 :=
  replay_one_prime 102075223 736 3 3 3 766 24 737950347751050477909970188081431554006023623434680623958646416618086541093999379008403352308409558725359933775261043374190521469644128887962014021705328016391437427470404220552054544631410888871140390058734588075987616515290562570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime102075223.2 (lucasChecks_of_half (102075223) (runP 102075223 736) 3 766 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 102075223 736) (runQ 102075223 736 3) 3 766 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain182 : intervalExcluded (runQ 116063459 497 3) 737950347751050477909970188081431554006023623434680623958646416618086541093999379008403352308409558725359933775261043374190521469644128887962014021705328016391437427470404220552054544631410888871140390058734588075987616515290562570 :=
  intervalExcluded_join _ 296970455869578973376153767002236746812256621570969235350532818788242866349030475868512676591668094978781078686627221053181621720135800804147822495776792127815650710390733717014753500030750051144283605145761754348691776382917672970 _ _ midreplayChain181 rw182 (by decide +kernel)
private theorem smallPrime1093 : IsPrimeNat 1093 :=
  primeNatOfCompact 1093 5 11 [2,2,3,7,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime541 : IsPrimeNat 541 :=
  primeNatOfCompact 541 2 10 [2,2,3,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime126540983 : IsPrimeNat 126540983 :=
  primeNatOfCompact 126540983 5 27 [2,107,541,1093]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime107 (PrimeFactors.cons smallPrime541 (PrimeFactors.cons smallPrime1093 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw183 : intervalExcluded (runQ 126540983 737 3) 1829649931984175371477707437396815344525670391739361126779619553871172174448339472569419230396419799694256324058903765709641514396718442234731343588960379612035970861510557826084901812994836299395747884656312776534136039843320299530 :=
  replay_one_prime 126540983 737 3 3 3 767 24 1829649931984175371477707437396815344525670391739361126779619553871172174448339472569419230396419799694256324058903765709641514396718442234731343588960379612035970861510557826084901812994836299395747884656312776534136039843320299530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime126540983.2 (lucasChecks_of_half (126540983) (runP 126540983 737) 3 767 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 126540983 737) (runQ 126540983 737 3) 3 767 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain183 : intervalExcluded (runQ 116063459 497 3) 1829649931984175371477707437396815344525670391739361126779619553871172174448339472569419230396419799694256324058903765709641514396718442234731343588960379612035970861510557826084901812994836299395747884656312776534136039843320299530 :=
  intervalExcluded_join _ 737950347751050477909970188081431554006023623434680623958646416618086541093999379008403352308409558725359933775261043374190521469644128887962014021705328016391437427470404220552054544631410888871140390058734588075987616515290562570 _ _ midreplayChain182 rw183 (by decide +kernel)
private theorem smallPrime11503 : IsPrimeNat 11503 :=
  primeNatOfCompact 11503 3 14 [2,3,3,3,3,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime71 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1150301 : IsPrimeNat 1150301 :=
  primeNatOfCompact 1150301 2 21 [2,2,5,5,11503]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11503 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78220469 : IsPrimeNat 78220469 :=
  primeNatOfCompact 78220469 2 27 [2,2,17,1150301]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime1150301 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw184 : intervalExcluded (runQ 78220469 741 1) 4523943860484165770554682629515120341848285486489908272549781003214550753572032226605750557800772344339091668794873710746320884135428870899480646030025675260369731303816088787866661463548339589458059327501025946390579739572505149435 :=
  replay_one_prime 78220469 741 1 3 2 769 6 4523943860484165770554682629515120341848285486489908272549781003214550753572032226605750557800772344339091668794873710746320884135428870899480646030025675260369731303816088787866661463548339589458059327501025946390579739572505149435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime78220469.2 (lucasChecks_of_half (78220469) (runP 78220469 741) 3 769 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78220469 741) (runQ 78220469 741 1) 2 769 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain184 : intervalExcluded (runQ 116063459 497 3) 4523943860484165770554682629515120341848285486489908272549781003214550753572032226605750557800772344339091668794873710746320884135428870899480646030025675260369731303816088787866661463548339589458059327501025946390579739572505149435 :=
  intervalExcluded_join _ 1829649931984175371477707437396815344525670391739361126779619553871172174448339472569419230396419799694256324058903765709641514396718442234731343588960379612035970861510557826084901812994836299395747884656312776534136039843320299530 _ _ midreplayChain183 rw184 (by decide +kernel)
private theorem smallPrime431 : IsPrimeNat 431 :=
  primeNatOfCompact 431 7 9 [2,5,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime293081 : IsPrimeNat 293081 :=
  primeNatOfCompact 293081 3 19 [2,2,2,5,17,431]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime431 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime96716731 : IsPrimeNat 96716731 :=
  primeNatOfCompact 96716731 12 27 [2,3,5,11,293081]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime293081 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw185 : intervalExcluded (runQ 96716731 740 3) 11187380157834353833653054692607034983008569539721082281183250215408752931897494247546877269475774951430764285373305416034356076044710027919131952067232201260530265116499363683646948233922531596435852609371534928563982954545671045130 :=
  replay_one_prime 96716731 740 3 3 3 770 24 11187380157834353833653054692607034983008569539721082281183250215408752931897494247546877269475774951430764285373305416034356076044710027919131952067232201260530265116499363683646948233922531596435852609371534928563982954545671045130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime96716731.2 (lucasChecks_of_half (96716731) (runP 96716731 740) 3 770 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 96716731 740) (runQ 96716731 740 3) 3 770 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain185 : intervalExcluded (runQ 116063459 497 3) 11187380157834353833653054692607034983008569539721082281183250215408752931897494247546877269475774951430764285373305416034356076044710027919131952067232201260530265116499363683646948233922531596435852609371534928563982954545671045130 :=
  intervalExcluded_join _ 4523943860484165770554682629515120341848285486489908272549781003214550753572032226605750557800772344339091668794873710746320884135428870899480646030025675260369731303816088787866661463548339589458059327501025946390579739572505149435 _ _ midreplayChain184 rw185 (by decide +kernel)
private theorem smallPrime5387 : IsPrimeNat 5387 :=
  primeNatOfCompact 5387 2 13 [2,2693]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2693 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime32323 : IsPrimeNat 32323 :=
  primeNatOfCompact 32323 2 15 [2,3,5387]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5387 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime233 : IsPrimeNat 233 :=
  primeNatOfCompact 233 3 8 [2,2,2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime15062519 : IsPrimeNat 15062519 :=
  primeNatOfCompact 15062519 23 24 [2,233,32323]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime233 (PrimeFactors.cons smallPrime32323 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime120500153 : IsPrimeNat 120500153 :=
  primeNatOfCompact 120500153 3 27 [2,2,2,15062519]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime15062519 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw186 : intervalExcluded (runQ 120500153 741 3) 27876893826947144969391689621447517375848549509960794522887062260076546338871743652006157769001789596072569187525971380233448138768610638936704174819352538671322334243673644186383860723554538821578957090986029971108184297753930629130 :=
  replay_one_prime 120500153 741 3 3 3 771 24 27876893826947144969391689621447517375848549509960794522887062260076546338871743652006157769001789596072569187525971380233448138768610638936704174819352538671322334243673644186383860723554538821578957090986029971108184297753930629130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime120500153.2 (lucasChecks_of_half (120500153) (runP 120500153 741) 3 771 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 120500153 741) (runQ 120500153 741 3) 3 771 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain186 : intervalExcluded (runQ 116063459 497 3) 27876893826947144969391689621447517375848549509960794522887062260076546338871743652006157769001789596072569187525971380233448138768610638936704174819352538671322334243673644186383860723554538821578957090986029971108184297753930629130 :=
  intervalExcluded_join _ 11187380157834353833653054692607034983008569539721082281183250215408752931897494247546877269475774951430764285373305416034356076044710027919131952067232201260530265116499363683646948233922531596435852609371534928563982954545671045130 _ _ midreplayChain185 rw186 (by decide +kernel)
private theorem smallPrime12251 : IsPrimeNat 12251 :=
  primeNatOfCompact 12251 2 14 [2,5,5,5,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74486081 : IsPrimeNat 74486081 :=
  primeNatOfCompact 74486081 3 27 [2,2,2,2,2,2,5,19,12251]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime12251 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw187 : intervalExcluded (runQ 74486081 745 1) 68927400336906958878595014360521156068784825610352546113567908029331869704678437919479371286130950854411568104155475846798316246905278943813493781659595189494165962281669428201710825942184554291205746295598804701812847502871714856955 :=
  replay_one_prime 74486081 745 1 3 2 773 6 68927400336906958878595014360521156068784825610352546113567908029331869704678437919479371286130950854411568104155475846798316246905278943813493781659595189494165962281669428201710825942184554291205746295598804701812847502871714856955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime74486081.2 (lucasChecks_of_half (74486081) (runP 74486081 745) 3 773 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74486081 745) (runQ 74486081 745 1) 2 773 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain187 : intervalExcluded (runQ 116063459 497 3) 68927400336906958878595014360521156068784825610352546113567908029331869704678437919479371286130950854411568104155475846798316246905278943813493781659595189494165962281669428201710825942184554291205746295598804701812847502871714856955 :=
  intervalExcluded_join _ 27876893826947144969391689621447517375848549509960794522887062260076546338871743652006157769001789596072569187525971380233448138768610638936704174819352538671322334243673644186383860723554538821578957090986029971108184297753930629130 _ _ midreplayChain186 rw187 (by decide +kernel)
private theorem smallPrime25841 : IsPrimeNat 25841 :=
  primeNatOfCompact 25841 3 15 [2,2,2,2,5,17,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime51683 : IsPrimeNat 51683 :=
  primeNatOfCompact 51683 2 16 [2,25841]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime25841 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93029401 : IsPrimeNat 93029401 :=
  primeNatOfCompact 93029401 14 27 [2,2,2,3,3,5,5,51683]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime51683 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw188 : intervalExcluded (runQ 93029401 744 3) 172173772058960991039582976785842208476683506128361264268155025011769226221910694355495817872479073386780716472391386221477140897187655875757028544031385578766689375580178535251912778512718093388826568701809556545890307137960484536330 :=
  replay_one_prime 93029401 744 3 3 3 774 24 172173772058960991039582976785842208476683506128361264268155025011769226221910694355495817872479073386780716472391386221477140897187655875757028544031385578766689375580178535251912778512718093388826568701809556545890307137960484536330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93029401.2 (lucasChecks_of_half (93029401) (runP 93029401 744) 3 774 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93029401 744) (runQ 93029401 744 3) 3 774 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain188 : intervalExcluded (runQ 116063459 497 3) 172173772058960991039582976785842208476683506128361264268155025011769226221910694355495817872479073386780716472391386221477140897187655875757028544031385578766689375580178535251912778512718093388826568701809556545890307137960484536330 :=
  intervalExcluded_join _ 68927400336906958878595014360521156068784825610352546113567908029331869704678437919479371286130950854411568104155475846798316246905278943813493781659595189494165962281669428201710825942184554291205746295598804701812847502871714856955 _ _ midreplayChain187 rw188 (by decide +kernel)
private theorem smallPrime283 : IsPrimeNat 283 :=
  primeNatOfCompact 283 3 9 [2,3,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime28867 : IsPrimeNat 28867 :=
  primeNatOfCompact 28867 3 15 [2,3,17,283]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime283 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime115469 : IsPrimeNat 115469 :=
  primeNatOfCompact 115469 2 17 [2,2,28867]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime28867 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5773451 : IsPrimeNat 5773451 :=
  primeNatOfCompact 5773451 2 23 [2,5,5,115469]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime115469 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime115469021 : IsPrimeNat 115469021 :=
  primeNatOfCompact 115469021 3 27 [2,2,5,5773451]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5773451 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw189 : intervalExcluded (runQ 115469021 747 1) 427407608515621419781697155670752442516114787829051495652780613181407155997307918314110784381584085378744375076554709748735340847294508050386387414197356512135513150500550303892687794738211724970568739377074789996725773577959705149435 :=
  replay_one_prime 115469021 747 1 3 2 775 6 427407608515621419781697155670752442516114787829051495652780613181407155997307918314110784381584085378744375076554709748735340847294508050386387414197356512135513150500550303892687794738211724970568739377074789996725773577959705149435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime115469021.2 (lucasChecks_of_half (115469021) (runP 115469021 747) 3 775 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 115469021 747) (runQ 115469021 747 1) 2 775 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain189 : intervalExcluded (runQ 116063459 497 3) 427407608515621419781697155670752442516114787829051495652780613181407155997307918314110784381584085378744375076554709748735340847294508050386387414197356512135513150500550303892687794738211724970568739377074789996725773577959705149435 :=
  intervalExcluded_join _ 172173772058960991039582976785842208476683506128361264268155025011769226221910694355495817872479073386780716472391386221477140897187655875757028544031385578766689375580178535251912778512718093388826568701809556545890307137960484536330 _ _ midreplayChain188 rw189 (by decide +kernel)
private theorem smallPrime92951 : IsPrimeNat 92951 :=
  primeNatOfCompact 92951 11 17 [2,5,5,11,13,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime72129977 : IsPrimeNat 72129977 :=
  primeNatOfCompact 72129977 3 27 [2,2,2,97,92951]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime97 (PrimeFactors.cons smallPrime92951 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw190 : intervalExcluded (runQ 72129977 747 3) 1067954008958187223205474682581635233622745680868615463995340035482618147068943529361513843713825868565556403674757559550728533998829465364591078166295176216351043088130182792737892221417480719551868335254609941821318814974119897989130 :=
  replay_one_prime 72129977 747 3 3 3 777 24 1067954008958187223205474682581635233622745680868615463995340035482618147068943529361513843713825868565556403674757559550728533998829465364591078166295176216351043088130182792737892221417480719551868335254609941821318814974119897989130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72129977.2 (lucasChecks_of_half (72129977) (runP 72129977 747) 3 777 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72129977 747) (runQ 72129977 747 3) 3 777 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain190 : intervalExcluded (runQ 116063459 497 3) 1067954008958187223205474682581635233622745680868615463995340035482618147068943529361513843713825868565556403674757559550728533998829465364591078166295176216351043088130182792737892221417480719551868335254609941821318814974119897989130 :=
  intervalExcluded_join _ 427407608515621419781697155670752442516114787829051495652780613181407155997307918314110784381584085378744375076554709748735340847294508050386387414197356512135513150500550303892687794738211724970568739377074789996725773577959705149435 _ _ midreplayChain189 rw190 (by decide +kernel)
private theorem smallPrime9769 : IsPrimeNat 9769 :=
  primeNatOfCompact 9769 13 14 [2,2,2,3,11,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime37 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4923577 : IsPrimeNat 4923577 :=
  primeNatOfCompact 4923577 10 23 [2,2,2,3,3,7,9769]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime9769 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime88624387 : IsPrimeNat 88624387 :=
  primeNatOfCompact 88624387 2 27 [2,3,3,4923577]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime4923577 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw191 : intervalExcluded (runQ 88624387 750 1) 2624339375239558201656361786662347058211806312481665508788602039931477655651019187966208994941218989335460500413023453169805162396070640240870056236313344539984826849345159952133181736497503662162633045526974035164881405927740607037435 :=
  replay_one_prime 88624387 750 1 3 2 778 6 2624339375239558201656361786662347058211806312481665508788602039931477655651019187966208994941218989335460500413023453169805162396070640240870056236313344539984826849345159952133181736497503662162633045526974035164881405927740607037435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime88624387.2 (lucasChecks_of_half (88624387) (runP 88624387 750) 3 778 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 88624387 750) (runQ 88624387 750 1) 2 778 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain191 : intervalExcluded (runQ 116063459 497 3) 2624339375239558201656361786662347058211806312481665508788602039931477655651019187966208994941218989335460500413023453169805162396070640240870056236313344539984826849345159952133181736497503662162633045526974035164881405927740607037435 :=
  intervalExcluded_join _ 1067954008958187223205474682581635233622745680868615463995340035482618147068943529361513843713825868565556403674757559550728533998829465364591078166295176216351043088130182792737892221417480719551868335254609941821318814974119897989130 _ _ midreplayChain190 rw191 (by decide +kernel)
#print axioms midreplayChain191
end Erdos287
