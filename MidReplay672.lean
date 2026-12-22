module

public import CompactPrime
public import MidReplay624

@[expose] public section

namespace Erdos287
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime34651 : IsPrimeNat 34651 :=
  primeNatOfCompact 34651 2 16 [2,3,3,5,5,7,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73737329 : IsPrimeNat 73737329 :=
  primeNatOfCompact 73737329 3 27 [2,2,2,2,7,19,34651]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime34651 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw624 : intervalExcluded (runQ 73737329 1311 1) 16480930267679260930868430294410869013384971962179879964500045059148665258717639756218119337323438928672108254682664603454463675696360722175463832286679370328465787283037594612448896924821904159048378761443376334749237654988117335273366722213224679983237304213868331283505169477206494083651661665967454724604686678905386251909581090306276917549616973982604978390604196020446639720361116802385179532328955 :=
  replay_one_prime 73737329 1311 1 3 2 1339 6 16480930267679260930868430294410869013384971962179879964500045059148665258717639756218119337323438928672108254682664603454463675696360722175463832286679370328465787283037594612448896924821904159048378761443376334749237654988117335273366722213224679983237304213868331283505169477206494083651661665967454724604686678905386251909581090306276917549616973982604978390604196020446639720361116802385179532328955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73737329.2 (lucasChecks_of_half (73737329) (runP 73737329 1311) 3 1339 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73737329 1311) (runQ 73737329 1311 1) 2 1339 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain624 : intervalExcluded (runQ 116063459 497 3) 16480930267679260930868430294410869013384971962179879964500045059148665258717639756218119337323438928672108254682664603454463675696360722175463832286679370328465787283037594612448896924821904159048378761443376334749237654988117335273366722213224679983237304213868331283505169477206494083651661665967454724604686678905386251909581090306276917549616973982604978390604196020446639720361116802385179532328955 :=
  intervalExcluded_join _ 6608368877612818121341078196470640648159856188016578644516137608082372010392518521056442863380658048029390141869292599076433318696037355207059878448128279655815199150824219161265734146163788663659627921066373049268549660737097249761822389770529843671069991007430233946115225071239587070507335364546447451677086938621610088519707868153029177731570308475689003404903499227644584597311847177578029944668230 _ _ midreplayChain623 rw624 (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime173 : IsPrimeNat 173 :=
  primeNatOfCompact 173 2 8 [2,2,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime347 : IsPrimeNat 347 :=
  primeNatOfCompact 347 2 9 [2,173]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime173 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2083 : IsPrimeNat 2083 :=
  primeNatOfCompact 2083 2 12 [2,3,347]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime347 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1217 : IsPrimeNat 1217 :=
  primeNatOfCompact 1217 3 11 [2,2,2,2,2,2,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime91260397 : IsPrimeNat 91260397 :=
  primeNatOfCompact 91260397 2 27 [2,2,3,3,1217,2083]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1217 (PrimeFactors.cons smallPrime2083 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw625 : intervalExcluded (runQ 91260397 1310 3) 40794974799201788858330968387389317757265410443668357745169207813746431567399993971993446882718357049137792396828398292786057560238698935268987923162331446746214746898889224757711185214515327178469027213494289095544003874660678807599053407420483129934586855668921688732723186055251529413336950497511818125306637412307599988809206213722324633904607861334147360344526718582165634401976358616109949711810570 :=
  replay_one_prime 91260397 1310 3 3 3 1340 24 40794974799201788858330968387389317757265410443668357745169207813746431567399993971993446882718357049137792396828398292786057560238698935268987923162331446746214746898889224757711185214515327178469027213494289095544003874660678807599053407420483129934586855668921688732723186055251529413336950497511818125306637412307599988809206213722324633904607861334147360344526718582165634401976358616109949711810570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91260397.2 (lucasChecks_of_half (91260397) (runP 91260397 1310) 3 1340 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91260397 1310) (runQ 91260397 1310 3) 3 1340 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain625 : intervalExcluded (runQ 116063459 497 3) 40794974799201788858330968387389317757265410443668357745169207813746431567399993971993446882718357049137792396828398292786057560238698935268987923162331446746214746898889224757711185214515327178469027213494289095544003874660678807599053407420483129934586855668921688732723186055251529413336950497511818125306637412307599988809206213722324633904607861334147360344526718582165634401976358616109949711810570 :=
  intervalExcluded_join _ 16480930267679260930868430294410869013384971962179879964500045059148665258717639756218119337323438928672108254682664603454463675696360722175463832286679370328465787283037594612448896924821904159048378761443376334749237654988117335273366722213224679983237304213868331283505169477206494083651661665967454724604686678905386251909581090306276917549616973982604978390604196020446639720361116802385179532328955 _ _ midreplayChain624 rw625 (by decide +kernel)
private theorem smallPrime199 : IsPrimeNat 199 :=
  primeNatOfCompact 199 3 8 [2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime797 : IsPrimeNat 797 :=
  primeNatOfCompact 797 2 10 [2,2,199]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime199 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime233 : IsPrimeNat 233 :=
  primeNatOfCompact 233 3 8 [2,2,2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113277611 : IsPrimeNat 113277611 :=
  primeNatOfCompact 113277611 2 27 [2,5,61,233,797]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime233 (PrimeFactors.cons smallPrime797 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw626 : intervalExcluded (runQ 113277611 1309 5) 101274100003285835997363665780239471070083194750800868018711657629622819364462260635614341465767076870624148885231891672864038374330727602149585089437655448235337609186070710040754630709722176327160664011545337259196352264308145207020070619548192441564605187553090654333412554421550615346085800840498210883330576098840046112793780958389220066512828788674927322566526279885831096512878320757517660517826630 :=
  replay_one_prime 113277611 1309 5 3 3 1341 96 101274100003285835997363665780239471070083194750800868018711657629622819364462260635614341465767076870624148885231891672864038374330727602149585089437655448235337609186070710040754630709722176327160664011545337259196352264308145207020070619548192441564605187553090654333412554421550615346085800840498210883330576098840046112793780958389220066512828788674927322566526279885831096512878320757517660517826630
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime113277611.2 (lucasChecks_of_half (113277611) (runP 113277611 1309) 3 1341 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 113277611 1309) (runQ 113277611 1309 5) 3 1341 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain626 : intervalExcluded (runQ 116063459 497 3) 101274100003285835997363665780239471070083194750800868018711657629622819364462260635614341465767076870624148885231891672864038374330727602149585089437655448235337609186070710040754630709722176327160664011545337259196352264308145207020070619548192441564605187553090654333412554421550615346085800840498210883330576098840046112793780958389220066512828788674927322566526279885831096512878320757517660517826630 :=
  intervalExcluded_join _ 40794974799201788858330968387389317757265410443668357745169207813746431567399993971993446882718357049137792396828398292786057560238698935268987923162331446746214746898889224757711185214515327178469027213494289095544003874660678807599053407420483129934586855668921688732723186055251529413336950497511818125306637412307599988809206213722324633904607861334147360344526718582165634401976358616109949711810570 _ _ midreplayChain625 rw626 (by decide +kernel)
private theorem smallPrime487 : IsPrimeNat 487 :=
  primeNatOfCompact 487 3 9 [2,3,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4871 : IsPrimeNat 4871 :=
  primeNatOfCompact 4871 11 13 [2,5,487]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime487 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1451 : IsPrimeNat 1451 :=
  primeNatOfCompact 1451 2 11 [2,5,5,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70678211 : IsPrimeNat 70678211 :=
  primeNatOfCompact 70678211 2 27 [2,5,1451,4871]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1451 (PrimeFactors.cons smallPrime4871 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw627 : intervalExcluded (runQ 70678211 1315 1) 252755055325710815350195357271411557816830576561195174527812190040139228482011314971709441885865150737163526395549935232438031502378493813689359268486991065363367142278049769435207258688703232974440693030085452027113865449266893736323702394582734272300581465390258449892803508063224862276111746597788327083788334493225625473678771352789758816026858028735825783402935852763202294218531080138175337977610235 :=
  replay_one_prime 70678211 1315 1 3 2 1343 6 252755055325710815350195357271411557816830576561195174527812190040139228482011314971709441885865150737163526395549935232438031502378493813689359268486991065363367142278049769435207258688703232974440693030085452027113865449266893736323702394582734272300581465390258449892803508063224862276111746597788327083788334493225625473678771352789758816026858028735825783402935852763202294218531080138175337977610235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime70678211.2 (lucasChecks_of_half (70678211) (runP 70678211 1315) 3 1343 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 70678211 1315) (runQ 70678211 1315 1) 2 1343 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain627 : intervalExcluded (runQ 116063459 497 3) 252755055325710815350195357271411557816830576561195174527812190040139228482011314971709441885865150737163526395549935232438031502378493813689359268486991065363367142278049769435207258688703232974440693030085452027113865449266893736323702394582734272300581465390258449892803508063224862276111746597788327083788334493225625473678771352789758816026858028735825783402935852763202294218531080138175337977610235 :=
  intervalExcluded_join _ 101274100003285835997363665780239471070083194750800868018711657629622819364462260635614341465767076870624148885231891672864038374330727602149585089437655448235337609186070710040754630709722176327160664011545337259196352264308145207020070619548192441564605187553090654333412554421550615346085800840498210883330576098840046112793780958389220066512828788674927322566526279885831096512878320757517660517826630 _ _ midreplayChain626 rw627 (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13807 : IsPrimeNat 13807 :=
  primeNatOfCompact 13807 5 14 [2,3,3,13,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime59 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime55229 : IsPrimeNat 55229 :=
  primeNatOfCompact 55229 2 16 [2,2,13807]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13807 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87482737 : IsPrimeNat 87482737 :=
  primeNatOfCompact 87482737 7 27 [2,2,2,2,3,3,11,55229]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime55229 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw628 : intervalExcluded (runQ 87482737 1316 1) 625700727781001944074014644733889343386183996730234212037022074785552214067068140666271803198808328620673007856818926961985785936780223505066171428237192571060782994135270595697756841987831010644927695480257662073934473529659728018349355318332875377520751148718537381598405412060372608988710970916481205217291983526263438529148406904052528629959493622843246258376800234379275660582760789178829575982940155 :=
  replay_one_prime 87482737 1316 1 3 2 1344 6 625700727781001944074014644733889343386183996730234212037022074785552214067068140666271803198808328620673007856818926961985785936780223505066171428237192571060782994135270595697756841987831010644927695480257662073934473529659728018349355318332875377520751148718537381598405412060372608988710970916481205217291983526263438529148406904052528629959493622843246258376800234379275660582760789178829575982940155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87482737.2 (lucasChecks_of_half (87482737) (runP 87482737 1316) 3 1344 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 87482737 1316) (runQ 87482737 1316 1) 2 1344 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain628 : intervalExcluded (runQ 116063459 497 3) 625700727781001944074014644733889343386183996730234212037022074785552214067068140666271803198808328620673007856818926961985785936780223505066171428237192571060782994135270595697756841987831010644927695480257662073934473529659728018349355318332875377520751148718537381598405412060372608988710970916481205217291983526263438529148406904052528629959493622843246258376800234379275660582760789178829575982940155 :=
  intervalExcluded_join _ 252755055325710815350195357271411557816830576561195174527812190040139228482011314971709441885865150737163526395549935232438031502378493813689359268486991065363367142278049769435207258688703232974440693030085452027113865449266893736323702394582734272300581465390258449892803508063224862276111746597788327083788334493225625473678771352789758816026858028735825783402935852763202294218531080138175337977610235 _ _ midreplayChain627 rw628 (by decide +kernel)
private theorem smallPrime165001 : IsPrimeNat 165001 :=
  primeNatOfCompact 165001 13 18 [2,2,2,3,5,5,5,5,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime105600641 : IsPrimeNat 105600641 :=
  primeNatOfCompact 105600641 3 27 [2,2,2,2,2,2,2,5,165001]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime165001 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw629 : intervalExcluded (runQ 105600641 1313 5) 1510569975144703415405535332697375233805273847311261806343334841672917740204027056104485379738862306936778063564200441239461486620218045492981191254629654203536332754257192835979399336261065287058455613737096770535857143946687442817966513406015422019530740381526103283194105280255337192023387203637965116143967414840595566724030798286449874584846935701329487380017425021336535158319017222493856516024565830 :=
  replay_one_prime 105600641 1313 5 3 3 1345 96 1510569975144703415405535332697375233805273847311261806343334841672917740204027056104485379738862306936778063564200441239461486620218045492981191254629654203536332754257192835979399336261065287058455613737096770535857143946687442817966513406015422019530740381526103283194105280255337192023387203637965116143967414840595566724030798286449874584846935701329487380017425021336535158319017222493856516024565830
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime105600641.2 (lucasChecks_of_half (105600641) (runP 105600641 1313) 3 1345 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 105600641 1313) (runQ 105600641 1313 5) 3 1345 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain629 : intervalExcluded (runQ 116063459 497 3) 1510569975144703415405535332697375233805273847311261806343334841672917740204027056104485379738862306936778063564200441239461486620218045492981191254629654203536332754257192835979399336261065287058455613737096770535857143946687442817966513406015422019530740381526103283194105280255337192023387203637965116143967414840595566724030798286449874584846935701329487380017425021336535158319017222493856516024565830 :=
  intervalExcluded_join _ 625700727781001944074014644733889343386183996730234212037022074785552214067068140666271803198808328620673007856818926961985785936780223505066171428237192571060782994135270595697756841987831010644927695480257662073934473529659728018349355318332875377520751148718537381598405412060372608988710970916481205217291983526263438529148406904052528629959493622843246258376800234379275660582760789178829575982940155 _ _ midreplayChain628 rw629 (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime89 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime359 : IsPrimeNat 359 :=
  primeNatOfCompact 359 7 9 [2,179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime179 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime719 : IsPrimeNat 719 :=
  primeNatOfCompact 719 11 10 [2,359]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime359 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime131891923 : IsPrimeNat 131891923 :=
  primeNatOfCompact 131891923 3 27 [2,3,3,3,43,79,719]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime79 (PrimeFactors.cons smallPrime719 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw630 : intervalExcluded (runQ 131891923 1314 5) 3773310028447595061899366309223475199154372088773413774923506960552287893334350892314175737989010644246144267773878951218129044401905263044203913826695194884838631373968034904620447651343243849034717967401938582987653250483894625473232542266948053427297906393072584412003410617125522055673597649116615020833939960509612583895342686361628785986332961943018882757628904157360023073871391158408472001312194630 :=
  replay_one_prime 131891923 1314 5 3 3 1346 96 3773310028447595061899366309223475199154372088773413774923506960552287893334350892314175737989010644246144267773878951218129044401905263044203913826695194884838631373968034904620447651343243849034717967401938582987653250483894625473232542266948053427297906393072584412003410617125522055673597649116615020833939960509612583895342686361628785986332961943018882757628904157360023073871391158408472001312194630
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime131891923.2 (lucasChecks_of_half (131891923) (runP 131891923 1314) 3 1346 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 131891923 1314) (runQ 131891923 1314 5) 3 1346 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain630 : intervalExcluded (runQ 116063459 497 3) 3773310028447595061899366309223475199154372088773413774923506960552287893334350892314175737989010644246144267773878951218129044401905263044203913826695194884838631373968034904620447651343243849034717967401938582987653250483894625473232542266948053427297906393072584412003410617125522055673597649116615020833939960509612583895342686361628785986332961943018882757628904157360023073871391158408472001312194630 :=
  intervalExcluded_join _ 1510569975144703415405535332697375233805273847311261806343334841672917740204027056104485379738862306936778063564200441239461486620218045492981191254629654203536332754257192835979399336261065287058455613737096770535857143946687442817966513406015422019530740381526103283194105280255337192023387203637965116143967414840595566724030798286449874584846935701329487380017425021336535158319017222493856516024565830 _ _ midreplayChain629 rw630 (by decide +kernel)
private theorem smallPrime181 : IsPrimeNat 181 :=
  primeNatOfCompact 181 2 8 [2,2,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1811 : IsPrimeNat 1811 :=
  primeNatOfCompact 1811 6 11 [2,5,181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime181 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3623 : IsPrimeNat 3623 :=
  primeNatOfCompact 3623 5 12 [2,1811]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1811 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime21739 : IsPrimeNat 21739 :=
  primeNatOfCompact 21739 2 15 [2,3,3623]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3623 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime607 : IsPrimeNat 607 :=
  primeNatOfCompact 607 3 10 [2,3,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime101 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79173439 : IsPrimeNat 79173439 :=
  primeNatOfCompact 79173439 3 27 [2,3,607,21739]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime607 (PrimeFactors.cons smallPrime21739 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw631 : intervalExcluded (runQ 79173439 1318 3) 9060325289680822451272947248542579852998626160111547098472921894007473735396085990109704037811410693058825267709376591245925365454942614716724780028238987274691063710712426248295366207567315094607437086933712320864997999319135004569849901058372874711817242262504347124155673984279988875983806449857516240429057193838025117722191269066523463394585204314139145271520040781863198336345405524958264353431224330 :=
  replay_one_prime 79173439 1318 3 3 3 1348 24 9060325289680822451272947248542579852998626160111547098472921894007473735396085990109704037811410693058825267709376591245925365454942614716724780028238987274691063710712426248295366207567315094607437086933712320864997999319135004569849901058372874711817242262504347124155673984279988875983806449857516240429057193838025117722191269066523463394585204314139145271520040781863198336345405524958264353431224330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime79173439.2 (lucasChecks_of_half (79173439) (runP 79173439 1318) 3 1348 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 79173439 1318) (runQ 79173439 1318 3) 3 1348 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain631 : intervalExcluded (runQ 116063459 497 3) 9060325289680822451272947248542579852998626160111547098472921894007473735396085990109704037811410693058825267709376591245925365454942614716724780028238987274691063710712426248295366207567315094607437086933712320864997999319135004569849901058372874711817242262504347124155673984279988875983806449857516240429057193838025117722191269066523463394585204314139145271520040781863198336345405524958264353431224330 :=
  intervalExcluded_join _ 3773310028447595061899366309223475199154372088773413774923506960552287893334350892314175737989010644246144267773878951218129044401905263044203913826695194884838631373968034904620447651343243849034717967401938582987653250483894625473232542266948053427297906393072584412003410617125522055673597649116615020833939960509612583895342686361628785986332961943018882757628904157360023073871391158408472001312194630 _ _ midreplayChain630 rw631 (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime857 : IsPrimeNat 857 :=
  primeNatOfCompact 857 3 10 [2,2,2,107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime107 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime51421 : IsPrimeNat 51421 :=
  primeNatOfCompact 51421 2 16 [2,2,3,5,857]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime857 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2468209 : IsPrimeNat 2468209 :=
  primeNatOfCompact 2468209 19 22 [2,2,2,2,3,51421]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime51421 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime98728361 : IsPrimeNat 98728361 :=
  primeNatOfCompact 98728361 3 27 [2,2,2,5,2468209]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime2468209 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw632 : intervalExcluded (runQ 98728361 1321 1) 22596241296959143425516237724322384116677697833475103240280801279236426843760146773934962957670756346041047813177168549808153698103034369898640295775798470240255838868012692636165028768496637274052279123648523921880098065237694549024421959175104652133553619165563490224112993280948755221409884022738010962197631797271999751066617109393160539836873664077799801991626853673654673455963144846075816739979919355 :=
  replay_one_prime 98728361 1321 1 3 2 1349 6 22596241296959143425516237724322384116677697833475103240280801279236426843760146773934962957670756346041047813177168549808153698103034369898640295775798470240255838868012692636165028768496637274052279123648523921880098065237694549024421959175104652133553619165563490224112993280948755221409884022738010962197631797271999751066617109393160539836873664077799801991626853673654673455963144846075816739979919355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime98728361.2 (lucasChecks_of_half (98728361) (runP 98728361 1321) 3 1349 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 98728361 1321) (runQ 98728361 1321 1) 2 1349 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain632 : intervalExcluded (runQ 116063459 497 3) 22596241296959143425516237724322384116677697833475103240280801279236426843760146773934962957670756346041047813177168549808153698103034369898640295775798470240255838868012692636165028768496637274052279123648523921880098065237694549024421959175104652133553619165563490224112993280948755221409884022738010962197631797271999751066617109393160539836873664077799801991626853673654673455963144846075816739979919355 :=
  intervalExcluded_join _ 9060325289680822451272947248542579852998626160111547098472921894007473735396085990109704037811410693058825267709376591245925365454942614716724780028238987274691063710712426248295366207567315094607437086933712320864997999319135004569849901058372874711817242262504347124155673984279988875983806449857516240429057193838025117722191269066523463394585204314139145271520040781863198336345405524958264353431224330 _ _ midreplayChain631 rw632 (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime973897 : IsPrimeNat 973897 :=
  primeNatOfCompact 973897 13 20 [2,2,2,3,7,11,17,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime31 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime122711023 : IsPrimeNat 122711023 :=
  primeNatOfCompact 122711023 5 27 [2,3,3,7,973897]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime973897 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw633 : intervalExcluded (runQ 122711023 1318 5) 56170442969365272435725370428519353962666749069816191188375383487523116014505067642310177518350258208103727704886810244735755190658062417027718246100951861745519096973908024065514011257751002915137759184404040960304788548563836409120788920906756023132349927963631488967013332128492402781725473407616613551530258382808070696304376543695233410116370116601959294991030361550628256221374584641573073571503145030 :=
  replay_one_prime 122711023 1318 5 3 3 1350 96 56170442969365272435725370428519353962666749069816191188375383487523116014505067642310177518350258208103727704886810244735755190658062417027718246100951861745519096973908024065514011257751002915137759184404040960304788548563836409120788920906756023132349927963631488967013332128492402781725473407616613551530258382808070696304376543695233410116370116601959294991030361550628256221374584641573073571503145030
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime122711023.2 (lucasChecks_of_half (122711023) (runP 122711023 1318) 3 1350 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 122711023 1318) (runQ 122711023 1318 5) 3 1350 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain633 : intervalExcluded (runQ 116063459 497 3) 56170442969365272435725370428519353962666749069816191188375383487523116014505067642310177518350258208103727704886810244735755190658062417027718246100951861745519096973908024065514011257751002915137759184404040960304788548563836409120788920906756023132349927963631488967013332128492402781725473407616613551530258382808070696304376543695233410116370116601959294991030361550628256221374584641573073571503145030 :=
  intervalExcluded_join _ 22596241296959143425516237724322384116677697833475103240280801279236426843760146773934962957670756346041047813177168549808153698103034369898640295775798470240255838868012692636165028768496637274052279123648523921880098065237694549024421959175104652133553619165563490224112993280948755221409884022738010962197631797271999751066617109393160539836873664077799801991626853673654673455963144846075816739979919355 _ _ midreplayChain632 rw633 (by decide +kernel)
private theorem smallPrime127 : IsPrimeNat 127 :=
  primeNatOfCompact 127 3 7 [2,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime185167 : IsPrimeNat 185167 :=
  primeNatOfCompact 185167 5 18 [2,3,3,3,3,3,3,127]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime127 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73326133 : IsPrimeNat 73326133 :=
  primeNatOfCompact 73326133 5 27 [2,2,3,3,11,185167]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime185167 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw634 : intervalExcluded (runQ 73326133 1324 1) 134258887951430178923803201070726209877349945227690533413033038557004739352683206597145963128810717320863851505314726223128513400646442082494118977400265912246515798625480525979971044747930992984673562481101057504597827226943379895885421197387793686660203865154042818891119576256063223133992519403081140258739757379486584684429444384147200744834031760852674998075715695014602029656181425078584652396641648635 :=
  replay_one_prime 73326133 1324 1 3 2 1352 6 134258887951430178923803201070726209877349945227690533413033038557004739352683206597145963128810717320863851505314726223128513400646442082494118977400265912246515798625480525979971044747930992984673562481101057504597827226943379895885421197387793686660203865154042818891119576256063223133992519403081140258739757379486584684429444384147200744834031760852674998075715695014602029656181425078584652396641648635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73326133.2 (lucasChecks_of_half (73326133) (runP 73326133 1324) 3 1352 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73326133 1324) (runQ 73326133 1324 1) 2 1352 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain634 : intervalExcluded (runQ 116063459 497 3) 134258887951430178923803201070726209877349945227690533413033038557004739352683206597145963128810717320863851505314726223128513400646442082494118977400265912246515798625480525979971044747930992984673562481101057504597827226943379895885421197387793686660203865154042818891119576256063223133992519403081140258739757379486584684429444384147200744834031760852674998075715695014602029656181425078584652396641648635 :=
  intervalExcluded_join _ 56170442969365272435725370428519353962666749069816191188375383487523116014505067642310177518350258208103727704886810244735755190658062417027718246100951861745519096973908024065514011257751002915137759184404040960304788548563836409120788920906756023132349927963631488967013332128492402781725473407616613551530258382808070696304376543695233410116370116601959294991030361550628256221374584641573073571503145030 _ _ midreplayChain633 rw634 (by decide +kernel)
private theorem smallPrime251 : IsPrimeNat 251 :=
  primeNatOfCompact 251 6 8 [2,5,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime16567 : IsPrimeNat 16567 :=
  primeNatOfCompact 16567 3 15 [2,3,11,251]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime251 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime90025079 : IsPrimeNat 90025079 :=
  primeNatOfCompact 90025079 7 27 [2,11,13,19,16567]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime16567 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw635 : intervalExcluded (runQ 90025079 1321 5) 329668741546200179971293949371229262330771189850377443415990283456087822430230011880795254952344807351491904803168255118554146201757417087451143181813723993081693050580124708453081678837339553416615690113443148811214748208089159799388215883227081408405543467472859967674982458188504660177083227467386354472098701796509922748986389357501181595995047254415316680155249791373273533280640222252881235130596720710 :=
  replay_one_prime 90025079 1321 5 3 3 1353 96 329668741546200179971293949371229262330771189850377443415990283456087822430230011880795254952344807351491904803168255118554146201757417087451143181813723993081693050580124708453081678837339553416615690113443148811214748208089159799388215883227081408405543467472859967674982458188504660177083227467386354472098701796509922748986389357501181595995047254415316680155249791373273533280640222252881235130596720710
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime90025079.2 (lucasChecks_of_half (90025079) (runP 90025079 1321) 3 1353 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 90025079 1321) (runQ 90025079 1321 5) 3 1353 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain635 : intervalExcluded (runQ 116063459 497 3) 329668741546200179971293949371229262330771189850377443415990283456087822430230011880795254952344807351491904803168255118554146201757417087451143181813723993081693050580124708453081678837339553416615690113443148811214748208089159799388215883227081408405543467472859967674982458188504660177083227467386354472098701796509922748986389357501181595995047254415316680155249791373273533280640222252881235130596720710 :=
  intervalExcluded_join _ 134258887951430178923803201070726209877349945227690533413033038557004739352683206597145963128810717320863851505314726223128513400646442082494118977400265912246515798625480525979971044747930992984673562481101057504597827226943379895885421197387793686660203865154042818891119576256063223133992519403081140258739757379486584684429444384147200744834031760852674998075715695014602029656181425078584652396641648635 _ _ midreplayChain634 rw635 (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime593 : IsPrimeNat 593 :=
  primeNatOfCompact 593 3 10 [2,2,2,2,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3559 : IsPrimeNat 3559 :=
  primeNatOfCompact 3559 3 12 [2,3,593]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime593 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime439 : IsPrimeNat 439 :=
  primeNatOfCompact 439 15 9 [2,3,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime73 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime112492873 : IsPrimeNat 112492873 :=
  primeNatOfCompact 112492873 5 27 [2,2,2,3,3,439,3559]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime439 (PrimeFactors.cons smallPrime3559 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw636 : intervalExcluded (runQ 112492873 1322 5) 823890060120392018274994546625971264324225196223319031894649737015164151880175880485365455871618740053554303630233893395041875215632512740736863861160003265552075215927165032583299232785469169993665096761290611740314754867353161133894346197651143389419873406218373155561372113791252875150685088938801260381294001522834822128654544734627381301786098058740740645292544204581706730267914208230467482680672911430 :=
  replay_one_prime 112492873 1322 5 3 3 1354 96 823890060120392018274994546625971264324225196223319031894649737015164151880175880485365455871618740053554303630233893395041875215632512740736863861160003265552075215927165032583299232785469169993665096761290611740314754867353161133894346197651143389419873406218373155561372113791252875150685088938801260381294001522834822128654544734627381301786098058740740645292544204581706730267914208230467482680672911430
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime112492873.2 (lucasChecks_of_half (112492873) (runP 112492873 1322) 3 1354 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 112492873 1322) (runQ 112492873 1322 5) 3 1354 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain636 : intervalExcluded (runQ 116063459 497 3) 823890060120392018274994546625971264324225196223319031894649737015164151880175880485365455871618740053554303630233893395041875215632512740736863861160003265552075215927165032583299232785469169993665096761290611740314754867353161133894346197651143389419873406218373155561372113791252875150685088938801260381294001522834822128654544734627381301786098058740740645292544204581706730267914208230467482680672911430 :=
  intervalExcluded_join _ 329668741546200179971293949371229262330771189850377443415990283456087822430230011880795254952344807351491904803168255118554146201757417087451143181813723993081693050580124708453081678837339553416615690113443148811214748208089159799388215883227081408405543467472859967674982458188504660177083227467386354472098701796509922748986389357501181595995047254415316680155249791373273533280640222252881235130596720710 _ _ midreplayChain635 rw636 (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime599 : IsPrimeNat 599 :=
  primeNatOfCompact 599 7 10 [2,13,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime457 : IsPrimeNat 457 :=
  primeNatOfCompact 457 13 9 [2,2,2,3,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68983237 : IsPrimeNat 68983237 :=
  primeNatOfCompact 68983237 2 27 [2,2,3,3,7,457,599]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime457 (PrimeFactors.cons smallPrime599 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw637 : intervalExcluded (runQ 68983237 1324 5) 2020913921514983482716181672544070452607879311694518521321761667177074987961385548938931989904993078761735571272835570072173667497118816808946487992039659265822208682042632165001473585518904469969978911233320272496093692606162762940497480821300302917975414129254546077582283833069245750829072352081590300952897326170274820761447561235489211873199431067650034451151354671069210268585338711085445883440251535430 :=
  replay_one_prime 68983237 1324 5 3 3 1356 96 2020913921514983482716181672544070452607879311694518521321761667177074987961385548938931989904993078761735571272835570072173667497118816808946487992039659265822208682042632165001473585518904469969978911233320272496093692606162762940497480821300302917975414129254546077582283833069245750829072352081590300952897326170274820761447561235489211873199431067650034451151354671069210268585338711085445883440251535430
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68983237.2 (lucasChecks_of_half (68983237) (runP 68983237 1324) 3 1356 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68983237 1324) (runQ 68983237 1324 5) 3 1356 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain637 : intervalExcluded (runQ 116063459 497 3) 2020913921514983482716181672544070452607879311694518521321761667177074987961385548938931989904993078761735571272835570072173667497118816808946487992039659265822208682042632165001473585518904469969978911233320272496093692606162762940497480821300302917975414129254546077582283833069245750829072352081590300952897326170274820761447561235489211873199431067650034451151354671069210268585338711085445883440251535430 :=
  intervalExcluded_join _ 823890060120392018274994546625971264324225196223319031894649737015164151880175880485365455871618740053554303630233893395041875215632512740736863861160003265552075215927165032583299232785469169993665096761290611740314754867353161133894346197651143389419873406218373155561372113791252875150685088938801260381294001522834822128654544734627381301786098058740740645292544204581706730267914208230467482680672911430 _ _ midreplayChain636 rw637 (by decide +kernel)
private theorem smallPrime14197 : IsPrimeNat 14197 :=
  primeNatOfCompact 14197 11 14 [2,2,3,7,13,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2612249 : IsPrimeNat 2612249 :=
  primeNatOfCompact 2612249 3 22 [2,2,2,23,14197]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime14197 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83591969 : IsPrimeNat 83591969 :=
  primeNatOfCompact 83591969 3 27 [2,2,2,2,2,2612249]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2612249 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw638 : intervalExcluded (runQ 83591969 1325 5) 4897774625419474946434395189940770347097913557721552837662707544676523947530717179999865352599980032397307138835371309571061995134715517162818374176597466544493202824356838013130815096862303268479323696522662744445147350027366413341154584015598730491873275261200282869484070894589233777379439018031623593075380436247388667440221192691279938015634690283514488677577599148385066987391945883651547074826747248710 :=
  replay_one_prime 83591969 1325 5 3 3 1357 96 4897774625419474946434395189940770347097913557721552837662707544676523947530717179999865352599980032397307138835371309571061995134715517162818374176597466544493202824356838013130815096862303268479323696522662744445147350027366413341154584015598730491873275261200282869484070894589233777379439018031623593075380436247388667440221192691279938015634690283514488677577599148385066987391945883651547074826747248710
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83591969.2 (lucasChecks_of_half (83591969) (runP 83591969 1325) 3 1357 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83591969 1325) (runQ 83591969 1325 5) 3 1357 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain638 : intervalExcluded (runQ 116063459 497 3) 4897774625419474946434395189940770347097913557721552837662707544676523947530717179999865352599980032397307138835371309571061995134715517162818374176597466544493202824356838013130815096862303268479323696522662744445147350027366413341154584015598730491873275261200282869484070894589233777379439018031623593075380436247388667440221192691279938015634690283514488677577599148385066987391945883651547074826747248710 :=
  intervalExcluded_join _ 2020913921514983482716181672544070452607879311694518521321761667177074987961385548938931989904993078761735571272835570072173667497118816808946487992039659265822208682042632165001473585518904469969978911233320272496093692606162762940497480821300302917975414129254546077582283833069245750829072352081590300952897326170274820761447561235489211873199431067650034451151354671069210268585338711085445883440251535430 _ _ midreplayChain637 rw638 (by decide +kernel)
private theorem smallPrime4259113 : IsPrimeNat 4259113 :=
  primeNatOfCompact 4259113 5 23 [2,2,2,3,11,13,17,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime73 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime102218713 : IsPrimeNat 102218713 :=
  primeNatOfCompact 102218713 5 27 [2,2,2,3,4259113]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime4259113 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw639 : intervalExcluded (runQ 102218713 1328 3) 11978285109528543684866851628991681990620702064226967627174325641551146599508128301334200574125994393967464515579576170564388528421501395319751486200408265278178874574750620707396161940921261905426583153435449309017493324392392516825602026723999626215603155759966169720313890461072166881960987641891205050681390222512562640952372224949687250139494905759055780812509731469007927684296847578563650832239752642570 :=
  replay_one_prime 102218713 1328 3 3 3 1358 24 11978285109528543684866851628991681990620702064226967627174325641551146599508128301334200574125994393967464515579576170564388528421501395319751486200408265278178874574750620707396161940921261905426583153435449309017493324392392516825602026723999626215603155759966169720313890461072166881960987641891205050681390222512562640952372224949687250139494905759055780812509731469007927684296847578563650832239752642570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime102218713.2 (lucasChecks_of_half (102218713) (runP 102218713 1328) 3 1358 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 102218713 1328) (runQ 102218713 1328 3) 3 1358 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain639 : intervalExcluded (runQ 116063459 497 3) 11978285109528543684866851628991681990620702064226967627174325641551146599508128301334200574125994393967464515579576170564388528421501395319751486200408265278178874574750620707396161940921261905426583153435449309017493324392392516825602026723999626215603155759966169720313890461072166881960987641891205050681390222512562640952372224949687250139494905759055780812509731469007927684296847578563650832239752642570 :=
  intervalExcluded_join _ 4897774625419474946434395189940770347097913557721552837662707544676523947530717179999865352599980032397307138835371309571061995134715517162818374176597466544493202824356838013130815096862303268479323696522662744445147350027366413341154584015598730491873275261200282869484070894589233777379439018031623593075380436247388667440221192691279938015634690283514488677577599148385066987391945883651547074826747248710 _ _ midreplayChain638 rw639 (by decide +kernel)
private theorem smallPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime282439 : IsPrimeNat 282439 :=
  primeNatOfCompact 282439 3 19 [2,3,3,13,17,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime71 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1129757 : IsPrimeNat 1129757 :=
  primeNatOfCompact 1129757 2 21 [2,2,282439]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime282439 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime124273271 : IsPrimeNat 124273271 :=
  primeNatOfCompact 124273271 11 27 [2,5,11,1129757]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime1129757 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw640 : intervalExcluded (runQ 124273271 1331 1) 29125404299146388031412542856149534044049761531197078433966624774364641075482961619649325256457010752346284831966225039630277453049451818620522214894959529798717259656810463747248606764281878024331105378540975623246081989760655773113482663496670081388920547340749374539367607070794099031146338707050570628489465363921261618379989808794509964175155252179991735036413969504492788874362458145536118628774093783035 :=
  replay_one_prime 124273271 1331 1 3 2 1359 6 29125404299146388031412542856149534044049761531197078433966624774364641075482961619649325256457010752346284831966225039630277453049451818620522214894959529798717259656810463747248606764281878024331105378540975623246081989760655773113482663496670081388920547340749374539367607070794099031146338707050570628489465363921261618379989808794509964175155252179991735036413969504492788874362458145536118628774093783035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime124273271.2 (lucasChecks_of_half (124273271) (runP 124273271 1331) 3 1359 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 124273271 1331) (runQ 124273271 1331 1) 2 1359 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain640 : intervalExcluded (runQ 116063459 497 3) 29125404299146388031412542856149534044049761531197078433966624774364641075482961619649325256457010752346284831966225039630277453049451818620522214894959529798717259656810463747248606764281878024331105378540975623246081989760655773113482663496670081388920547340749374539367607070794099031146338707050570628489465363921261618379989808794509964175155252179991735036413969504492788874362458145536118628774093783035 :=
  intervalExcluded_join _ 11978285109528543684866851628991681990620702064226967627174325641551146599508128301334200574125994393967464515579576170564388528421501395319751486200408265278178874574750620707396161940921261905426583153435449309017493324392392516825602026723999626215603155759966169720313890461072166881960987641891205050681390222512562640952372224949687250139494905759055780812509731469007927684296847578563650832239752642570 _ _ midreplayChain639 rw640 (by decide +kernel)
private theorem smallPrime606971 : IsPrimeNat 606971 :=
  primeNatOfCompact 606971 2 20 [2,5,7,13,23,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1213943 : IsPrimeNat 1213943 :=
  primeNatOfCompact 1213943 5 21 [2,606971]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime606971 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7283659 : IsPrimeNat 7283659 :=
  primeNatOfCompact 7283659 2 23 [2,3,1213943]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1213943 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime72836591 : IsPrimeNat 72836591 :=
  primeNatOfCompact 72836591 7 27 [2,5,7283659]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7283659 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw641 : intervalExcluded (runQ 72836591 1329 5) 68281623025648600306699597093033318355546574912165475785689991417088060613669776277445709693455462397903685617977422000118088468574537637689416279152039869731970967957024455000582519348342655545619066260344566554825613827792883070988146223227602613922072360617410636172270118965940401982180130546428160861200801144780331361904569174407066996926489058601697750056893711391413007087945363559346007663755772559430 :=
  replay_one_prime 72836591 1329 5 3 3 1361 96 68281623025648600306699597093033318355546574912165475785689991417088060613669776277445709693455462397903685617977422000118088468574537637689416279152039869731970967957024455000582519348342655545619066260344566554825613827792883070988146223227602613922072360617410636172270118965940401982180130546428160861200801144780331361904569174407066996926489058601697750056893711391413007087945363559346007663755772559430
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72836591.2 (lucasChecks_of_half (72836591) (runP 72836591 1329) 3 1361 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72836591 1329) (runQ 72836591 1329 5) 3 1361 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain641 : intervalExcluded (runQ 116063459 497 3) 68281623025648600306699597093033318355546574912165475785689991417088060613669776277445709693455462397903685617977422000118088468574537637689416279152039869731970967957024455000582519348342655545619066260344566554825613827792883070988146223227602613922072360617410636172270118965940401982180130546428160861200801144780331361904569174407066996926489058601697750056893711391413007087945363559346007663755772559430 :=
  intervalExcluded_join _ 29125404299146388031412542856149534044049761531197078433966624774364641075482961619649325256457010752346284831966225039630277453049451818620522214894959529798717259656810463747248606764281878024331105378540975623246081989760655773113482663496670081388920547340749374539367607070794099031146338707050570628489465363921261618379989808794509964175155252179991735036413969504492788874362458145536118628774093783035 _ _ midreplayChain640 rw641 (by decide +kernel)
private theorem smallPrime277 : IsPrimeNat 277 :=
  primeNatOfCompact 277 5 9 [2,2,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1663 : IsPrimeNat 1663 :=
  primeNatOfCompact 1663 3 11 [2,3,277]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime277 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime647 : IsPrimeNat 647 :=
  primeNatOfCompact 647 5 10 [2,17,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2151923 : IsPrimeNat 2151923 :=
  primeNatOfCompact 2151923 2 22 [2,647,1663]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime647 (PrimeFactors.cons smallPrime1663 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime90380767 : IsPrimeNat 90380767 :=
  primeNatOfCompact 90380767 3 27 [2,3,7,2151923]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime2151923 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw642 : intervalExcluded (runQ 90380767 1334 1) 169457284486666356150466866958650540619878218759152891502859848245776242460495304198790633761369737138362071291328513413082359287342871616952461465200848651495938916352861524798974557870110900358580886863136239023259244217009735919607333175806208168569607498025330890381943259352237954339124974449897203152594248912053679036216550628720871502693000108517692437097072466585717741633046456350148023567937846640635 :=
  replay_one_prime 90380767 1334 1 3 2 1362 6 169457284486666356150466866958650540619878218759152891502859848245776242460495304198790633761369737138362071291328513413082359287342871616952461465200848651495938916352861524798974557870110900358580886863136239023259244217009735919607333175806208168569607498025330890381943259352237954339124974449897203152594248912053679036216550628720871502693000108517692437097072466585717741633046456350148023567937846640635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime90380767.2 (lucasChecks_of_half (90380767) (runP 90380767 1334) 3 1362 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 90380767 1334) (runQ 90380767 1334 1) 2 1362 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain642 : intervalExcluded (runQ 116063459 497 3) 169457284486666356150466866958650540619878218759152891502859848245776242460495304198790633761369737138362071291328513413082359287342871616952461465200848651495938916352861524798974557870110900358580886863136239023259244217009735919607333175806208168569607498025330890381943259352237954339124974449897203152594248912053679036216550628720871502693000108517692437097072466585717741633046456350148023567937846640635 :=
  intervalExcluded_join _ 68281623025648600306699597093033318355546574912165475785689991417088060613669776277445709693455462397903685617977422000118088468574537637689416279152039869731970967957024455000582519348342655545619066260344566554825613827792883070988146223227602613922072360617410636172270118965940401982180130546428160861200801144780331361904569174407066996926489058601697750056893711391413007087945363559346007663755772559430 _ _ midreplayChain641 rw642 (by decide +kernel)
private theorem smallPrime1213 : IsPrimeNat 1213 :=
  primeNatOfCompact 1213 2 11 [2,2,3,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime101 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime223 : IsPrimeNat 223 :=
  primeNatOfCompact 223 3 8 [2,3,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime104953613 : IsPrimeNat 104953613 :=
  primeNatOfCompact 104953613 2 27 [2,2,97,223,1213]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime97 (PrimeFactors.cons smallPrime223 (PrimeFactors.cons smallPrime1213 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw643 : intervalExcluded (runQ 104953613 1333 3) 393560595829962018435543246144408042973556059305791746215699650037843308760435545876638715487234883535152568116367126041803895595857015597008883096026455200157277800011093066212670634750106152635683200808207011492227073404334527077838743238273818480020054463792033153825567668174655188390251065850091733553439676968914257273193639502565341865628770138636329468107146890908612253369984031907913066466103965777930 :=
  replay_one_prime 104953613 1333 3 3 3 1363 24 393560595829962018435543246144408042973556059305791746215699650037843308760435545876638715487234883535152568116367126041803895595857015597008883096026455200157277800011093066212670634750106152635683200808207011492227073404334527077838743238273818480020054463792033153825567668174655188390251065850091733553439676968914257273193639502565341865628770138636329468107146890908612253369984031907913066466103965777930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime104953613.2 (lucasChecks_of_half (104953613) (runP 104953613 1333) 3 1363 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 104953613 1333) (runQ 104953613 1333 3) 3 1363 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain643 : intervalExcluded (runQ 116063459 497 3) 393560595829962018435543246144408042973556059305791746215699650037843308760435545876638715487234883535152568116367126041803895595857015597008883096026455200157277800011093066212670634750106152635683200808207011492227073404334527077838743238273818480020054463792033153825567668174655188390251065850091733553439676968914257273193639502565341865628770138636329468107146890908612253369984031907913066466103965777930 :=
  intervalExcluded_join _ 169457284486666356150466866958650540619878218759152891502859848245776242460495304198790633761369737138362071291328513413082359287342871616952461465200848651495938916352861524798974557870110900358580886863136239023259244217009735919607333175806208168569607498025330890381943259352237954339124974449897203152594248912053679036216550628720871502693000108517692437097072466585717741633046456350148023567937846640635 _ _ midreplayChain642 rw643 (by decide +kernel)
private theorem smallPrime17053 : IsPrimeNat 17053 :=
  primeNatOfCompact 17053 2 15 [2,2,3,7,7,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime129329953 : IsPrimeNat 129329953 :=
  primeNatOfCompact 129329953 5 27 [2,2,2,2,2,3,79,17053]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime79 (PrimeFactors.cons smallPrime17053 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw644 : intervalExcluded (runQ 129329953 1336 1) 969936563524325433866749142848921711929859630327986120227502098503473593488422688369099382447071347368703838377037271536932680014152439361595408657186407442551717214030127114002460900449637602573695761829847149912984649107985151178246946192981860379623616823170515331543706584419304389372804459901580881187098845481858034828625510143528246958219554718476246724404090907576606248392118267665561874733118563287035 :=
  replay_one_prime 129329953 1336 1 3 2 1364 6 969936563524325433866749142848921711929859630327986120227502098503473593488422688369099382447071347368703838377037271536932680014152439361595408657186407442551717214030127114002460900449637602573695761829847149912984649107985151178246946192981860379623616823170515331543706584419304389372804459901580881187098845481858034828625510143528246958219554718476246724404090907576606248392118267665561874733118563287035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime129329953.2 (lucasChecks_of_half (129329953) (runP 129329953 1336) 3 1364 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 129329953 1336) (runQ 129329953 1336 1) 2 1364 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain644 : intervalExcluded (runQ 116063459 497 3) 969936563524325433866749142848921711929859630327986120227502098503473593488422688369099382447071347368703838377037271536932680014152439361595408657186407442551717214030127114002460900449637602573695761829847149912984649107985151178246946192981860379623616823170515331543706584419304389372804459901580881187098845481858034828625510143528246958219554718476246724404090907576606248392118267665561874733118563287035 :=
  intervalExcluded_join _ 393560595829962018435543246144408042973556059305791746215699650037843308760435545876638715487234883535152568116367126041803895595857015597008883096026455200157277800011093066212670634750106152635683200808207011492227073404334527077838743238273818480020054463792033153825567668174655188390251065850091733553439676968914257273193639502565341865628770138636329468107146890908612253369984031907913066466103965777930 _ _ midreplayChain643 rw644 (by decide +kernel)
private theorem smallPrime8233 : IsPrimeNat 8233 :=
  primeNatOfCompact 8233 10 14 [2,2,2,3,7,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78641617 : IsPrimeNat 78641617 :=
  primeNatOfCompact 78641617 5 27 [2,2,2,2,3,199,8233]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime199 (PrimeFactors.cons smallPrime8233 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw645 : intervalExcluded (runQ 78641617 1338 1) 2359155879163620231223859336808177457006339495445886966285286530559751877702460187017405574077309304255095957363469132411498245157686888385100105513126962992187947299047244932059841301902754982997598286495814584638363615643765366578206212567883251358541360588371431400609515166908971294390711130977430459681318611397823983539696422997600978822584655979298216198937026456255554867351102512948677899622027613962235 :=
  replay_one_prime 78641617 1338 1 3 2 1366 6 2359155879163620231223859336808177457006339495445886966285286530559751877702460187017405574077309304255095957363469132411498245157686888385100105513126962992187947299047244932059841301902754982997598286495814584638363615643765366578206212567883251358541360588371431400609515166908971294390711130977430459681318611397823983539696422997600978822584655979298216198937026456255554867351102512948677899622027613962235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime78641617.2 (lucasChecks_of_half (78641617) (runP 78641617 1338) 3 1366 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78641617 1338) (runQ 78641617 1338 1) 2 1366 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain645 : intervalExcluded (runQ 116063459 497 3) 2359155879163620231223859336808177457006339495445886966285286530559751877702460187017405574077309304255095957363469132411498245157686888385100105513126962992187947299047244932059841301902754982997598286495814584638363615643765366578206212567883251358541360588371431400609515166908971294390711130977430459681318611397823983539696422997600978822584655979298216198937026456255554867351102512948677899622027613962235 :=
  intervalExcluded_join _ 969936563524325433866749142848921711929859630327986120227502098503473593488422688369099382447071347368703838377037271536932680014152439361595408657186407442551717214030127114002460900449637602573695761829847149912984649107985151178246946192981860379623616823170515331543706584419304389372804459901580881187098845481858034828625510143528246958219554718476246724404090907576606248392118267665561874733118563287035 _ _ midreplayChain644 rw645 (by decide +kernel)
private theorem smallPrime113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2,2,2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime227 : IsPrimeNat 227 :=
  primeNatOfCompact 227 2 8 [2,113]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime113 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11351 : IsPrimeNat 11351 :=
  primeNatOfCompact 11351 7 14 [2,5,5,227]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime227 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime96937541 : IsPrimeNat 96937541 :=
  primeNatOfCompact 96937541 3 27 [2,2,5,7,61,11351]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime11351 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw646 : intervalExcluded (runQ 96937541 1335 5) 5816024097312609476803925449296789290938098897424883343272190874531069232582265448073566965204891650458047901681765799026590208881420233462215439117511304816143386802619573972864598668073971296324794206576850336807783165607486087603079027158200421076843036994802376828677678422669265514157030374344439923202664304993617557867932627374213014624417801962645706636762622989335469956870216980512124891592811127767110 :=
  replay_one_prime 96937541 1335 5 3 3 1367 96 5816024097312609476803925449296789290938098897424883343272190874531069232582265448073566965204891650458047901681765799026590208881420233462215439117511304816143386802619573972864598668073971296324794206576850336807783165607486087603079027158200421076843036994802376828677678422669265514157030374344439923202664304993617557867932627374213014624417801962645706636762622989335469956870216980512124891592811127767110
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime96937541.2 (lucasChecks_of_half (96937541) (runP 96937541 1335) 3 1367 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 96937541 1335) (runQ 96937541 1335 5) 3 1367 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain646 : intervalExcluded (runQ 116063459 497 3) 5816024097312609476803925449296789290938098897424883343272190874531069232582265448073566965204891650458047901681765799026590208881420233462215439117511304816143386802619573972864598668073971296324794206576850336807783165607486087603079027158200421076843036994802376828677678422669265514157030374344439923202664304993617557867932627374213014624417801962645706636762622989335469956870216980512124891592811127767110 :=
  intervalExcluded_join _ 2359155879163620231223859336808177457006339495445886966285286530559751877702460187017405574077309304255095957363469132411498245157686888385100105513126962992187947299047244932059841301902754982997598286495814584638363615643765366578206212567883251358541360588371431400609515166908971294390711130977430459681318611397823983539696422997600978822584655979298216198937026456255554867351102512948677899622027613962235 _ _ midreplayChain645 rw646 (by decide +kernel)
private theorem smallPrime15427 : IsPrimeNat 15427 :=
  primeNatOfCompact 15427 2 14 [2,3,3,857]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime857 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime643 : IsPrimeNat 643 :=
  primeNatOfCompact 643 11 10 [2,3,107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime107 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime119034733 : IsPrimeNat 119034733 :=
  primeNatOfCompact 119034733 2 27 [2,2,3,643,15427]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime643 (PrimeFactors.cons smallPrime15427 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw647 : intervalExcluded (runQ 119034733 1336 5) 14283607122759024527032823314735172640784769272877787901026963064285740986661604468521899231192269832926813352484343353740772636570471416248788080643199187263709157585615766515754443319463628595812756580235973260821100082164904291084650516886458588491935923804492282583628445745334042830399212018035003720446543005120087226163936004142666199484937797980050013092520405730432330932462332501859666313041801159639110 :=
  replay_one_prime 119034733 1336 5 3 3 1368 96 14283607122759024527032823314735172640784769272877787901026963064285740986661604468521899231192269832926813352484343353740772636570471416248788080643199187263709157585615766515754443319463628595812756580235973260821100082164904291084650516886458588491935923804492282583628445745334042830399212018035003720446543005120087226163936004142666199484937797980050013092520405730432330932462332501859666313041801159639110
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime119034733.2 (lucasChecks_of_half (119034733) (runP 119034733 1336) 3 1368 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 119034733 1336) (runQ 119034733 1336 5) 3 1368 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain647 : intervalExcluded (runQ 116063459 497 3) 14283607122759024527032823314735172640784769272877787901026963064285740986661604468521899231192269832926813352484343353740772636570471416248788080643199187263709157585615766515754443319463628595812756580235973260821100082164904291084650516886458588491935923804492282583628445745334042830399212018035003720446543005120087226163936004142666199484937797980050013092520405730432330932462332501859666313041801159639110 :=
  intervalExcluded_join _ 5816024097312609476803925449296789290938098897424883343272190874531069232582265448073566965204891650458047901681765799026590208881420233462215439117511304816143386802619573972864598668073971296324794206576850336807783165607486087603079027158200421076843036994802376828677678422669265514157030374344439923202664304993617557867932627374213014624417801962645706636762622989335469956870216980512124891592811127767110 _ _ midreplayChain646 rw647 (by decide +kernel)
private theorem smallPrime281 : IsPrimeNat 281 :=
  primeNatOfCompact 281 3 9 [2,2,2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7307 : IsPrimeNat 7307 :=
  primeNatOfCompact 7307 2 13 [2,13,281]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime281 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74136823 : IsPrimeNat 74136823 :=
  primeNatOfCompact 74136823 3 27 [2,3,19,89,7307]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime89 (PrimeFactors.cons smallPrime7307 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw648 : intervalExcluded (runQ 74136823 1338 5) 35584277844737134765977628975730799041463066773264548331451374916747689128751243769457343678898742523224199896921459839373304557777043660458186633615739174209378371585170974531872604808164940837747210328301056394026665526497882470659491070972365401008006310576094826331687400180481204899807702369375966210705469965055527126882426577877974852240732952956066204703054794721982446310603642009513887086688978557993030 :=
  replay_one_prime 74136823 1338 5 3 3 1370 96 35584277844737134765977628975730799041463066773264548331451374916747689128751243769457343678898742523224199896921459839373304557777043660458186633615739174209378371585170974531872604808164940837747210328301056394026665526497882470659491070972365401008006310576094826331687400180481204899807702369375966210705469965055527126882426577877974852240732952956066204703054794721982446310603642009513887086688978557993030
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime74136823.2 (lucasChecks_of_half (74136823) (runP 74136823 1338) 3 1370 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74136823 1338) (runQ 74136823 1338 5) 3 1370 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain648 : intervalExcluded (runQ 116063459 497 3) 35584277844737134765977628975730799041463066773264548331451374916747689128751243769457343678898742523224199896921459839373304557777043660458186633615739174209378371585170974531872604808164940837747210328301056394026665526497882470659491070972365401008006310576094826331687400180481204899807702369375966210705469965055527126882426577877974852240732952956066204703054794721982446310603642009513887086688978557993030 :=
  intervalExcluded_join _ 14283607122759024527032823314735172640784769272877787901026963064285740986661604468521899231192269832926813352484343353740772636570471416248788080643199187263709157585615766515754443319463628595812756580235973260821100082164904291084650516886458588491935923804492282583628445745334042830399212018035003720446543005120087226163936004142666199484937797980050013092520405730432330932462332501859666313041801159639110 _ _ midreplayChain647 rw648 (by decide +kernel)
private theorem smallPrime1373 : IsPrimeNat 1373 :=
  primeNatOfCompact 1373 2 11 [2,2,7,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime768881 : IsPrimeNat 768881 :=
  primeNatOfCompact 768881 3 20 [2,2,2,2,5,7,1373]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1373 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime9226573 : IsPrimeNat 9226573 :=
  primeNatOfCompact 9226573 6 24 [2,2,3,768881]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime768881 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime92265731 : IsPrimeNat 92265731 :=
  primeNatOfCompact 92265731 2 27 [2,5,9226573]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime9226573 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw649 : intervalExcluded (runQ 92265731 1339 5) 88571624048464451788780856365873229630427760988276090767638947723691631081223607964646051473012857696534022785939536191533875869186643413384206784393373533520977625650223202177563197751256566118742335482906974750377267401782970821597898678534907667222584898139388041400457271851037649720747796774105238803179904594087951838781568486195848412376888982153445104096866642588087492716435881836212694107618260801290310 :=
  replay_one_prime 92265731 1339 5 3 3 1371 96 88571624048464451788780856365873229630427760988276090767638947723691631081223607964646051473012857696534022785939536191533875869186643413384206784393373533520977625650223202177563197751256566118742335482906974750377267401782970821597898678534907667222584898139388041400457271851037649720747796774105238803179904594087951838781568486195848412376888982153445104096866642588087492716435881836212694107618260801290310
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime92265731.2 (lucasChecks_of_half (92265731) (runP 92265731 1339) 3 1371 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 92265731 1339) (runQ 92265731 1339 5) 3 1371 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain649 : intervalExcluded (runQ 116063459 497 3) 88571624048464451788780856365873229630427760988276090767638947723691631081223607964646051473012857696534022785939536191533875869186643413384206784393373533520977625650223202177563197751256566118742335482906974750377267401782970821597898678534907667222584898139388041400457271851037649720747796774105238803179904594087951838781568486195848412376888982153445104096866642588087492716435881836212694107618260801290310 :=
  intervalExcluded_join _ 35584277844737134765977628975730799041463066773264548331451374916747689128751243769457343678898742523224199896921459839373304557777043660458186633615739174209378371585170974531872604808164940837747210328301056394026665526497882470659491070972365401008006310576094826331687400180481204899807702369375966210705469965055527126882426577877974852240732952956066204703054794721982446310603642009513887086688978557993030 _ _ midreplayChain648 rw649 (by decide +kernel)
private theorem smallPrime239 : IsPrimeNat 239 :=
  primeNatOfCompact 239 7 8 [2,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime157 : IsPrimeNat 157 :=
  primeNatOfCompact 157 5 8 [2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113919829 : IsPrimeNat 113919829 :=
  primeNatOfCompact 113919829 6 27 [2,2,3,11,23,157,239]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime157 (PrimeFactors.cons smallPrime239 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw650 : intervalExcluded (runQ 113919829 1342 3) 218717483869571424310433508095737945330451318456194386300107624106351899200887023375894918760917265449086178452460005270621015005559730226094564799551265283354998596974199250725069898910058655415071074509199845530304116658402464314912806017177117514644430152166062692138319761018892757241569716943614101587997376568659362476285628741167615344594119704073108530828249707563451583281665457096862021726553705356984330 :=
  replay_one_prime 113919829 1342 3 3 3 1372 24 218717483869571424310433508095737945330451318456194386300107624106351899200887023375894918760917265449086178452460005270621015005559730226094564799551265283354998596974199250725069898910058655415071074509199845530304116658402464314912806017177117514644430152166062692138319761018892757241569716943614101587997376568659362476285628741167615344594119704073108530828249707563451583281665457096862021726553705356984330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime113919829.2 (lucasChecks_of_half (113919829) (runP 113919829 1342) 3 1372 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 113919829 1342) (runQ 113919829 1342 3) 3 1372 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain650 : intervalExcluded (runQ 116063459 497 3) 218717483869571424310433508095737945330451318456194386300107624106351899200887023375894918760917265449086178452460005270621015005559730226094564799551265283354998596974199250725069898910058655415071074509199845530304116658402464314912806017177117514644430152166062692138319761018892757241569716943614101587997376568659362476285628741167615344594119704073108530828249707563451583281665457096862021726553705356984330 :=
  intervalExcluded_join _ 88571624048464451788780856365873229630427760988276090767638947723691631081223607964646051473012857696534022785939536191533875869186643413384206784393373533520977625650223202177563197751256566118742335482906974750377267401782970821597898678534907667222584898139388041400457271851037649720747796774105238803179904594087951838781568486195848412376888982153445104096866642588087492716435881836212694107618260801290310 _ _ midreplayChain649 rw650 (by decide +kernel)
private theorem smallPrime98869 : IsPrimeNat 98869 :=
  primeNatOfCompact 98869 2 17 [2,2,3,7,11,107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime107 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5932141 : IsPrimeNat 5932141 :=
  primeNatOfCompact 5932141 6 23 [2,2,3,5,98869]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime98869 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71185693 : IsPrimeNat 71185693 :=
  primeNatOfCompact 71185693 5 27 [2,2,3,5932141]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5932141 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw651 : intervalExcluded (runQ 71185693 1342 5) 546684656995816363191179172300766567504039743847153686703053853656826175414335952829433382916141731801867639034466353701173813859364843289488725576983192565096527317983810414004215305742864837213547330138356365670726245387226615137030738727928498348514951123110854522835070057688526446679336525634883519571083405794858726440419377661837407690012112460576082972569097497853570072611417622742460090665542765783285830 :=
  replay_one_prime 71185693 1342 5 3 3 1374 96 546684656995816363191179172300766567504039743847153686703053853656826175414335952829433382916141731801867639034466353701173813859364843289488725576983192565096527317983810414004215305742864837213547330138356365670726245387226615137030738727928498348514951123110854522835070057688526446679336525634883519571083405794858726440419377661837407690012112460576082972569097497853570072611417622742460090665542765783285830
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71185693.2 (lucasChecks_of_half (71185693) (runP 71185693 1342) 3 1374 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71185693 1342) (runQ 71185693 1342 5) 3 1374 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain651 : intervalExcluded (runQ 116063459 497 3) 546684656995816363191179172300766567504039743847153686703053853656826175414335952829433382916141731801867639034466353701173813859364843289488725576983192565096527317983810414004215305742864837213547330138356365670726245387226615137030738727928498348514951123110854522835070057688526446679336525634883519571083405794858726440419377661837407690012112460576082972569097497853570072611417622742460090665542765783285830 :=
  intervalExcluded_join _ 218717483869571424310433508095737945330451318456194386300107624106351899200887023375894918760917265449086178452460005270621015005559730226094564799551265283354998596974199250725069898910058655415071074509199845530304116658402464314912806017177117514644430152166062692138319761018892757241569716943614101587997376568659362476285628741167615344594119704073108530828249707563451583281665457096862021726553705356984330 _ _ midreplayChain650 rw651 (by decide +kernel)
private theorem smallPrime937 : IsPrimeNat 937 :=
  primeNatOfCompact 937 5 10 [2,2,2,3,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime43103 : IsPrimeNat 43103 :=
  primeNatOfCompact 43103 5 16 [2,23,937]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime937 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime86464619 : IsPrimeNat 86464619 :=
  primeNatOfCompact 86464619 2 27 [2,17,59,43103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime59 (PrimeFactors.cons smallPrime43103 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw652 : intervalExcluded (runQ 86464619 1343 5) 1328044402975439079796299273049744270022758011574088005443029615316640438028122457117862979566000819581785033617489995948799252909623307509848906347218026367874340501891637568664443311804952720434045406817355853905756716049868524690291225103305021388117257344489211647665244542224136523712781664197718399091591904549551886514501943241541029764634514671055138417647334453167780613392316340878006114574219616620380230 :=
  replay_one_prime 86464619 1343 5 3 3 1375 96 1328044402975439079796299273049744270022758011574088005443029615316640438028122457117862979566000819581785033617489995948799252909623307509848906347218026367874340501891637568664443311804952720434045406817355853905756716049868524690291225103305021388117257344489211647665244542224136523712781664197718399091591904549551886514501943241541029764634514671055138417647334453167780613392316340878006114574219616620380230
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime86464619.2 (lucasChecks_of_half (86464619) (runP 86464619 1343) 3 1375 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 86464619 1343) (runQ 86464619 1343 5) 3 1375 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain652 : intervalExcluded (runQ 116063459 497 3) 1328044402975439079796299273049744270022758011574088005443029615316640438028122457117862979566000819581785033617489995948799252909623307509848906347218026367874340501891637568664443311804952720434045406817355853905756716049868524690291225103305021388117257344489211647665244542224136523712781664197718399091591904549551886514501943241541029764634514671055138417647334453167780613392316340878006114574219616620380230 :=
  intervalExcluded_join _ 546684656995816363191179172300766567504039743847153686703053853656826175414335952829433382916141731801867639034466353701173813859364843289488725576983192565096527317983810414004215305742864837213547330138356365670726245387226615137030738727928498348514951123110854522835070057688526446679336525634883519571083405794858726440419377661837407690012112460576082972569097497853570072611417622742460090665542765783285830 _ _ midreplayChain651 rw652 (by decide +kernel)
private theorem smallPrime3121 : IsPrimeNat 3121 :=
  primeNatOfCompact 3121 7 12 [2,2,2,2,3,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime821 : IsPrimeNat 821 :=
  primeNatOfCompact 821 2 10 [2,2,5,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime41 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107618323 : IsPrimeNat 107618323 :=
  primeNatOfCompact 107618323 7 27 [2,3,7,821,3121]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime821 (PrimeFactors.cons smallPrime3121 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw653 : intervalExcluded (runQ 107618323 1344 5) 3305905078185863837700849855632454100531186959614497148254217583257076699420186323232716198163696899422346767396567070590724963740059524599842284263616768220083583541715631982683338694755946703874328036709133114703727262761061492624011586224261004591214618381036577495676017100568366878596187334523675968235790044202909040244010427245295085587853019437183910728620217230588585308984994791702889840623096348215869510 :=
  replay_one_prime 107618323 1344 5 3 3 1376 96 3305905078185863837700849855632454100531186959614497148254217583257076699420186323232716198163696899422346767396567070590724963740059524599842284263616768220083583541715631982683338694755946703874328036709133114703727262761061492624011586224261004591214618381036577495676017100568366878596187334523675968235790044202909040244010427245295085587853019437183910728620217230588585308984994791702889840623096348215869510
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime107618323.2 (lucasChecks_of_half (107618323) (runP 107618323 1344) 3 1376 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 107618323 1344) (runQ 107618323 1344 5) 3 1376 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain653 : intervalExcluded (runQ 116063459 497 3) 3305905078185863837700849855632454100531186959614497148254217583257076699420186323232716198163696899422346767396567070590724963740059524599842284263616768220083583541715631982683338694755946703874328036709133114703727262761061492624011586224261004591214618381036577495676017100568366878596187334523675968235790044202909040244010427245295085587853019437183910728620217230588585308984994791702889840623096348215869510 :=
  intervalExcluded_join _ 1328044402975439079796299273049744270022758011574088005443029615316640438028122457117862979566000819581785033617489995948799252909623307509848906347218026367874340501891637568664443311804952720434045406817355853905756716049868524690291225103305021388117257344489211647665244542224136523712781664197718399091591904549551886514501943241541029764634514671055138417647334453167780613392316340878006114574219616620380230 _ _ midreplayChain652 rw653 (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime269 : IsPrimeNat 269 :=
  primeNatOfCompact 269 2 9 [2,2,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime67 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67123033 : IsPrimeNat 67123033 :=
  primeNatOfCompact 67123033 14 27 [2,2,2,3,37,269,281]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime269 (PrimeFactors.cons smallPrime281 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw654 : intervalExcluded (runQ 67123033 1348 3) 8247754451923110472981475059322842355049155702579515548134818611888052066327487650611254221048449765637915134782507085377071383468698685880081050563188167598189451096681194044977235772695708612757243900217711196248656291784453905100557506160485954117283553644400304042995304922193028737239062018441403934428448096820959464469523092655143534420296908838906068696358663222654611375734409164071482547354276715256872970 :=
  replay_one_prime 67123033 1348 3 3 3 1378 24 8247754451923110472981475059322842355049155702579515548134818611888052066327487650611254221048449765637915134782507085377071383468698685880081050563188167598189451096681194044977235772695708612757243900217711196248656291784453905100557506160485954117283553644400304042995304922193028737239062018441403934428448096820959464469523092655143534420296908838906068696358663222654611375734409164071482547354276715256872970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67123033.2 (lucasChecks_of_half (67123033) (runP 67123033 1348) 3 1378 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67123033 1348) (runQ 67123033 1348 3) 3 1378 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain654 : intervalExcluded (runQ 116063459 497 3) 8247754451923110472981475059322842355049155702579515548134818611888052066327487650611254221048449765637915134782507085377071383468698685880081050563188167598189451096681194044977235772695708612757243900217711196248656291784453905100557506160485954117283553644400304042995304922193028737239062018441403934428448096820959464469523092655143534420296908838906068696358663222654611375734409164071482547354276715256872970 :=
  intervalExcluded_join _ 3305905078185863837700849855632454100531186959614497148254217583257076699420186323232716198163696899422346767396567070590724963740059524599842284263616768220083583541715631982683338694755946703874328036709133114703727262761061492624011586224261004591214618381036577495676017100568366878596187334523675968235790044202909040244010427245295085587853019437183910728620217230588585308984994791702889840623096348215869510 _ _ midreplayChain653 rw654 (by decide +kernel)
private theorem smallPrime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime10262921 : IsPrimeNat 10262921 :=
  primeNatOfCompact 10262921 6 24 [2,2,2,5,47,53,103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime103 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime82103369 : IsPrimeNat 82103369 :=
  primeNatOfCompact 82103369 3 27 [2,2,2,10262921]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime10262921 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw655 : intervalExcluded (runQ 82103369 1351 1) 20176931730353600046379387443945812639468477051307863781714103242024612490108967317405900918200416777535462877600686309148997958309514057763968569307560817186195749983415402281817884637174720306505997825294155664301845337607157514290573104287887334000786313767957802102125968750379039863742234356840799852009985251728388430999047487329317772469364970321292439646357585865237666400846929595530716675525915370386882555 :=
  replay_one_prime 82103369 1351 1 3 2 1379 6 20176931730353600046379387443945812639468477051307863781714103242024612490108967317405900918200416777535462877600686309148997958309514057763968569307560817186195749983415402281817884637174720306505997825294155664301845337607157514290573104287887334000786313767957802102125968750379039863742234356840799852009985251728388430999047487329317772469364970321292439646357585865237666400846929595530716675525915370386882555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime82103369.2 (lucasChecks_of_half (82103369) (runP 82103369 1351) 3 1379 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 82103369 1351) (runQ 82103369 1351 1) 2 1379 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain655 : intervalExcluded (runQ 116063459 497 3) 20176931730353600046379387443945812639468477051307863781714103242024612490108967317405900918200416777535462877600686309148997958309514057763968569307560817186195749983415402281817884637174720306505997825294155664301845337607157514290573104287887334000786313767957802102125968750379039863742234356840799852009985251728388430999047487329317772469364970321292439646357585865237666400846929595530716675525915370386882555 :=
  intervalExcluded_join _ 8247754451923110472981475059322842355049155702579515548134818611888052066327487650611254221048449765637915134782507085377071383468698685880081050563188167598189451096681194044977235772695708612757243900217711196248656291784453905100557506160485954117283553644400304042995304922193028737239062018441403934428448096820959464469523092655143534420296908838906068696358663222654611375734409164071482547354276715256872970 _ _ midreplayChain654 rw655 (by decide +kernel)
private theorem smallPrime12101 : IsPrimeNat 12101 :=
  primeNatOfCompact 12101 3 14 [2,2,5,5,11,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime24203 : IsPrimeNat 24203 :=
  primeNatOfCompact 24203 2 15 [2,12101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime12101 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime16700071 : IsPrimeNat 16700071 :=
  primeNatOfCompact 16700071 3 24 [2,3,5,23,24203]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime24203 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime100200427 : IsPrimeNat 100200427 :=
  primeNatOfCompact 100200427 2 27 [2,3,16700071]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime16700071 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw656 : intervalExcluded (runQ 100200427 1348 5) 49248580163166741321770472680160274332633986154228308448234028905024604191782965732700099171895707049171572678783437100365116614026922738102313824885716643625811570629299419540626314052512194677844994647066085635718884074445138571309394797778927726943102833583000733833821598150902582479824760917898960180134321418330276040389148825882522078238207604977472474836854967507751810521890167676581337423649866783874089030 :=
  replay_one_prime 100200427 1348 5 3 3 1380 96 49248580163166741321770472680160274332633986154228308448234028905024604191782965732700099171895707049171572678783437100365116614026922738102313824885716643625811570629299419540626314052512194677844994647066085635718884074445138571309394797778927726943102833583000733833821598150902582479824760917898960180134321418330276040389148825882522078238207604977472474836854967507751810521890167676581337423649866783874089030
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime100200427.2 (lucasChecks_of_half (100200427) (runP 100200427 1348) 3 1380 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100200427 1348) (runQ 100200427 1348 5) 3 1380 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain656 : intervalExcluded (runQ 116063459 497 3) 49248580163166741321770472680160274332633986154228308448234028905024604191782965732700099171895707049171572678783437100365116614026922738102313824885716643625811570629299419540626314052512194677844994647066085635718884074445138571309394797778927726943102833583000733833821598150902582479824760917898960180134321418330276040389148825882522078238207604977472474836854967507751810521890167676581337423649866783874089030 :=
  intervalExcluded_join _ 20176931730353600046379387443945812639468477051307863781714103242024612490108967317405900918200416777535462877600686309148997958309514057763968569307560817186195749983415402281817884637174720306505997825294155664301845337607157514290573104287887334000786313767957802102125968750379039863742234356840799852009985251728388430999047487329317772469364970321292439646357585865237666400846929595530716675525915370386882555 _ _ midreplayChain655 rw656 (by decide +kernel)
private theorem smallPrime4603 : IsPrimeNat 4603 :=
  primeNatOfCompact 4603 2 13 [2,3,13,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime124907009 : IsPrimeNat 124907009 :=
  primeNatOfCompact 124907009 3 27 [2,2,2,2,2,2,2,2,2,53,4603]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime4603 PrimeFactors.nil))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw657 : intervalExcluded (runQ 124907009 1349 5) 122783765096687454770608039963642739915844516356643284791557702294944678848613541872851757040214402029489097309594436896885469843243489664778581349674779984257333324236193888879451319603537561236846562479939040221764910733497684466609902127277874885695480880980225262073738645138292119811639400107443727366764201645732957891474290342033125630676174692524805292729926529318791485122593936071554948619288233636412784710 :=
  replay_one_prime 124907009 1349 5 3 3 1381 96 122783765096687454770608039963642739915844516356643284791557702294944678848613541872851757040214402029489097309594436896885469843243489664778581349674779984257333324236193888879451319603537561236846562479939040221764910733497684466609902127277874885695480880980225262073738645138292119811639400107443727366764201645732957891474290342033125630676174692524805292729926529318791485122593936071554948619288233636412784710
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime124907009.2 (lucasChecks_of_half (124907009) (runP 124907009 1349) 3 1381 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 124907009 1349) (runQ 124907009 1349 5) 3 1381 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain657 : intervalExcluded (runQ 116063459 497 3) 122783765096687454770608039963642739915844516356643284791557702294944678848613541872851757040214402029489097309594436896885469843243489664778581349674779984257333324236193888879451319603537561236846562479939040221764910733497684466609902127277874885695480880980225262073738645138292119811639400107443727366764201645732957891474290342033125630676174692524805292729926529318791485122593936071554948619288233636412784710 :=
  intervalExcluded_join _ 49248580163166741321770472680160274332633986154228308448234028905024604191782965732700099171895707049171572678783437100365116614026922738102313824885716643625811570629299419540626314052512194677844994647066085635718884074445138571309394797778927726943102833583000733833821598150902582479824760917898960180134321418330276040389148825882522078238207604977472474836854967507751810521890167676581337423649866783874089030 _ _ midreplayChain656 rw657 (by decide +kernel)
private theorem smallPrime1453 : IsPrimeNat 1453 :=
  primeNatOfCompact 1453 2 11 [2,2,3,11,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime61027 : IsPrimeNat 61027 :=
  primeNatOfCompact 61027 2 16 [2,3,7,1453]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1453 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime244109 : IsPrimeNat 244109 :=
  primeNatOfCompact 244109 2 18 [2,2,61027]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime61027 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73720919 : IsPrimeNat 73720919 :=
  primeNatOfCompact 73720919 17 27 [2,151,244109]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime151 (PrimeFactors.cons smallPrime244109 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw658 : intervalExcluded (runQ 73720919 1355 1) 289871067241964717014724414541331923952291273163774971507398988465466522503301706078371076190586732395438316968865355036270384941831278622786618759377550432330219200173696787515808067966322199433951868882298674180132614374791838406778495490928932737169002411795540701710081255261176805954008985117222695557886811672025421226691512527932082656335232228240164696477975949095434740659347711416971983412450768381238312955 :=
  replay_one_prime 73720919 1355 1 3 2 1383 6 289871067241964717014724414541331923952291273163774971507398988465466522503301706078371076190586732395438316968865355036270384941831278622786618759377550432330219200173696787515808067966322199433951868882298674180132614374791838406778495490928932737169002411795540701710081255261176805954008985117222695557886811672025421226691512527932082656335232228240164696477975949095434740659347711416971983412450768381238312955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73720919.2 (lucasChecks_of_half (73720919) (runP 73720919 1355) 3 1383 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73720919 1355) (runQ 73720919 1355 1) 2 1383 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain658 : intervalExcluded (runQ 116063459 497 3) 289871067241964717014724414541331923952291273163774971507398988465466522503301706078371076190586732395438316968865355036270384941831278622786618759377550432330219200173696787515808067966322199433951868882298674180132614374791838406778495490928932737169002411795540701710081255261176805954008985117222695557886811672025421226691512527932082656335232228240164696477975949095434740659347711416971983412450768381238312955 :=
  intervalExcluded_join _ 122783765096687454770608039963642739915844516356643284791557702294944678848613541872851757040214402029489097309594436896885469843243489664778581349674779984257333324236193888879451319603537561236846562479939040221764910733497684466609902127277874885695480880980225262073738645138292119811639400107443727366764201645732957891474290342033125630676174692524805292729926529318791485122593936071554948619288233636412784710 _ _ midreplayChain657 rw658 (by decide +kernel)
private theorem smallPrime5659 : IsPrimeNat 5659 :=
  primeNatOfCompact 5659 2 13 [2,3,23,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime41 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime56591 : IsPrimeNat 56591 :=
  primeNatOfCompact 56591 19 16 [2,5,5659]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5659 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime15279571 : IsPrimeNat 15279571 :=
  primeNatOfCompact 15279571 3 24 [2,3,3,3,5,56591]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime56591 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime91677427 : IsPrimeNat 91677427 :=
  primeNatOfCompact 91677427 7 27 [2,3,15279571]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime15279571 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw659 : intervalExcluded (runQ 91677427 1354 3) 720952314945702499468110413524028259628877786458658742298007726271471171913640941398880841850979997857903302505385611353183499184719503897046665353959191561319850356665317060347959186374047830225381856158643608182526661249682180596072922681266802797174066841738899690237305626731943006894469779749443169984123297522236761499249937220643681033985464563525992871286284349790930698247570182380567327717121003588272783370 :=
  replay_one_prime 91677427 1354 3 3 3 1384 24 720952314945702499468110413524028259628877786458658742298007726271471171913640941398880841850979997857903302505385611353183499184719503897046665353959191561319850356665317060347959186374047830225381856158643608182526661249682180596072922681266802797174066841738899690237305626731943006894469779749443169984123297522236761499249937220643681033985464563525992871286284349790930698247570182380567327717121003588272783370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91677427.2 (lucasChecks_of_half (91677427) (runP 91677427 1354) 3 1384 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91677427 1354) (runQ 91677427 1354 3) 3 1384 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain659 : intervalExcluded (runQ 116063459 497 3) 720952314945702499468110413524028259628877786458658742298007726271471171913640941398880841850979997857903302505385611353183499184719503897046665353959191561319850356665317060347959186374047830225381856158643608182526661249682180596072922681266802797174066841738899690237305626731943006894469779749443169984123297522236761499249937220643681033985464563525992871286284349790930698247570182380567327717121003588272783370 :=
  intervalExcluded_join _ 289871067241964717014724414541331923952291273163774971507398988465466522503301706078371076190586732395438316968865355036270384941831278622786618759377550432330219200173696787515808067966322199433951868882298674180132614374791838406778495490928932737169002411795540701710081255261176805954008985117222695557886811672025421226691512527932082656335232228240164696477975949095434740659347711416971983412450768381238312955 _ _ midreplayChain658 rw659 (by decide +kernel)
private theorem smallPrime92221 : IsPrimeNat 92221 :=
  primeNatOfCompact 92221 6 17 [2,2,3,5,29,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime53 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime114354041 : IsPrimeNat 114354041 :=
  primeNatOfCompact 114354041 3 27 [2,2,2,5,31,92221]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime92221 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw660 : intervalExcluded (runQ 114354041 1355 3) 1798562923943006742498974724075833456511804921765151777694520369738661874167357351161398042795016107186834255912009156223200098019611320944741046207588895445986375289524002247511374835267671875510955516232401105115931957910190200186415079892750783658161739721533647458763958272276452667461391120122269443437464817024436365043108131518065260434311626309091298850888986735494887536395655362062569094506199255489456373770 :=
  replay_one_prime 114354041 1355 3 3 3 1385 24 1798562923943006742498974724075833456511804921765151777694520369738661874167357351161398042795016107186834255912009156223200098019611320944741046207588895445986375289524002247511374835267671875510955516232401105115931957910190200186415079892750783658161739721533647458763958272276452667461391120122269443437464817024436365043108131518065260434311626309091298850888986735494887536395655362062569094506199255489456373770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime114354041.2 (lucasChecks_of_half (114354041) (runP 114354041 1355) 3 1385 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 114354041 1355) (runQ 114354041 1355 3) 3 1385 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain660 : intervalExcluded (runQ 116063459 497 3) 1798562923943006742498974724075833456511804921765151777694520369738661874167357351161398042795016107186834255912009156223200098019611320944741046207588895445986375289524002247511374835267671875510955516232401105115931957910190200186415079892750783658161739721533647458763958272276452667461391120122269443437464817024436365043108131518065260434311626309091298850888986735494887536395655362062569094506199255489456373770 :=
  intervalExcluded_join _ 720952314945702499468110413524028259628877786458658742298007726271471171913640941398880841850979997857903302505385611353183499184719503897046665353959191561319850356665317060347959186374047830225381856158643608182526661249682180596072922681266802797174066841738899690237305626731943006894469779749443169984123297522236761499249937220643681033985464563525992871286284349790930698247570182380567327717121003588272783370 _ _ midreplayChain659 rw660 (by decide +kernel)
private theorem smallPrime283 : IsPrimeNat 283 :=
  primeNatOfCompact 283 3 9 [2,3,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7101037 : IsPrimeNat 7101037 :=
  primeNatOfCompact 7101037 5 23 [2,2,3,3,17,41,283]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime283 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71010371 : IsPrimeNat 71010371 :=
  primeNatOfCompact 71010371 2 27 [2,5,7101037]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7101037 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw661 : intervalExcluded (runQ 71010371 1359 1) 4467410836702751646191625612119734916271673630638707471838180729343864734196122080042563809268374546460071903460611891758382120229890788943300471213921700627954300985457324171014351955342663026181952442665644835239091422819382160558772172578627924765922432618941415285185623771454475088654646200600393948140683264751521718330969673812038084273806807188280606691406755897732405715779873141455573279269397079976564490235 :=
  replay_one_prime 71010371 1359 1 3 2 1387 6 4467410836702751646191625612119734916271673630638707471838180729343864734196122080042563809268374546460071903460611891758382120229890788943300471213921700627954300985457324171014351955342663026181952442665644835239091422819382160558772172578627924765922432618941415285185623771454475088654646200600393948140683264751521718330969673812038084273806807188280606691406755897732405715779873141455573279269397079976564490235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71010371.2 (lucasChecks_of_half (71010371) (runP 71010371 1359) 3 1387 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71010371 1359) (runQ 71010371 1359 1) 2 1387 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain661 : intervalExcluded (runQ 116063459 497 3) 4467410836702751646191625612119734916271673630638707471838180729343864734196122080042563809268374546460071903460611891758382120229890788943300471213921700627954300985457324171014351955342663026181952442665644835239091422819382160558772172578627924765922432618941415285185623771454475088654646200600393948140683264751521718330969673812038084273806807188280606691406755897732405715779873141455573279269397079976564490235 :=
  intervalExcluded_join _ 1798562923943006742498974724075833456511804921765151777694520369738661874167357351161398042795016107186834255912009156223200098019611320944741046207588895445986375289524002247511374835267671875510955516232401105115931957910190200186415079892750783658161739721533647458763958272276452667461391120122269443437464817024436365043108131518065260434311626309091298850888986735494887536395655362062569094506199255489456373770 _ _ midreplayChain660 rw661 (by decide +kernel)
private theorem smallPrime11593 : IsPrimeNat 11593 :=
  primeNatOfCompact 11593 5 14 [2,2,2,3,3,7,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime695581 : IsPrimeNat 695581 :=
  primeNatOfCompact 695581 6 20 [2,2,3,5,11593]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11593 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87643207 : IsPrimeNat 87643207 :=
  primeNatOfCompact 87643207 3 27 [2,3,3,7,695581]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime695581 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw662 : intervalExcluded (runQ 87643207 1356 5) 11027634617348568985698255405242471865185043470523757189404357404787965720645247890859237694911259340665357150996505126724136623604098787281395684069846104308561598356069432505466398658667809848082930804479270840123918914945075679437295298376864162172597754994560853110103808854222300888170335245001996992198257026260387275674897393019702232280766275123715807268224170476265560273050216514720957878636532600162914140230 :=
  replay_one_prime 87643207 1356 5 3 3 1388 96 11027634617348568985698255405242471865185043470523757189404357404787965720645247890859237694911259340665357150996505126724136623604098787281395684069846104308561598356069432505466398658667809848082930804479270840123918914945075679437295298376864162172597754994560853110103808854222300888170335245001996992198257026260387275674897393019702232280766275123715807268224170476265560273050216514720957878636532600162914140230
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87643207.2 (lucasChecks_of_half (87643207) (runP 87643207 1356) 3 1388 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 87643207 1356) (runQ 87643207 1356 5) 3 1388 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain662 : intervalExcluded (runQ 116063459 497 3) 11027634617348568985698255405242471865185043470523757189404357404787965720645247890859237694911259340665357150996505126724136623604098787281395684069846104308561598356069432505466398658667809848082930804479270840123918914945075679437295298376864162172597754994560853110103808854222300888170335245001996992198257026260387275674897393019702232280766275123715807268224170476265560273050216514720957878636532600162914140230 :=
  intervalExcluded_join _ 4467410836702751646191625612119734916271673630638707471838180729343864734196122080042563809268374546460071903460611891758382120229890788943300471213921700627954300985457324171014351955342663026181952442665644835239091422819382160558772172578627924765922432618941415285185623771454475088654646200600393948140683264751521718330969673812038084273806807188280606691406755897732405715779873141455573279269397079976564490235 _ _ midreplayChain661 rw662 (by decide +kernel)
private theorem smallPrime21841 : IsPrimeNat 21841 :=
  primeNatOfCompact 21841 11 15 [2,2,2,2,3,5,7,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2184101 : IsPrimeNat 2184101 :=
  primeNatOfCompact 2184101 3 22 [2,2,5,5,21841]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime21841 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109205051 : IsPrimeNat 109205051 :=
  primeNatOfCompact 109205051 2 27 [2,5,5,2184101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime2184101 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw663 : intervalExcluded (runQ 109205051 1359 3) 27481271898161279307367112938725069871156079367012754350271995638226644095972344983426393474942251183747456927444200967809651303874661087518236685018325068437255818014876578770115425929271387034438361223651475933292705992067169604412341605922879295143337432567170269944421250153924603279977802663417840851826822372300318305783315967077371467729037514429735918774231783104268989133682039272048647327689739903377877237770 :=
  replay_one_prime 109205051 1359 3 3 3 1389 24 27481271898161279307367112938725069871156079367012754350271995638226644095972344983426393474942251183747456927444200967809651303874661087518236685018325068437255818014876578770115425929271387034438361223651475933292705992067169604412341605922879295143337432567170269944421250153924603279977802663417840851826822372300318305783315967077371467729037514429735918774231783104268989133682039272048647327689739903377877237770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime109205051.2 (lucasChecks_of_half (109205051) (runP 109205051 1359) 3 1389 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 109205051 1359) (runQ 109205051 1359 3) 3 1389 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain663 : intervalExcluded (runQ 116063459 497 3) 27481271898161279307367112938725069871156079367012754350271995638226644095972344983426393474942251183747456927444200967809651303874661087518236685018325068437255818014876578770115425929271387034438361223651475933292705992067169604412341605922879295143337432567170269944421250153924603279977802663417840851826822372300318305783315967077371467729037514429735918774231783104268989133682039272048647327689739903377877237770 :=
  intervalExcluded_join _ 11027634617348568985698255405242471865185043470523757189404357404787965720645247890859237694911259340665357150996505126724136623604098787281395684069846104308561598356069432505466398658667809848082930804479270840123918914945075679437295298376864162172597754994560853110103808854222300888170335245001996992198257026260387275674897393019702232280766275123715807268224170476265560273050216514720957878636532600162914140230 _ _ midreplayChain662 rw663 (by decide +kernel)
private theorem smallPrime443 : IsPrimeNat 443 :=
  primeNatOfCompact 443 2 9 [2,13,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2659 : IsPrimeNat 2659 :=
  primeNatOfCompact 2659 2 12 [2,3,443]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime443 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime26591 : IsPrimeNat 26591 :=
  primeNatOfCompact 26591 22 15 [2,5,2659]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime2659 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8509121 : IsPrimeNat 8509121 :=
  primeNatOfCompact 8509121 3 24 [2,2,2,2,2,2,5,26591]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime26591 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68072969 : IsPrimeNat 68072969 :=
  primeNatOfCompact 68072969 3 27 [2,2,2,8509121]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime8509121 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw664 : intervalExcluded (runQ 68072969 1361 3) 68521803813052710292337776599631113431265804176482600589259582897832722353443467185930452861618869318469671856139487237141673643262870106480155859967144077086771151081513066110618839991387846050539347158527639459141150638686215435178125354564355403269186133292848229287424424522977595511226940643797148699773634928959688017350779444956732945409393970966140233821411728293469746741237246076573880672598431589421820149770 :=
  replay_one_prime 68072969 1361 3 3 3 1391 24 68521803813052710292337776599631113431265804176482600589259582897832722353443467185930452861618869318469671856139487237141673643262870106480155859967144077086771151081513066110618839991387846050539347158527639459141150638686215435178125354564355403269186133292848229287424424522977595511226940643797148699773634928959688017350779444956732945409393970966140233821411728293469746741237246076573880672598431589421820149770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68072969.2 (lucasChecks_of_half (68072969) (runP 68072969 1361) 3 1391 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68072969 1361) (runQ 68072969 1361 3) 3 1391 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain664 : intervalExcluded (runQ 116063459 497 3) 68521803813052710292337776599631113431265804176482600589259582897832722353443467185930452861618869318469671856139487237141673643262870106480155859967144077086771151081513066110618839991387846050539347158527639459141150638686215435178125354564355403269186133292848229287424424522977595511226940643797148699773634928959688017350779444956732945409393970966140233821411728293469746741237246076573880672598431589421820149770 :=
  intervalExcluded_join _ 27481271898161279307367112938725069871156079367012754350271995638226644095972344983426393474942251183747456927444200967809651303874661087518236685018325068437255818014876578770115425929271387034438361223651475933292705992067169604412341605922879295143337432567170269944421250153924603279977802663417840851826822372300318305783315967077371467729037514429735918774231783104268989133682039272048647327689739903377877237770 _ _ midreplayChain663 rw664 (by decide +kernel)
private theorem smallPrime191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime383 : IsPrimeNat 383 :=
  primeNatOfCompact 383 5 9 [2,191]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime191 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime96517 : IsPrimeNat 96517 :=
  primeNatOfCompact 96517 2 17 [2,2,3,3,7,383]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime383 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime139 : IsPrimeNat 139 :=
  primeNatOfCompact 139 2 8 [2,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80495179 : IsPrimeNat 80495179 :=
  primeNatOfCompact 80495179 3 27 [2,3,139,96517]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime139 (PrimeFactors.cons smallPrime96517 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw665 : intervalExcluded (runQ 80495179 1362 3) 162051837737077707053349521330539227975176023357080679845709553312604411242816018719915039540792560864146361594165527703718475046211863427754097397924694502567955933825728619164916909261857614180530536168293870499787664819702846699318376940488558834734248861210260349782136621687503336711105081864280863797137921311681362707738106654678536665439886894736154700717002400811464879547726464065372621883598206092928425656330 :=
  replay_one_prime 80495179 1362 3 3 3 1392 24 162051837737077707053349521330539227975176023357080679845709553312604411242816018719915039540792560864146361594165527703718475046211863427754097397924694502567955933825728619164916909261857614180530536168293870499787664819702846699318376940488558834734248861210260349782136621687503336711105081864280863797137921311681362707738106654678536665439886894736154700717002400811464879547726464065372621883598206092928425656330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80495179.2 (lucasChecks_of_half (80495179) (runP 80495179 1362) 3 1392 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80495179 1362) (runQ 80495179 1362 3) 3 1392 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain665 : intervalExcluded (runQ 116063459 497 3) 162051837737077707053349521330539227975176023357080679845709553312604411242816018719915039540792560864146361594165527703718475046211863427754097397924694502567955933825728619164916909261857614180530536168293870499787664819702846699318376940488558834734248861210260349782136621687503336711105081864280863797137921311681362707738106654678536665439886894736154700717002400811464879547726464065372621883598206092928425656330 :=
  intervalExcluded_join _ 68521803813052710292337776599631113431265804176482600589259582897832722353443467185930452861618869318469671856139487237141673643262870106480155859967144077086771151081513066110618839991387846050539347158527639459141150638686215435178125354564355403269186133292848229287424424522977595511226940643797148699773634928959688017350779444956732945409393970966140233821411728293469746741237246076573880672598431589421820149770 _ _ midreplayChain664 rw665 (by decide +kernel)
private theorem smallPrime285091 : IsPrimeNat 285091 :=
  primeNatOfCompact 285091 3 19 [2,3,5,13,17,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime43 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime96930941 : IsPrimeNat 96930941 :=
  primeNatOfCompact 96930941 2 27 [2,2,5,17,285091]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime285091 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw666 : intervalExcluded (runQ 96930941 1361 5) 390280196100545418621989928228341212957544614805808663655853521743964635261377235632831631388538953627557744571230153052594640116629454477408893702478556766025425823632533448153113124987608859172392641055615497968556816332227605107721403673982935240995096788226011263590621936022546303500915520294371378841195242749263997025793623232923119817749344110169465474747808621182504715295130421971215288677458971362731816386630 :=
  replay_one_prime 96930941 1361 5 3 3 1393 96 390280196100545418621989928228341212957544614805808663655853521743964635261377235632831631388538953627557744571230153052594640116629454477408893702478556766025425823632533448153113124987608859172392641055615497968556816332227605107721403673982935240995096788226011263590621936022546303500915520294371378841195242749263997025793623232923119817749344110169465474747808621182504715295130421971215288677458971362731816386630
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime96930941.2 (lucasChecks_of_half (96930941) (runP 96930941 1361) 3 1393 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 96930941 1361) (runQ 96930941 1361 5) 3 1393 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain666 : intervalExcluded (runQ 116063459 497 3) 390280196100545418621989928228341212957544614805808663655853521743964635261377235632831631388538953627557744571230153052594640116629454477408893702478556766025425823632533448153113124987608859172392641055615497968556816332227605107721403673982935240995096788226011263590621936022546303500915520294371378841195242749263997025793623232923119817749344110169465474747808621182504715295130421971215288677458971362731816386630 :=
  intervalExcluded_join _ 162051837737077707053349521330539227975176023357080679845709553312604411242816018719915039540792560864146361594165527703718475046211863427754097397924694502567955933825728619164916909261857614180530536168293870499787664819702846699318376940488558834734248861210260349782136621687503336711105081864280863797137921311681362707738106654678536665439886894736154700717002400811464879547726464065372621883598206092928425656330 _ _ midreplayChain665 rw666 (by decide +kernel)
private theorem smallPrime37171 : IsPrimeNat 37171 :=
  primeNatOfCompact 37171 3 16 [2,3,3,5,7,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime119764963 : IsPrimeNat 119764963 :=
  primeNatOfCompact 119764963 2 27 [2,3,3,179,37171]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime179 (PrimeFactors.cons smallPrime37171 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw667 : intervalExcluded (runQ 119764963 1362 5) 964437005633001465261378918020406733103632025259445831395008158748518081865878924142671057293831624006686761844947531146496021895969054921215723886313604638924010462801447352385034862066496403398246495461094740768704231839181976646752349702715262029059923188475124256175622669643300485539987025488200662266855144295805833165826448174623164481964885508100327970878746216793741710908322432721600961523528233142307688284230 :=
  replay_one_prime 119764963 1362 5 3 3 1394 96 964437005633001465261378918020406733103632025259445831395008158748518081865878924142671057293831624006686761844947531146496021895969054921215723886313604638924010462801447352385034862066496403398246495461094740768704231839181976646752349702715262029059923188475124256175622669643300485539987025488200662266855144295805833165826448174623164481964885508100327970878746216793741710908322432721600961523528233142307688284230
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime119764963.2 (lucasChecks_of_half (119764963) (runP 119764963 1362) 3 1394 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 119764963 1362) (runQ 119764963 1362 5) 3 1394 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain667 : intervalExcluded (runQ 116063459 497 3) 964437005633001465261378918020406733103632025259445831395008158748518081865878924142671057293831624006686761844947531146496021895969054921215723886313604638924010462801447352385034862066496403398246495461094740768704231839181976646752349702715262029059923188475124256175622669643300485539987025488200662266855144295805833165826448174623164481964885508100327970878746216793741710908322432721600961523528233142307688284230 :=
  intervalExcluded_join _ 390280196100545418621989928228341212957544614805808663655853521743964635261377235632831631388538953627557744571230153052594640116629454477408893702478556766025425823632533448153113124987608859172392641055615497968556816332227605107721403673982935240995096788226011263590621936022546303500915520294371378841195242749263997025793623232923119817749344110169465474747808621182504715295130421971215288677458971362731816386630 _ _ midreplayChain666 rw667 (by decide +kernel)
private theorem smallPrime2161 : IsPrimeNat 2161 :=
  primeNatOfCompact 2161 23 12 [2,2,2,2,3,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime319829 : IsPrimeNat 319829 :=
  primeNatOfCompact 319829 2 19 [2,2,37,2161]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime2161 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74839987 : IsPrimeNat 74839987 :=
  primeNatOfCompact 74839987 2 27 [2,3,3,13,319829]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime319829 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw668 : intervalExcluded (runQ 74839987 1368 1) 2410670070975357172903482626274307140734917287060009283309563664813490720691236365226831425586349955148379252437892683077465898745229501643350260955611856168659698480395282330899410976200222563117112090390038008191033122690126501283259259854509004439184380615438485098703475416696280463090238401950847885869353277551840690124193341107447972400045371061742554541140775718893440023047027837571927962925462705232189702799355 :=
  replay_one_prime 74839987 1368 1 3 2 1396 6 2410670070975357172903482626274307140734917287060009283309563664813490720691236365226831425586349955148379252437892683077465898745229501643350260955611856168659698480395282330899410976200222563117112090390038008191033122690126501283259259854509004439184380615438485098703475416696280463090238401950847885869353277551840690124193341107447972400045371061742554541140775718893440023047027837571927962925462705232189702799355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime74839987.2 (lucasChecks_of_half (74839987) (runP 74839987 1368) 3 1396 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74839987 1368) (runQ 74839987 1368 1) 2 1396 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain668 : intervalExcluded (runQ 116063459 497 3) 2410670070975357172903482626274307140734917287060009283309563664813490720691236365226831425586349955148379252437892683077465898745229501643350260955611856168659698480395282330899410976200222563117112090390038008191033122690126501283259259854509004439184380615438485098703475416696280463090238401950847885869353277551840690124193341107447972400045371061742554541140775718893440023047027837571927962925462705232189702799355 :=
  intervalExcluded_join _ 964437005633001465261378918020406733103632025259445831395008158748518081865878924142671057293831624006686761844947531146496021895969054921215723886313604638924010462801447352385034862066496403398246495461094740768704231839181976646752349702715262029059923188475124256175622669643300485539987025488200662266855144295805833165826448174623164481964885508100327970878746216793741710908322432721600961523528233142307688284230 _ _ midreplayChain667 rw668 (by decide +kernel)
private theorem smallPrime2551 : IsPrimeNat 2551 :=
  primeNatOfCompact 2551 6 12 [2,3,5,5,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime271 : IsPrimeNat 271 :=
  primeNatOfCompact 271 6 9 [2,3,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89871731 : IsPrimeNat 89871731 :=
  primeNatOfCompact 89871731 2 27 [2,5,13,271,2551]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime271 (PrimeFactors.cons smallPrime2551 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw669 : intervalExcluded (runQ 89871731 1365 5) 5789714852527919532431299849148772929730937252298211520723537683444338471650427429205286950748480499895255333517879564046590959822173761333102118026358066523995389052411075039648118894288792549699176705746386111796634208781918823136626974692112984574307435784891357071940357002318587427851940551138697456501942441655083800527540458926049954338776193957813254376279681302983734067615919980525277296892506336089012028047430 :=
  replay_one_prime 89871731 1365 5 3 3 1397 96 5789714852527919532431299849148772929730937252298211520723537683444338471650427429205286950748480499895255333517879564046590959822173761333102118026358066523995389052411075039648118894288792549699176705746386111796634208781918823136626974692112984574307435784891357071940357002318587427851940551138697456501942441655083800527540458926049954338776193957813254376279681302983734067615919980525277296892506336089012028047430
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime89871731.2 (lucasChecks_of_half (89871731) (runP 89871731 1365) 3 1397 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 89871731 1365) (runQ 89871731 1365 5) 3 1397 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain669 : intervalExcluded (runQ 116063459 497 3) 5789714852527919532431299849148772929730937252298211520723537683444338471650427429205286950748480499895255333517879564046590959822173761333102118026358066523995389052411075039648118894288792549699176705746386111796634208781918823136626974692112984574307435784891357071940357002318587427851940551138697456501942441655083800527540458926049954338776193957813254376279681302983734067615919980525277296892506336089012028047430 :=
  intervalExcluded_join _ 2410670070975357172903482626274307140734917287060009283309563664813490720691236365226831425586349955148379252437892683077465898745229501643350260955611856168659698480395282330899410976200222563117112090390038008191033122690126501283259259854509004439184380615438485098703475416696280463090238401950847885869353277551840690124193341107447972400045371061742554541140775718893440023047027837571927962925462705232189702799355 _ _ midreplayChain668 rw669 (by decide +kernel)
private theorem smallPrime197 : IsPrimeNat 197 :=
  primeNatOfCompact 197 2 8 [2,2,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11821 : IsPrimeNat 11821 :=
  primeNatOfCompact 11821 2 14 [2,2,3,5,197]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime197 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime110786413 : IsPrimeNat 110786413 :=
  primeNatOfCompact 110786413 2 27 [2,2,3,11,71,11821]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime11821 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw670 : intervalExcluded (runQ 110786413 1370 1) 14274160153973048262544333973374423070506822513748953176304925174282617176519122454611788481277429045710540817769817925655077842373498934404912748789557633952968538720058524412230312432633160535926386380224469138999138437959804861719828484113229708498923933485512881569009839194625259512551567272024600409623215795040790245263078668347690036147335391556626494179901312379100255556378840334953052758114936576776830776770555 :=
  replay_one_prime 110786413 1370 1 3 2 1398 6 14274160153973048262544333973374423070506822513748953176304925174282617176519122454611788481277429045710540817769817925655077842373498934404912748789557633952968538720058524412230312432633160535926386380224469138999138437959804861719828484113229708498923933485512881569009839194625259512551567272024600409623215795040790245263078668347690036147335391556626494179901312379100255556378840334953052758114936576776830776770555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime110786413.2 (lucasChecks_of_half (110786413) (runP 110786413 1370) 3 1398 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 110786413 1370) (runQ 110786413 1370 1) 2 1398 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain670 : intervalExcluded (runQ 116063459 497 3) 14274160153973048262544333973374423070506822513748953176304925174282617176519122454611788481277429045710540817769817925655077842373498934404912748789557633952968538720058524412230312432633160535926386380224469138999138437959804861719828484113229708498923933485512881569009839194625259512551567272024600409623215795040790245263078668347690036147335391556626494179901312379100255556378840334953052758114936576776830776770555 :=
  intervalExcluded_join _ 5789714852527919532431299849148772929730937252298211520723537683444338471650427429205286950748480499895255333517879564046590959822173761333102118026358066523995389052411075039648118894288792549699176705746386111796634208781918823136626974692112984574307435784891357071940357002318587427851940551138697456501942441655083800527540458926049954338776193957813254376279681302983734067615919980525277296892506336089012028047430 _ _ midreplayChain669 rw670 (by decide +kernel)
private theorem smallPrime47653 : IsPrimeNat 47653 :=
  primeNatOfCompact 47653 13 16 [2,2,3,11,19,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime69192157 : IsPrimeNat 69192157 :=
  primeNatOfCompact 69192157 5 27 [2,2,3,11,11,47653]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime47653 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw671 : intervalExcluded (runQ 69192157 1370 3) 35659966007450654771196347904003603794950203250734446172945018538770280794220057810942005772759857513832997438703521587014121448872196662190964680318646358521322637178581401324704772163633660283162075727215869473354398058326866406676842673327986375640550042423962748105052742454953009891500377876914847289257893317128777517304814102923047055181472679117883337396448347890485393771060610904840983129177463870606047298191370 :=
  replay_one_prime 69192157 1370 3 3 3 1400 24 35659966007450654771196347904003603794950203250734446172945018538770280794220057810942005772759857513832997438703521587014121448872196662190964680318646358521322637178581401324704772163633660283162075727215869473354398058326866406676842673327986375640550042423962748105052742454953009891500377876914847289257893317128777517304814102923047055181472679117883337396448347890485393771060610904840983129177463870606047298191370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime69192157.2 (lucasChecks_of_half (69192157) (runP 69192157 1370) 3 1400 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69192157 1370) (runQ 69192157 1370 3) 3 1400 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain671 : intervalExcluded (runQ 116063459 497 3) 35659966007450654771196347904003603794950203250734446172945018538770280794220057810942005772759857513832997438703521587014121448872196662190964680318646358521322637178581401324704772163633660283162075727215869473354398058326866406676842673327986375640550042423962748105052742454953009891500377876914847289257893317128777517304814102923047055181472679117883337396448347890485393771060610904840983129177463870606047298191370 :=
  intervalExcluded_join _ 14274160153973048262544333973374423070506822513748953176304925174282617176519122454611788481277429045710540817769817925655077842373498934404912748789557633952968538720058524412230312432633160535926386380224469138999138437959804861719828484113229708498923933485512881569009839194625259512551567272024600409623215795040790245263078668347690036147335391556626494179901312379100255556378840334953052758114936576776830776770555 _ _ midreplayChain670 rw671 (by decide +kernel)
#print axioms midreplayChain671
end Erdos287
