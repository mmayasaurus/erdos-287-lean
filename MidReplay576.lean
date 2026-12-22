module

public import CompactPrime
public import MidReplay528

@[expose] public section

namespace Erdos287
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime193 : IsPrimeNat 193 :=
  primeNatOfCompact 193 5 8 [2,2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime773 : IsPrimeNat 773 :=
  primeNatOfCompact 773 2 10 [2,2,193]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime193 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime134503 : IsPrimeNat 134503 :=
  primeNatOfCompact 134503 6 18 [2,3,29,773]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime773 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime353 : IsPrimeNat 353 :=
  primeNatOfCompact 353 3 9 [2,2,2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime94959119 : IsPrimeNat 94959119 :=
  primeNatOfCompact 94959119 13 27 [2,353,134503]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime353 (PrimeFactors.cons smallPrime134503 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw528 : intervalExcluded (runQ 94959119 1187 1) 997956323057855104275746868077031276335991589303043734540995557314318290397807116723690455610386742955685496324765261974026600922982792310458276523959724313384329714749691384961452113995700439695797089135589510828936142857375123982073928765542893937645197692655828994248902060029363700293328553091648492041051644542292479953109873587899967791058794542327568437084155 :=
  replay_one_prime 94959119 1187 1 3 2 1215 6 997956323057855104275746868077031276335991589303043734540995557314318290397807116723690455610386742955685496324765261974026600922982792310458276523959724313384329714749691384961452113995700439695797089135589510828936142857375123982073928765542893937645197692655828994248902060029363700293328553091648492041051644542292479953109873587899967791058794542327568437084155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime94959119.2 (lucasChecks_of_half (94959119) (runP 94959119 1187) 3 1215 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 94959119 1187) (runQ 94959119 1187 1) 2 1215 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain528 : intervalExcluded (runQ 116063459 497 3) 997956323057855104275746868077031276335991589303043734540995557314318290397807116723690455610386742955685496324765261974026600922982792310458276523959724313384329714749691384961452113995700439695797089135589510828936142857375123982073928765542893937645197692655828994248902060029363700293328553091648492041051644542292479953109873587899967791058794542327568437084155 :=
  intervalExcluded_join _ 402509244757560686323228159178792244484853296634458804119844110503651605969302176651573406605134359936487461530035228633273195295517877662799725384130768939510142339207065814904840902024119737204864218864763197814494594851807109991461630443804931119785028954513203280141323960770733619497897734523746158113587427581525419824887159541852202617225448079654924331253770 _ _ midreplayChain527 rw528 (by decide +kernel)
private theorem smallPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1067777 : IsPrimeNat 1067777 :=
  primeNatOfCompact 1067777 3 21 [2,2,2,2,2,2,2,2,43,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime97 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19219987 : IsPrimeNat 19219987 :=
  primeNatOfCompact 19219987 2 25 [2,3,3,1067777]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1067777 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime115319923 : IsPrimeNat 115319923 :=
  primeNatOfCompact 115319923 2 27 [2,3,19219987]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19219987 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw529 : intervalExcluded (runQ 115319923 1188 1) 2423869293319685814908120611231332187394414899891281155060001094004026554757037206072394071322938815341588075356695611380294621696945283150047770419094622453704709962853517518154691720637622955132628468104054734298884600355854170882276589898646628810581340781749415032335142629053405595661049175408426357562146053348294838996382732504002233158194744310844657961533435 :=
  replay_one_prime 115319923 1188 1 3 2 1216 6 2423869293319685814908120611231332187394414899891281155060001094004026554757037206072394071322938815341588075356695611380294621696945283150047770419094622453704709962853517518154691720637622955132628468104054734298884600355854170882276589898646628810581340781749415032335142629053405595661049175408426357562146053348294838996382732504002233158194744310844657961533435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime115319923.2 (lucasChecks_of_half (115319923) (runP 115319923 1188) 3 1216 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 115319923 1188) (runQ 115319923 1188 1) 2 1216 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain529 : intervalExcluded (runQ 116063459 497 3) 2423869293319685814908120611231332187394414899891281155060001094004026554757037206072394071322938815341588075356695611380294621696945283150047770419094622453704709962853517518154691720637622955132628468104054734298884600355854170882276589898646628810581340781749415032335142629053405595661049175408426357562146053348294838996382732504002233158194744310844657961533435 :=
  intervalExcluded_join _ 997956323057855104275746868077031276335991589303043734540995557314318290397807116723690455610386742955685496324765261974026600922982792310458276523959724313384329714749691384961452113995700439695797089135589510828936142857375123982073928765542893937645197692655828994248902060029363700293328553091648492041051644542292479953109873587899967791058794542327568437084155 _ _ midreplayChain528 rw529 (by decide +kernel)
private theorem smallPrime1747 : IsPrimeNat 1747 :=
  primeNatOfCompact 1747 2 11 [2,3,3,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime97 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80363 : IsPrimeNat 80363 :=
  primeNatOfCompact 80363 2 17 [2,23,1747]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime1747 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime69433633 : IsPrimeNat 69433633 :=
  primeNatOfCompact 69433633 5 27 [2,2,2,2,2,3,3,3,80363]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime80363 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw530 : intervalExcluded (runQ 69433633 1188 3) 5837605387659803295138737657324727738523759867886243927521602973691686572675027732502942492586047189292091222138368828889696715970909415585423199554084759759129992548892519399778777242468024827212359182018848286370127584995354112491361235040510293144095537853868389465360341120184386579213226871136960464966554782059087050436859101136238604262214945079629506894888970 :=
  replay_one_prime 69433633 1188 3 3 3 1218 24 5837605387659803295138737657324727738523759867886243927521602973691686572675027732502942492586047189292091222138368828889696715970909415585423199554084759759129992548892519399778777242468024827212359182018848286370127584995354112491361235040510293144095537853868389465360341120184386579213226871136960464966554782059087050436859101136238604262214945079629506894888970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime69433633.2 (lucasChecks_of_half (69433633) (runP 69433633 1188) 3 1218 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69433633 1188) (runQ 69433633 1188 3) 3 1218 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain530 : intervalExcluded (runQ 116063459 497 3) 5837605387659803295138737657324727738523759867886243927521602973691686572675027732502942492586047189292091222138368828889696715970909415585423199554084759759129992548892519399778777242468024827212359182018848286370127584995354112491361235040510293144095537853868389465360341120184386579213226871136960464966554782059087050436859101136238604262214945079629506894888970 :=
  intervalExcluded_join _ 2423869293319685814908120611231332187394414899891281155060001094004026554757037206072394071322938815341588075356695611380294621696945283150047770419094622453704709962853517518154691720637622955132628468104054734298884600355854170882276589898646628810581340781749415032335142629053405595661049175408426357562146053348294838996382732504002233158194744310844657961533435 _ _ midreplayChain529 rw530 (by decide +kernel)
private theorem smallPrime641 : IsPrimeNat 641 :=
  primeNatOfCompact 641 3 10 [2,2,2,2,2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1283 : IsPrimeNat 1283 :=
  primeNatOfCompact 1283 2 11 [2,641]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime641 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7699 : IsPrimeNat 7699 :=
  primeNatOfCompact 7699 3 13 [2,3,1283]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1283 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime139 : IsPrimeNat 139 :=
  primeNatOfCompact 139 2 8 [2,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime10701611 : IsPrimeNat 10701611 :=
  primeNatOfCompact 10701611 2 24 [2,5,139,7699]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime139 (PrimeFactors.cons smallPrime7699 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85612889 : IsPrimeNat 85612889 :=
  primeNatOfCompact 85612889 3 27 [2,2,2,10701611]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime10701611 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw531 : intervalExcluded (runQ 85612889 1191 1) 14395739945784507898889490246222949412238177928324726029929358312238574143721316795700323150054745974926180065467883934253983172336149975778156571511927311475983484506972646420607346892395536773407086046565083358056345571030261865986946783396055863310592210771357236856860542766773605170257235407816436742826636862537318509327841731519840521789085557059744148341391355 :=
  replay_one_prime 85612889 1191 1 3 2 1219 6 14395739945784507898889490246222949412238177928324726029929358312238574143721316795700323150054745974926180065467883934253983172336149975778156571511927311475983484506972646420607346892395536773407086046565083358056345571030261865986946783396055863310592210771357236856860542766773605170257235407816436742826636862537318509327841731519840521789085557059744148341391355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85612889.2 (lucasChecks_of_half (85612889) (runP 85612889 1191) 3 1219 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 85612889 1191) (runQ 85612889 1191 1) 2 1219 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain531 : intervalExcluded (runQ 116063459 497 3) 14395739945784507898889490246222949412238177928324726029929358312238574143721316795700323150054745974926180065467883934253983172336149975778156571511927311475983484506972646420607346892395536773407086046565083358056345571030261865986946783396055863310592210771357236856860542766773605170257235407816436742826636862537318509327841731519840521789085557059744148341391355 :=
  intervalExcluded_join _ 5837605387659803295138737657324727738523759867886243927521602973691686572675027732502942492586047189292091222138368828889696715970909415585423199554084759759129992548892519399778777242468024827212359182018848286370127584995354112491361235040510293144095537853868389465360341120184386579213226871136960464966554782059087050436859101136238604262214945079629506894888970 _ _ midreplayChain530 rw531 (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime33151 : IsPrimeNat 33151 :=
  primeNatOfCompact 33151 3 16 [2,3,5,5,13,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime263 : IsPrimeNat 263 :=
  primeNatOfCompact 263 5 9 [2,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime131 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime104624557 : IsPrimeNat 104624557 :=
  primeNatOfCompact 104624557 2 27 [2,2,3,263,33151]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime263 (PrimeFactors.cons smallPrime33151 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw532 : intervalExcluded (runQ 104624557 1190 3) 35185073932382030850151866945335696018594343761443495103353604962734723228379715143284227082474049517805308428543004882097603665521072330624197521732369414128187829425038478560714832075394855643638559102537778347947527770215841713340094737262920779279467218063482922411206254183368178598226555129742416040574446904667283100476280129417808837237858515496982097019535370 :=
  replay_one_prime 104624557 1190 3 3 3 1220 24 35185073932382030850151866945335696018594343761443495103353604962734723228379715143284227082474049517805308428543004882097603665521072330624197521732369414128187829425038478560714832075394855643638559102537778347947527770215841713340094737262920779279467218063482922411206254183368178598226555129742416040574446904667283100476280129417808837237858515496982097019535370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime104624557.2 (lucasChecks_of_half (104624557) (runP 104624557 1190) 3 1220 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 104624557 1190) (runQ 104624557 1190 3) 3 1220 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain532 : intervalExcluded (runQ 116063459 497 3) 35185073932382030850151866945335696018594343761443495103353604962734723228379715143284227082474049517805308428543004882097603665521072330624197521732369414128187829425038478560714832075394855643638559102537778347947527770215841713340094737262920779279467218063482922411206254183368178598226555129742416040574446904667283100476280129417808837237858515496982097019535370 :=
  intervalExcluded_join _ 14395739945784507898889490246222949412238177928324726029929358312238574143721316795700323150054745974926180065467883934253983172336149975778156571511927311475983484506972646420607346892395536773407086046565083358056345571030261865986946783396055863310592210771357236856860542766773605170257235407816436742826636862537318509327841731519840521789085557059744148341391355 _ _ midreplayChain531 rw532 (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime89 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3581 : IsPrimeNat 3581 :=
  primeNatOfCompact 3581 2 12 [2,2,5,179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime179 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime521 : IsPrimeNat 521 :=
  primeNatOfCompact 521 3 10 [2,2,2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime130599071 : IsPrimeNat 130599071 :=
  primeNatOfCompact 130599071 7 27 [2,5,7,521,3581]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime521 (PrimeFactors.cons smallPrime3581 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw533 : intervalExcluded (runQ 130599071 1193 1) 87840524259240783138956068066820100049108356484590249294743103048630246015158977121548088292964552263449416366679312604409145933936843857858820782557765212118520232996857314087031673930386536408241190996297888164933628030308226724348561489986075382292791319614290719362732724129723154304786597040972780495395953209883081980766749481916097479846046624662792410664796155 :=
  replay_one_prime 130599071 1193 1 3 2 1221 6 87840524259240783138956068066820100049108356484590249294743103048630246015158977121548088292964552263449416366679312604409145933936843857858820782557765212118520232996857314087031673930386536408241190996297888164933628030308226724348561489986075382292791319614290719362732724129723154304786597040972780495395953209883081980766749481916097479846046624662792410664796155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime130599071.2 (lucasChecks_of_half (130599071) (runP 130599071 1193) 3 1221 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 130599071 1193) (runQ 130599071 1193 1) 2 1221 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain533 : intervalExcluded (runQ 116063459 497 3) 87840524259240783138956068066820100049108356484590249294743103048630246015158977121548088292964552263449416366679312604409145933936843857858820782557765212118520232996857314087031673930386536408241190996297888164933628030308226724348561489986075382292791319614290719362732724129723154304786597040972780495395953209883081980766749481916097479846046624662792410664796155 :=
  intervalExcluded_join _ 35185073932382030850151866945335696018594343761443495103353604962734723228379715143284227082474049517805308428543004882097603665521072330624197521732369414128187829425038478560714832075394855643638559102537778347947527770215841713340094737262920779279467218063482922411206254183368178598226555129742416040574446904667283100476280129417808837237858515496982097019535370 _ _ midreplayChain532 rw533 (by decide +kernel)
private theorem smallPrime113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2,2,2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3617 : IsPrimeNat 3617 :=
  primeNatOfCompact 3617 3 12 [2,2,2,2,2,113]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime113 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime953 : IsPrimeNat 953 :=
  primeNatOfCompact 953 3 10 [2,2,2,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75834023 : IsPrimeNat 75834023 :=
  primeNatOfCompact 75834023 5 27 [2,11,953,3617]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime953 (PrimeFactors.cons smallPrime3617 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw534 : intervalExcluded (runQ 75834023 1193 3) 204022901112591329569185271211272276323815021169472671381966637593653210436978505603365326334203544052196974665687642622418135705253924743898815206039668258418032455224709415710749855565678043785561073939358939726332495627747268202343138322891081215134381152399789230992003572353315764923985892980719955610153095494077364952782894997679223012448140192168765638909624330 :=
  replay_one_prime 75834023 1193 3 3 3 1223 24 204022901112591329569185271211272276323815021169472671381966637593653210436978505603365326334203544052196974665687642622418135705253924743898815206039668258418032455224709415710749855565678043785561073939358939726332495627747268202343138322891081215134381152399789230992003572353315764923985892980719955610153095494077364952782894997679223012448140192168765638909624330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75834023.2 (lucasChecks_of_half (75834023) (runP 75834023 1193) 3 1223 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75834023 1193) (runQ 75834023 1193 3) 3 1223 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain534 : intervalExcluded (runQ 116063459 497 3) 204022901112591329569185271211272276323815021169472671381966637593653210436978505603365326334203544052196974665687642622418135705253924743898815206039668258418032455224709415710749855565678043785561073939358939726332495627747268202343138322891081215134381152399789230992003572353315764923985892980719955610153095494077364952782894997679223012448140192168765638909624330 :=
  intervalExcluded_join _ 87840524259240783138956068066820100049108356484590249294743103048630246015158977121548088292964552263449416366679312604409145933936843857858820782557765212118520232996857314087031673930386536408241190996297888164933628030308226724348561489986075382292791319614290719362732724129723154304786597040972780495395953209883081980766749481916097479846046624662792410664796155 _ _ midreplayChain533 rw534 (by decide +kernel)
private theorem smallPrime1297 : IsPrimeNat 1297 :=
  primeNatOfCompact 1297 10 11 [2,2,2,2,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime137483 : IsPrimeNat 137483 :=
  primeNatOfCompact 137483 2 18 [2,53,1297]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime1297 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89913883 : IsPrimeNat 89913883 :=
  primeNatOfCompact 89913883 2 27 [2,3,109,137483]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime109 (PrimeFactors.cons smallPrime137483 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw535 : intervalExcluded (runQ 89913883 1196 1) 483806358524803744981277463837401946472579304597211965039375441350358962383015450105708735992297187189833900096388208582786579339996873823078673652180410503771182896871428306347791263971298857363898932054227659834359889649301064423684901037552627219080559031248541782890114721730062200430294235481057765971258020699819641252919464531708015265711793262141978407537213435 :=
  replay_one_prime 89913883 1196 1 3 2 1224 6 483806358524803744981277463837401946472579304597211965039375441350358962383015450105708735992297187189833900096388208582786579339996873823078673652180410503771182896871428306347791263971298857363898932054227659834359889649301064423684901037552627219080559031248541782890114721730062200430294235481057765971258020699819641252919464531708015265711793262141978407537213435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime89913883.2 (lucasChecks_of_half (89913883) (runP 89913883 1196) 3 1224 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 89913883 1196) (runQ 89913883 1196 1) 2 1224 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain535 : intervalExcluded (runQ 116063459 497 3) 483806358524803744981277463837401946472579304597211965039375441350358962383015450105708735992297187189833900096388208582786579339996873823078673652180410503771182896871428306347791263971298857363898932054227659834359889649301064423684901037552627219080559031248541782890114721730062200430294235481057765971258020699819641252919464531708015265711793262141978407537213435 :=
  intervalExcluded_join _ 204022901112591329569185271211272276323815021169472671381966637593653210436978505603365326334203544052196974665687642622418135705253924743898815206039668258418032455224709415710749855565678043785561073939358939726332495627747268202343138322891081215134381152399789230992003572353315764923985892980719955610153095494077364952782894997679223012448140192168765638909624330 _ _ midreplayChain534 rw535 (by decide +kernel)
private theorem smallPrime173 : IsPrimeNat 173 :=
  primeNatOfCompact 173 2 8 [2,2,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime347 : IsPrimeNat 347 :=
  primeNatOfCompact 347 2 9 [2,173]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime173 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2083 : IsPrimeNat 2083 :=
  primeNatOfCompact 2083 2 12 [2,3,347]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime347 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime33329 : IsPrimeNat 33329 :=
  primeNatOfCompact 33329 3 16 [2,2,2,2,2083]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2083 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime163 : IsPrimeNat 163 :=
  primeNatOfCompact 163 2 8 [2,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime108652541 : IsPrimeNat 108652541 :=
  primeNatOfCompact 108652541 2 27 [2,2,5,163,33329]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime163 (PrimeFactors.cons smallPrime33329 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw536 : intervalExcluded (runQ 108652541 1197 1) 1169269715682881550528338184926777821898576625113611465698379565160431843990945066764472239986815958450556575638329929204765201965279672615938126823399491970730017394996090554425592999205325654170317183051213237748543039096112877777463244047943727857440355955835039784805674298316738788042393009824062067046098251938824669908608517991141611105514740401065874482276597755 :=
  replay_one_prime 108652541 1197 1 3 2 1225 6 1169269715682881550528338184926777821898576625113611465698379565160431843990945066764472239986815958450556575638329929204765201965279672615938126823399491970730017394996090554425592999205325654170317183051213237748543039096112877777463244047943727857440355955835039784805674298316738788042393009824062067046098251938824669908608517991141611105514740401065874482276597755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime108652541.2 (lucasChecks_of_half (108652541) (runP 108652541 1197) 3 1225 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 108652541 1197) (runQ 108652541 1197 1) 2 1225 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain536 : intervalExcluded (runQ 116063459 497 3) 1169269715682881550528338184926777821898576625113611465698379565160431843990945066764472239986815958450556575638329929204765201965279672615938126823399491970730017394996090554425592999205325654170317183051213237748543039096112877777463244047943727857440355955835039784805674298316738788042393009824062067046098251938824669908608517991141611105514740401065874482276597755 :=
  intervalExcluded_join _ 483806358524803744981277463837401946472579304597211965039375441350358962383015450105708735992297187189833900096388208582786579339996873823078673652180410503771182896871428306347791263971298857363898932054227659834359889649301064423684901037552627219080559031248541782890114721730062200430294235481057765971258020699819641252919464531708015265711793262141978407537213435 _ _ midreplayChain535 rw536 (by decide +kernel)
private theorem smallPrime431 : IsPrimeNat 431 :=
  primeNatOfCompact 431 7 9 [2,5,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime863 : IsPrimeNat 863 :=
  primeNatOfCompact 863 5 10 [2,431]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime431 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5179 : IsPrimeNat 5179 :=
  primeNatOfCompact 5179 2 13 [2,3,863]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime863 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime435037 : IsPrimeNat 435037 :=
  primeNatOfCompact 435037 2 19 [2,2,3,7,5179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime5179 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime66995699 : IsPrimeNat 66995699 :=
  primeNatOfCompact 66995699 2 26 [2,7,11,435037]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime435037 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw537 : intervalExcluded (runQ 66995699 1199 1) 2883910167244258440742764994610139637536600201721830124851933730118255716818709814379306088534551103438988867234546674787615278561781096215538423433071796114697218380191299491506237170146521901361613429003081802238452099737949448585936576735911940079707440917372806553170835784947337347786940807058599953079356611137871649001618610288022920476388040956095029788079554555 :=
  replay_one_prime 66995699 1199 1 3 2 1226 6 2883910167244258440742764994610139637536600201721830124851933730118255716818709814379306088534551103438988867234546674787615278561781096215538423433071796114697218380191299491506237170146521901361613429003081802238452099737949448585936576735911940079707440917372806553170835784947337347786940807058599953079356611137871649001618610288022920476388040956095029788079554555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime66995699.2 (lucasChecks_of_half (66995699) (runP 66995699 1199) 3 1226 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 66995699 1199) (runQ 66995699 1199 1) 2 1226 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain537 : intervalExcluded (runQ 116063459 497 3) 2883910167244258440742764994610139637536600201721830124851933730118255716818709814379306088534551103438988867234546674787615278561781096215538423433071796114697218380191299491506237170146521901361613429003081802238452099737949448585936576735911940079707440917372806553170835784947337347786940807058599953079356611137871649001618610288022920476388040956095029788079554555 :=
  intervalExcluded_join _ 1169269715682881550528338184926777821898576625113611465698379565160431843990945066764472239986815958450556575638329929204765201965279672615938126823399491970730017394996090554425592999205325654170317183051213237748543039096112877777463244047943727857440355955835039784805674298316738788042393009824062067046098251938824669908608517991141611105514740401065874482276597755 _ _ midreplayChain536 rw537 (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime204613 : IsPrimeNat 204613 :=
  primeNatOfCompact 204613 2 18 [2,2,3,17,17,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime818453 : IsPrimeNat 818453 :=
  primeNatOfCompact 818453 2 20 [2,2,204613]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime204613 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83482207 : IsPrimeNat 83482207 :=
  primeNatOfCompact 83482207 5 27 [2,3,17,818453]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime818453 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw538 : intervalExcluded (runQ 83482207 1200 1) 7187183331016213524739393823845245991678821893219849199624739373433938146697832474199420097084194072499253436707032284439076595685859528473685908747466022531056775066690020317540635951250129107526851660552570058337730651930600548622890391454495755481429728260746605027369420217915215738454505395984094513683964579213668821975705280994741440579771099855863976833486684155 :=
  replay_one_prime 83482207 1200 1 3 2 1228 6 7187183331016213524739393823845245991678821893219849199624739373433938146697832474199420097084194072499253436707032284439076595685859528473685908747466022531056775066690020317540635951250129107526851660552570058337730651930600548622890391454495755481429728260746605027369420217915215738454505395984094513683964579213668821975705280994741440579771099855863976833486684155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83482207.2 (lucasChecks_of_half (83482207) (runP 83482207 1200) 3 1228 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83482207 1200) (runQ 83482207 1200 1) 2 1228 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain538 : intervalExcluded (runQ 116063459 497 3) 7187183331016213524739393823845245991678821893219849199624739373433938146697832474199420097084194072499253436707032284439076595685859528473685908747466022531056775066690020317540635951250129107526851660552570058337730651930600548622890391454495755481429728260746605027369420217915215738454505395984094513683964579213668821975705280994741440579771099855863976833486684155 :=
  intervalExcluded_join _ 2883910167244258440742764994610139637536600201721830124851933730118255716818709814379306088534551103438988867234546674787615278561781096215538423433071796114697218380191299491506237170146521901361613429003081802238452099737949448585936576735911940079707440917372806553170835784947337347786940807058599953079356611137871649001618610288022920476388040956095029788079554555 _ _ midreplayChain537 rw538 (by decide +kernel)
private theorem smallPrime613 : IsPrimeNat 613 :=
  primeNatOfCompact 613 2 10 [2,2,3,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6131 : IsPrimeNat 6131 :=
  primeNatOfCompact 6131 2 13 [2,5,613]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime613 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime12263 : IsPrimeNat 12263 :=
  primeNatOfCompact 12263 5 14 [2,6131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime6131 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime24527 : IsPrimeNat 24527 :=
  primeNatOfCompact 24527 5 15 [2,12263]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime12263 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101296511 : IsPrimeNat 101296511 :=
  primeNatOfCompact 101296511 7 27 [2,5,7,59,24527]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime59 (PrimeFactors.cons smallPrime24527 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw539 : intervalExcluded (runQ 101296511 1199 3) 17441718936570532077263189235293504468414441663565154185924399622381426098385170887944991057984610607888107779498012063290038587617484101025013338853935382265191921846711392684814346668693226255793978039620626680190152967525768687696161444073097763085682599754262111071586350757776948760296428886789305551790871281635565173201975164097947656746655717763466022018728591370 :=
  replay_one_prime 101296511 1199 3 3 3 1229 24 17441718936570532077263189235293504468414441663565154185924399622381426098385170887944991057984610607888107779498012063290038587617484101025013338853935382265191921846711392684814346668693226255793978039620626680190152967525768687696161444073097763085682599754262111071586350757776948760296428886789305551790871281635565173201975164097947656746655717763466022018728591370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime101296511.2 (lucasChecks_of_half (101296511) (runP 101296511 1199) 3 1229 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 101296511 1199) (runQ 101296511 1199 3) 3 1229 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain539 : intervalExcluded (runQ 116063459 497 3) 17441718936570532077263189235293504468414441663565154185924399622381426098385170887944991057984610607888107779498012063290038587617484101025013338853935382265191921846711392684814346668693226255793978039620626680190152967525768687696161444073097763085682599754262111071586350757776948760296428886789305551790871281635565173201975164097947656746655717763466022018728591370 :=
  intervalExcluded_join _ 7187183331016213524739393823845245991678821893219849199624739373433938146697832474199420097084194072499253436707032284439076595685859528473685908747466022531056775066690020317540635951250129107526851660552570058337730651930600548622890391454495755481429728260746605027369420217915215738454505395984094513683964579213668821975705280994741440579771099855863976833486684155 _ _ midreplayChain538 rw539 (by decide +kernel)
private theorem smallPrime251 : IsPrimeNat 251 :=
  primeNatOfCompact 251 6 8 [2,5,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime503 : IsPrimeNat 503 :=
  primeNatOfCompact 503 5 9 [2,251]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime251 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime126529651 : IsPrimeNat 126529651 :=
  primeNatOfCompact 126529651 2 27 [2,3,3,5,5,13,43,503]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime503 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw540 : intervalExcluded (runQ 126529651 1200 3) 43572963927343174941541991887334480907351682172957731484082475389590735916086336597062850975487468538516200708833267150965910252679348152489549813527796310665948273762038418364350422371067973786572940686078754800266490296346926412123381062122170791294324094611303456965285941146484361390989859534091343817369215574488459341960957964761116931745499968617198598605001195530 :=
  replay_one_prime 126529651 1200 3 3 3 1230 24 43572963927343174941541991887334480907351682172957731484082475389590735916086336597062850975487468538516200708833267150965910252679348152489549813527796310665948273762038418364350422371067973786572940686078754800266490296346926412123381062122170791294324094611303456965285941146484361390989859534091343817369215574488459341960957964761116931745499968617198598605001195530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime126529651.2 (lucasChecks_of_half (126529651) (runP 126529651 1200) 3 1230 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 126529651 1200) (runQ 126529651 1200 3) 3 1230 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain540 : intervalExcluded (runQ 116063459 497 3) 43572963927343174941541991887334480907351682172957731484082475389590735916086336597062850975487468538516200708833267150965910252679348152489549813527796310665948273762038418364350422371067973786572940686078754800266490296346926412123381062122170791294324094611303456965285941146484361390989859534091343817369215574488459341960957964761116931745499968617198598605001195530 :=
  intervalExcluded_join _ 17441718936570532077263189235293504468414441663565154185924399622381426098385170887944991057984610607888107779498012063290038587617484101025013338853935382265191921846711392684814346668693226255793978039620626680190152967525768687696161444073097763085682599754262111071586350757776948760296428886789305551790871281635565173201975164097947656746655717763466022018728591370 _ _ midreplayChain539 rw540 (by decide +kernel)
private theorem smallPrime929 : IsPrimeNat 929 :=
  primeNatOfCompact 929 3 10 [2,2,2,2,2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7433 : IsPrimeNat 7433 :=
  primeNatOfCompact 7433 3 13 [2,2,2,929]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime929 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime14867 : IsPrimeNat 14867 :=
  primeNatOfCompact 14867 2 14 [2,7433]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7433 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77516539 : IsPrimeNat 77516539 :=
  primeNatOfCompact 77516539 2 27 [2,3,11,79,14867]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime79 (PrimeFactors.cons smallPrime14867 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw541 : intervalExcluded (runQ 77516539 1202 3) 106777354744129986946375519024303541161256567691811075585355311941981108433722218618728341330604394031788298361088551413305261381692060323695483368171786083557381987406500560936139331496089025383555638924100424604705330466766183643563266950411636712979705734225941847027916304077473815608793853234572297447702900136166251296497480564544218851064732214959285748429351813130 :=
  replay_one_prime 77516539 1202 3 3 3 1232 24 106777354744129986946375519024303541161256567691811075585355311941981108433722218618728341330604394031788298361088551413305261381692060323695483368171786083557381987406500560936139331496089025383555638924100424604705330466766183643563266950411636712979705734225941847027916304077473815608793853234572297447702900136166251296497480564544218851064732214959285748429351813130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77516539.2 (lucasChecks_of_half (77516539) (runP 77516539 1202) 3 1232 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77516539 1202) (runQ 77516539 1202 3) 3 1232 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain541 : intervalExcluded (runQ 116063459 497 3) 106777354744129986946375519024303541161256567691811075585355311941981108433722218618728341330604394031788298361088551413305261381692060323695483368171786083557381987406500560936139331496089025383555638924100424604705330466766183643563266950411636712979705734225941847027916304077473815608793853234572297447702900136166251296497480564544218851064732214959285748429351813130 :=
  intervalExcluded_join _ 43572963927343174941541991887334480907351682172957731484082475389590735916086336597062850975487468538516200708833267150965910252679348152489549813527796310665948273762038418364350422371067973786572940686078754800266490296346926412123381062122170791294324094611303456965285941146484361390989859534091343817369215574488459341960957964761116931745499968617198598605001195530 _ _ midreplayChain540 rw541 (by decide +kernel)
private theorem smallPrime239 : IsPrimeNat 239 :=
  primeNatOfCompact 239 7 8 [2,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3347 : IsPrimeNat 3347 :=
  primeNatOfCompact 3347 2 12 [2,7,239]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime239 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80329 : IsPrimeNat 80329 :=
  primeNatOfCompact 80329 11 17 [2,2,2,3,3347]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3347 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime96716117 : IsPrimeNat 96716117 :=
  primeNatOfCompact 96716117 2 27 [2,2,7,43,80329]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime80329 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw542 : intervalExcluded (runQ 96716117 1203 3) 266448715786544104625572290421538741054122812885121713914731611955795448892927607137581533441441967730074707889678835786250648174767218754118788554469815504954562858068253919645852122300701047073629978505440001283296703738215733004136090835485961376424214151691346697311861550768269842771399598692498971475257301433666203591557461575669283224143488023263562649037407518730 :=
  replay_one_prime 96716117 1203 3 3 3 1233 24 266448715786544104625572290421538741054122812885121713914731611955795448892927607137581533441441967730074707889678835786250648174767218754118788554469815504954562858068253919645852122300701047073629978505440001283296703738215733004136090835485961376424214151691346697311861550768269842771399598692498971475257301433666203591557461575669283224143488023263562649037407518730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime96716117.2 (lucasChecks_of_half (96716117) (runP 96716117 1203) 3 1233 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 96716117 1203) (runQ 96716117 1203 3) 3 1233 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain542 : intervalExcluded (runQ 116063459 497 3) 266448715786544104625572290421538741054122812885121713914731611955795448892927607137581533441441967730074707889678835786250648174767218754118788554469815504954562858068253919645852122300701047073629978505440001283296703738215733004136090835485961376424214151691346697311861550768269842771399598692498971475257301433666203591557461575669283224143488023263562649037407518730 :=
  intervalExcluded_join _ 106777354744129986946375519024303541161256567691811075585355311941981108433722218618728341330604394031788298361088551413305261381692060323695483368171786083557381987406500560936139331496089025383555638924100424604705330466766183643563266950411636712979705734225941847027916304077473815608793853234572297447702900136166251296497480564544218851064732214959285748429351813130 _ _ midreplayChain541 rw542 (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime419 : IsPrimeNat 419 :=
  primeNatOfCompact 419 2 9 [2,11,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime317 : IsPrimeNat 317 :=
  primeNatOfCompact 317 2 9 [2,2,79]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime79 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime117149887 : IsPrimeNat 117149887 :=
  primeNatOfCompact 117149887 5 27 [2,3,3,7,7,317,419]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime317 (PrimeFactors.cons smallPrime419 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw543 : intervalExcluded (runQ 117149887 1206 1) 645485735240771876261367505753243709745145132607301692361308011899387685982487164478451302918864032488729846977497743807287457319047164152574422807587120796346176283257794251061974627170718768319812356853092541662276698523875823158961470175625763911395680865360674570256119451779636175140845032450415730729607685942952687946931342944558009480041579703022604506592276643835 :=
  replay_one_prime 117149887 1206 1 3 2 1234 6 645485735240771876261367505753243709745145132607301692361308011899387685982487164478451302918864032488729846977497743807287457319047164152574422807587120796346176283257794251061974627170718768319812356853092541662276698523875823158961470175625763911395680865360674570256119451779636175140845032450415730729607685942952687946931342944558009480041579703022604506592276643835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime117149887.2 (lucasChecks_of_half (117149887) (runP 117149887 1206) 3 1234 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 117149887 1206) (runQ 117149887 1206 1) 2 1234 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain543 : intervalExcluded (runQ 116063459 497 3) 645485735240771876261367505753243709745145132607301692361308011899387685982487164478451302918864032488729846977497743807287457319047164152574422807587120796346176283257794251061974627170718768319812356853092541662276698523875823158961470175625763911395680865360674570256119451779636175140845032450415730729607685942952687946931342944558009480041579703022604506592276643835 :=
  intervalExcluded_join _ 266448715786544104625572290421538741054122812885121713914731611955795448892927607137581533441441967730074707889678835786250648174767218754118788554469815504954562858068253919645852122300701047073629978505440001283296703738215733004136090835485961376424214151691346697311861550768269842771399598692498971475257301433666203591557461575669283224143488023263562649037407518730 _ _ midreplayChain542 rw543 (by decide +kernel)
private theorem smallPrime1783 : IsPrimeNat 1783 :=
  primeNatOfCompact 1783 10 11 [2,3,3,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4022449 : IsPrimeNat 4022449 :=
  primeNatOfCompact 4022449 11 22 [2,2,2,2,3,47,1783]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime1783 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime72404083 : IsPrimeNat 72404083 :=
  primeNatOfCompact 72404083 2 27 [2,3,3,4022449]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime4022449 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw544 : intervalExcluded (runQ 72404083 1208 1) 1595760916088254422742850194300600053659988490756122646188079081361068787545785245301429606944326755484747241971681825862472306595984965968174537723203469205896020859008727694319126370119768937415550880728273555848890918653252566319411592105010989457603062757272180946134874344166197115826506274638663337413280320123620082815196110256913607324528358453090578143587325706235 :=
  replay_one_prime 72404083 1208 1 3 2 1236 6 1595760916088254422742850194300600053659988490756122646188079081361068787545785245301429606944326755484747241971681825862472306595984965968174537723203469205896020859008727694319126370119768937415550880728273555848890918653252566319411592105010989457603062757272180946134874344166197115826506274638663337413280320123620082815196110256913607324528358453090578143587325706235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72404083.2 (lucasChecks_of_half (72404083) (runP 72404083 1208) 3 1236 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72404083 1208) (runQ 72404083 1208 1) 2 1236 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain544 : intervalExcluded (runQ 116063459 497 3) 1595760916088254422742850194300600053659988490756122646188079081361068787545785245301429606944326755484747241971681825862472306595984965968174537723203469205896020859008727694319126370119768937415550880728273555848890918653252566319411592105010989457603062757272180946134874344166197115826506274638663337413280320123620082815196110256913607324528358453090578143587325706235 :=
  intervalExcluded_join _ 645485735240771876261367505753243709745145132607301692361308011899387685982487164478451302918864032488729846977497743807287457319047164152574422807587120796346176283257794251061974627170718768319812356853092541662276698523875823158961470175625763911395680865360674570256119451779636175140845032450415730729607685942952687946931342944558009480041579703022604506592276643835 _ _ midreplayChain543 rw544 (by decide +kernel)
private theorem smallPrime1553 : IsPrimeNat 1553 :=
  primeNatOfCompact 1553 3 11 [2,2,2,2,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime97 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime46591 : IsPrimeNat 46591 :=
  primeNatOfCompact 46591 6 16 [2,3,5,1553]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1553 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime559093 : IsPrimeNat 559093 :=
  primeNatOfCompact 559093 2 20 [2,2,3,46591]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime46591 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2236373 : IsPrimeNat 2236373 :=
  primeNatOfCompact 2236373 2 22 [2,2,559093]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime559093 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4472747 : IsPrimeNat 4472747 :=
  primeNatOfCompact 4472747 2 23 [2,2236373]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2236373 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89454941 : IsPrimeNat 89454941 :=
  primeNatOfCompact 89454941 2 27 [2,2,5,4472747]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime4472747 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw545 : intervalExcluded (runQ 89454941 1207 3) 3943111843534590450636622862912267366600060510434694593218409771904399592681803702067738713156768802571796701865266946431729113969380593289747517408139556682424812923254481501557957293944544349250049793961087746124006350403264074988742033414602429707769490855124296442724628181529510074469979408037842980959183853018884231008035332661051769285244650035774058087041686568970 :=
  replay_one_prime 89454941 1207 3 3 3 1237 24 3943111843534590450636622862912267366600060510434694593218409771904399592681803702067738713156768802571796701865266946431729113969380593289747517408139556682424812923254481501557957293944544349250049793961087746124006350403264074988742033414602429707769490855124296442724628181529510074469979408037842980959183853018884231008035332661051769285244650035774058087041686568970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime89454941.2 (lucasChecks_of_half (89454941) (runP 89454941 1207) 3 1237 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 89454941 1207) (runQ 89454941 1207 3) 3 1237 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain545 : intervalExcluded (runQ 116063459 497 3) 3943111843534590450636622862912267366600060510434694593218409771904399592681803702067738713156768802571796701865266946431729113969380593289747517408139556682424812923254481501557957293944544349250049793961087746124006350403264074988742033414602429707769490855124296442724628181529510074469979408037842980959183853018884231008035332661051769285244650035774058087041686568970 :=
  intervalExcluded_join _ 1595760916088254422742850194300600053659988490756122646188079081361068787545785245301429606944326755484747241971681825862472306595984965968174537723203469205896020859008727694319126370119768937415550880728273555848890918653252566319411592105010989457603062757272180946134874344166197115826506274638663337413280320123620082815196110256913607324528358453090578143587325706235 _ _ midreplayChain544 rw545 (by decide +kernel)
private theorem smallPrime1171 : IsPrimeNat 1171 :=
  primeNatOfCompact 1171 2 11 [2,3,3,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7027 : IsPrimeNat 7027 :=
  primeNatOfCompact 7027 2 13 [2,3,1171]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1171 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime379459 : IsPrimeNat 379459 :=
  primeNatOfCompact 379459 2 19 [2,3,3,3,7027]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7027 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109284193 : IsPrimeNat 109284193 :=
  primeNatOfCompact 109284193 5 27 [2,2,2,2,2,3,3,379459]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime379459 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw546 : intervalExcluded (runQ 109284193 1210 1) 9634343076240360719333092306633275158252527753252303365139711727402209848548435650186952928674917153578696723379590468241787690961615744568682295899160742466233429487004791485608147806999130790561962294354511904207748835935086894776134438608457881526137603469508490345679881719300670360373310230768211755566163155052539287821758618014170623343436074408164643882051735388155 :=
  replay_one_prime 109284193 1210 1 3 2 1238 6 9634343076240360719333092306633275158252527753252303365139711727402209848548435650186952928674917153578696723379590468241787690961615744568682295899160742466233429487004791485608147806999130790561962294354511904207748835935086894776134438608457881526137603469508490345679881719300670360373310230768211755566163155052539287821758618014170623343436074408164643882051735388155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime109284193.2 (lucasChecks_of_half (109284193) (runP 109284193 1210) 3 1238 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 109284193 1210) (runQ 109284193 1210 1) 2 1238 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain546 : intervalExcluded (runQ 116063459 497 3) 9634343076240360719333092306633275158252527753252303365139711727402209848548435650186952928674917153578696723379590468241787690961615744568682295899160742466233429487004791485608147806999130790561962294354511904207748835935086894776134438608457881526137603469508490345679881719300670360373310230768211755566163155052539287821758618014170623343436074408164643882051735388155 :=
  intervalExcluded_join _ 3943111843534590450636622862912267366600060510434694593218409771904399592681803702067738713156768802571796701865266946431729113969380593289747517408139556682424812923254481501557957293944544349250049793961087746124006350403264074988742033414602429707769490855124296442724628181529510074469979408037842980959183853018884231008035332661051769285244650035774058087041686568970 _ _ midreplayChain545 rw546 (by decide +kernel)
private theorem smallPrime673 : IsPrimeNat 673 :=
  primeNatOfCompact 673 5 10 [2,2,2,2,2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime65888047 : IsPrimeNat 65888047 :=
  primeNatOfCompact 65888047 5 26 [2,3,3,3,7,7,37,673]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime673 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw547 : intervalExcluded (runQ 65888047 1212 1) 23234395825989197554759729782871403749703307466436327785504477774256995809266659814049906132401804500165889056207074910175414471737936093798353210707126153557087038745336485785421848383526267462585141771149205997485826813628437344899239009592272415664526566833552533212015475785257374809393838028540386705575832712413221409443781478859352356543333333196710314357681616322555 :=
  replay_one_prime 65888047 1212 1 3 2 1239 6 23234395825989197554759729782871403749703307466436327785504477774256995809266659814049906132401804500165889056207074910175414471737936093798353210707126153557087038745336485785421848383526267462585141771149205997485826813628437344899239009592272415664526566833552533212015475785257374809393838028540386705575832712413221409443781478859352356543333333196710314357681616322555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime65888047.2 (lucasChecks_of_half (65888047) (runP 65888047 1212) 3 1239 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 65888047 1212) (runQ 65888047 1212 1) 2 1239 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain547 : intervalExcluded (runQ 116063459 497 3) 23234395825989197554759729782871403749703307466436327785504477774256995809266659814049906132401804500165889056207074910175414471737936093798353210707126153557087038745336485785421848383526267462585141771149205997485826813628437344899239009592272415664526566833552533212015475785257374809393838028540386705575832712413221409443781478859352356543333333196710314357681616322555 :=
  intervalExcluded_join _ 9634343076240360719333092306633275158252527753252303365139711727402209848548435650186952928674917153578696723379590468241787690961615744568682295899160742466233429487004791485608147806999130790561962294354511904207748835935086894776134438608457881526137603469508490345679881719300670360373310230768211755566163155052539287821758618014170623343436074408164643882051735388155 _ _ midreplayChain546 rw547 (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1559 : IsPrimeNat 1559 :=
  primeNatOfCompact 1559 19 11 [2,19,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime41 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime339863 : IsPrimeNat 339863 :=
  primeNatOfCompact 339863 5 19 [2,109,1559]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime109 (PrimeFactors.cons smallPrime1559 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime82246847 : IsPrimeNat 82246847 :=
  primeNatOfCompact 82246847 5 27 [2,11,11,339863]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime339863 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw548 : intervalExcluded (runQ 82246847 1211 3) 58006144836485202086475491289434260052572941631915308906218926213254300070675828407152850653958917836768036297231201600336888334802695062502332338762075208005732616156334453498409676476131770622259250747712032194449447943387837892812756803623794214251963481928504260129338949704861282701849370617287922305371399458704405733551247934035103143600810797303791813052165385093130 :=
  replay_one_prime 82246847 1211 3 3 3 1241 24 58006144836485202086475491289434260052572941631915308906218926213254300070675828407152850653958917836768036297231201600336888334802695062502332338762075208005732616156334453498409676476131770622259250747712032194449447943387837892812756803623794214251963481928504260129338949704861282701849370617287922305371399458704405733551247934035103143600810797303791813052165385093130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime82246847.2 (lucasChecks_of_half (82246847) (runP 82246847 1211) 3 1241 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 82246847 1211) (runQ 82246847 1211 3) 3 1241 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain548 : intervalExcluded (runQ 116063459 497 3) 58006144836485202086475491289434260052572941631915308906218926213254300070675828407152850653958917836768036297231201600336888334802695062502332338762075208005732616156334453498409676476131770622259250747712032194449447943387837892812756803623794214251963481928504260129338949704861282701849370617287922305371399458704405733551247934035103143600810797303791813052165385093130 :=
  intervalExcluded_join _ 23234395825989197554759729782871403749703307466436327785504477774256995809266659814049906132401804500165889056207074910175414471737936093798353210707126153557087038745336485785421848383526267462585141771149205997485826813628437344899239009592272415664526566833552533212015475785257374809393838028540386705575832712413221409443781478859352356543333333196710314357681616322555 _ _ midreplayChain547 rw548 (by decide +kernel)
private theorem smallPrime127 : IsPrimeNat 127 :=
  primeNatOfCompact 127 3 7 [2,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime100887277 : IsPrimeNat 100887277 :=
  primeNatOfCompact 100887277 6 27 [2,2,3,7,7,7,127,193]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime127 (PrimeFactors.cons smallPrime193 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw549 : intervalExcluded (runQ 100887277 1214 1) 142305321487171472708229917760330468770771502647970731574969088639206987294513353872809213592481775998495301896857360839523269427004496284634597987853499565883831729965254213690104766937214987250960061630007066610938637371999175115449639176583348676800587567696193958349520059918246069044246422376337116154166565560086733595056183588817141612055372197603599267306284085411835 :=
  replay_one_prime 100887277 1214 1 3 2 1242 6 142305321487171472708229917760330468770771502647970731574969088639206987294513353872809213592481775998495301896857360839523269427004496284634597987853499565883831729965254213690104766937214987250960061630007066610938637371999175115449639176583348676800587567696193958349520059918246069044246422376337116154166565560086733595056183588817141612055372197603599267306284085411835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime100887277.2 (lucasChecks_of_half (100887277) (runP 100887277 1214) 3 1242 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100887277 1214) (runQ 100887277 1214 1) 2 1242 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain549 : intervalExcluded (runQ 116063459 497 3) 142305321487171472708229917760330468770771502647970731574969088639206987294513353872809213592481775998495301896857360839523269427004496284634597987853499565883831729965254213690104766937214987250960061630007066610938637371999175115449639176583348676800587567696193958349520059918246069044246422376337116154166565560086733595056183588817141612055372197603599267306284085411835 :=
  intervalExcluded_join _ 58006144836485202086475491289434260052572941631915308906218926213254300070675828407152850653958917836768036297231201600336888334802695062502332338762075208005732616156334453498409676476131770622259250747712032194449447943387837892812756803623794214251963481928504260129338949704861282701849370617287922305371399458704405733551247934035103143600810797303791813052165385093130 _ _ midreplayChain548 rw549 (by decide +kernel)
private theorem smallPrime4219 : IsPrimeNat 4219 :=
  primeNatOfCompact 4219 2 13 [2,3,19,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime37 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime227827 : IsPrimeNat 227827 :=
  primeNatOfCompact 227827 2 18 [2,3,3,3,4219]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime4219 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime123937889 : IsPrimeNat 123937889 :=
  primeNatOfCompact 123937889 3 27 [2,2,2,2,2,17,227827]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime227827 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw550 : intervalExcluded (runQ 123937889 1215 1) 349638163761449779410324037863743041490352543453966006143417154299787408065970625043353056944976274624289342124164914007180147783375635423799875399119164995563484657101244800037699203697120719375663261517762539885819676239692453460710602098170187853392219062467329206087967670877288726503980262746621374833918903171452479952980478011998292676928921003196090860731379755253755 :=
  replay_one_prime 123937889 1215 1 3 2 1243 6 349638163761449779410324037863743041490352543453966006143417154299787408065970625043353056944976274624289342124164914007180147783375635423799875399119164995563484657101244800037699203697120719375663261517762539885819676239692453460710602098170187853392219062467329206087967670877288726503980262746621374833918903171452479952980478011998292676928921003196090860731379755253755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime123937889.2 (lucasChecks_of_half (123937889) (runP 123937889 1215) 3 1243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 123937889 1215) (runQ 123937889 1215 1) 2 1243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain550 : intervalExcluded (runQ 116063459 497 3) 349638163761449779410324037863743041490352543453966006143417154299787408065970625043353056944976274624289342124164914007180147783375635423799875399119164995563484657101244800037699203697120719375663261517762539885819676239692453460710602098170187853392219062467329206087967670877288726503980262746621374833918903171452479952980478011998292676928921003196090860731379755253755 :=
  intervalExcluded_join _ 142305321487171472708229917760330468770771502647970731574969088639206987294513353872809213592481775998495301896857360839523269427004496284634597987853499565883831729965254213690104766937214987250960061630007066610938637371999175115449639176583348676800587567696193958349520059918246069044246422376337116154166565560086733595056183588817141612055372197603599267306284085411835 _ _ midreplayChain549 rw550 (by decide +kernel)
private theorem smallPrime233 : IsPrimeNat 233 :=
  primeNatOfCompact 233 3 8 [2,2,2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime467 : IsPrimeNat 467 :=
  primeNatOfCompact 467 2 9 [2,233]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime233 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17747 : IsPrimeNat 17747 :=
  primeNatOfCompact 17747 2 15 [2,19,467]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime467 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2179 : IsPrimeNat 2179 :=
  primeNatOfCompact 2179 7 12 [2,3,3,11,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77341427 : IsPrimeNat 77341427 :=
  primeNatOfCompact 77341427 2 27 [2,2179,17747]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2179 (PrimeFactors.cons smallPrime17747 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw551 : intervalExcluded (runQ 77341427 1215 3) 872744073250116871957684534090585273408491650000888419993103137970172912545040307437699291100132440067183218870998379927145632620454218667817784948396878497916922644142049452246045927430601701721104696797213987787502523140629203125525121710009968539626199797152439208565848888890332866612906556788574527305598241182079854926443133869742482936669438607509515608761842763038730 :=
  replay_one_prime 77341427 1215 3 3 3 1245 24 872744073250116871957684534090585273408491650000888419993103137970172912545040307437699291100132440067183218870998379927145632620454218667817784948396878497916922644142049452246045927430601701721104696797213987787502523140629203125525121710009968539626199797152439208565848888890332866612906556788574527305598241182079854926443133869742482936669438607509515608761842763038730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77341427.2 (lucasChecks_of_half (77341427) (runP 77341427 1215) 3 1245 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77341427 1215) (runQ 77341427 1215 3) 3 1245 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain551 : intervalExcluded (runQ 116063459 497 3) 872744073250116871957684534090585273408491650000888419993103137970172912545040307437699291100132440067183218870998379927145632620454218667817784948396878497916922644142049452246045927430601701721104696797213987787502523140629203125525121710009968539626199797152439208565848888890332866612906556788574527305598241182079854926443133869742482936669438607509515608761842763038730 :=
  intervalExcluded_join _ 349638163761449779410324037863743041490352543453966006143417154299787408065970625043353056944976274624289342124164914007180147783375635423799875399119164995563484657101244800037699203697120719375663261517762539885819676239692453460710602098170187853392219062467329206087967670877288726503980262746621374833918903171452479952980478011998292676928921003196090860731379755253755 _ _ midreplayChain550 rw551 (by decide +kernel)
private theorem smallPrime571847 : IsPrimeNat 571847 :=
  primeNatOfCompact 571847 5 20 [2,11,11,17,139]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime139 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime96070297 : IsPrimeNat 96070297 :=
  primeNatOfCompact 96070297 5 27 [2,2,2,3,7,571847]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime571847 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw552 : intervalExcluded (runQ 96070297 1218 1) 2168172622988414298941904048974662754029092200163449292772892758144389780901173396051021398730571140265849808805643553644794252066229009772995239456200304945699867672437748040670750730365974560387977826925880138707545188851238038603619938991862809838317187591942791255748773469432217197760349494040903099573878635392647791215445378955237524884128790585844908055805229363363835 :=
  replay_one_prime 96070297 1218 1 3 2 1246 6 2168172622988414298941904048974662754029092200163449292772892758144389780901173396051021398730571140265849808805643553644794252066229009772995239456200304945699867672437748040670750730365974560387977826925880138707545188851238038603619938991862809838317187591942791255748773469432217197760349494040903099573878635392647791215445378955237524884128790585844908055805229363363835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime96070297.2 (lucasChecks_of_half (96070297) (runP 96070297 1218) 3 1246 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 96070297 1218) (runQ 96070297 1218 1) 2 1246 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain552 : intervalExcluded (runQ 116063459 497 3) 2168172622988414298941904048974662754029092200163449292772892758144389780901173396051021398730571140265849808805643553644794252066229009772995239456200304945699867672437748040670750730365974560387977826925880138707545188851238038603619938991862809838317187591942791255748773469432217197760349494040903099573878635392647791215445378955237524884128790585844908055805229363363835 :=
  intervalExcluded_join _ 872744073250116871957684534090585273408491650000888419993103137970172912545040307437699291100132440067183218870998379927145632620454218667817784948396878497916922644142049452246045927430601701721104696797213987787502523140629203125525121710009968539626199797152439208565848888890332866612906556788574527305598241182079854926443133869742482936669438607509515608761842763038730 _ _ midreplayChain551 rw552 (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime9293 : IsPrimeNat 9293 :=
  primeNatOfCompact 9293 2 14 [2,2,23,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime101 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2899417 : IsPrimeNat 2899417 :=
  primeNatOfCompact 2899417 5 22 [2,2,2,3,13,9293]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime9293 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime115976681 : IsPrimeNat 115976681 :=
  primeNatOfCompact 115976681 6 27 [2,2,2,5,2899417]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime2899417 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw553 : intervalExcluded (runQ 115976681 1219 1) 5234863896574829821629964221314790757992837074667199300687024811810918947387771258362945801754922316570307229710409106381105291732753417830873392656012216529114214662801036138594360408528176921202434518724471341878348115453099732963201209000087398342948269269281165472353331369540858296032247463935564178201530040646141077864020988464638465783366251250172319485229722647920635 :=
  replay_one_prime 115976681 1219 1 3 2 1247 6 5234863896574829821629964221314790757992837074667199300687024811810918947387771258362945801754922316570307229710409106381105291732753417830873392656012216529114214662801036138594360408528176921202434518724471341878348115453099732963201209000087398342948269269281165472353331369540858296032247463935564178201530040646141077864020988464638465783366251250172319485229722647920635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime115976681.2 (lucasChecks_of_half (115976681) (runP 115976681 1219) 3 1247 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 115976681 1219) (runQ 115976681 1219 1) 2 1247 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain553 : intervalExcluded (runQ 116063459 497 3) 5234863896574829821629964221314790757992837074667199300687024811810918947387771258362945801754922316570307229710409106381105291732753417830873392656012216529114214662801036138594360408528176921202434518724471341878348115453099732963201209000087398342948269269281165472353331369540858296032247463935564178201530040646141077864020988464638465783366251250172319485229722647920635 :=
  intervalExcluded_join _ 2168172622988414298941904048974662754029092200163449292772892758144389780901173396051021398730571140265849808805643553644794252066229009772995239456200304945699867672437748040670750730365974560387977826925880138707545188851238038603619938991862809838317187591942791255748773469432217197760349494040903099573878635392647791215445378955237524884128790585844908055805229363363835 _ _ midreplayChain552 rw553 (by decide +kernel)
private theorem smallPrime107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1499 : IsPrimeNat 1499 :=
  primeNatOfCompact 1499 2 11 [2,7,107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime107 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1049 : IsPrimeNat 1049 :=
  primeNatOfCompact 1049 3 11 [2,2,2,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime131 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime72332747 : IsPrimeNat 72332747 :=
  primeNatOfCompact 72332747 5 27 [2,23,1049,1499]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime1049 (PrimeFactors.cons smallPrime1499 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw554 : intervalExcluded (runQ 72332747 1219 3) 13059593792320417655546301748001040562829491971204888548765126047897225548605101721268902077066714883111164064400632577452723436611069930009321577327048691352346481558929166402021896351970453909181092424155988677787289291818787376755325266143715382309610891352988086078333937235543493757671911982038623367885969678437583124540200648139003480948946551074940594022630868878622730 :=
  replay_one_prime 72332747 1219 3 3 3 1249 24 13059593792320417655546301748001040562829491971204888548765126047897225548605101721268902077066714883111164064400632577452723436611069930009321577327048691352346481558929166402021896351970453909181092424155988677787289291818787376755325266143715382309610891352988086078333937235543493757671911982038623367885969678437583124540200648139003480948946551074940594022630868878622730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72332747.2 (lucasChecks_of_half (72332747) (runP 72332747 1219) 3 1249 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72332747 1219) (runQ 72332747 1219 3) 3 1249 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain554 : intervalExcluded (runQ 116063459 497 3) 13059593792320417655546301748001040562829491971204888548765126047897225548605101721268902077066714883111164064400632577452723436611069930009321577327048691352346481558929166402021896351970453909181092424155988677787289291818787376755325266143715382309610891352988086078333937235543493757671911982038623367885969678437583124540200648139003480948946551074940594022630868878622730 :=
  intervalExcluded_join _ 5234863896574829821629964221314790757992837074667199300687024811810918947387771258362945801754922316570307229710409106381105291732753417830873392656012216529114214662801036138594360408528176921202434518724471341878348115453099732963201209000087398342948269269281165472353331369540858296032247463935564178201530040646141077864020988464638465783366251250172319485229722647920635 _ _ midreplayChain553 rw554 (by decide +kernel)
private theorem smallPrime7901 : IsPrimeNat 7901 :=
  primeNatOfCompact 7901 2 13 [2,2,5,5,79]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime79 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime15803 : IsPrimeNat 15803 :=
  primeNatOfCompact 15803 2 14 [2,7901]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7901 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime211 : IsPrimeNat 211 :=
  primeNatOfCompact 211 2 8 [2,3,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80026393 : IsPrimeNat 80026393 :=
  primeNatOfCompact 80026393 7 27 [2,2,2,3,211,15803]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime211 (PrimeFactors.cons smallPrime15803 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw555 : intervalExcluded (runQ 80026393 1220 3) 28897345354368862148340280049978420880101072795645023533384613245880463944285496917495518766841724190422439731348854540028310680874544149952122299753230389668418952909451043789353120297451273872524498772453086656093843173736563976912441182172897751687881254350661569671136102336855454972406873841969027246191166738703554369215980180230860337567116305767227903812598429500047370 :=
  replay_one_prime 80026393 1220 3 3 3 1250 24 28897345354368862148340280049978420880101072795645023533384613245880463944285496917495518766841724190422439731348854540028310680874544149952122299753230389668418952909451043789353120297451273872524498772453086656093843173736563976912441182172897751687881254350661569671136102336855454972406873841969027246191166738703554369215980180230860337567116305767227903812598429500047370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80026393.2 (lucasChecks_of_half (80026393) (runP 80026393 1220) 3 1250 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80026393 1220) (runQ 80026393 1220 3) 3 1250 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain555 : intervalExcluded (runQ 116063459 497 3) 28897345354368862148340280049978420880101072795645023533384613245880463944285496917495518766841724190422439731348854540028310680874544149952122299753230389668418952909451043789353120297451273872524498772453086656093843173736563976912441182172897751687881254350661569671136102336855454972406873841969027246191166738703554369215980180230860337567116305767227903812598429500047370 :=
  intervalExcluded_join _ 13059593792320417655546301748001040562829491971204888548765126047897225548605101721268902077066714883111164064400632577452723436611069930009321577327048691352346481558929166402021896351970453909181092424155988677787289291818787376755325266143715382309610891352988086078333937235543493757671911982038623367885969678437583124540200648139003480948946551074940594022630868878622730 _ _ midreplayChain554 rw555 (by decide +kernel)
private theorem smallPrime4523 : IsPrimeNat 4523 :=
  primeNatOfCompact 4523 5 13 [2,7,17,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2469559 : IsPrimeNat 2469559 :=
  primeNatOfCompact 2469559 3 22 [2,3,7,13,4523]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime4523 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime98782361 : IsPrimeNat 98782361 :=
  primeNatOfCompact 98782361 6 27 [2,2,2,5,2469559]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime2469559 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw556 : intervalExcluded (runQ 98782361 1223 1) 71340164006565630613804750508699459029425002058675465793598729796554637972797145650896187479259099653304183884505342284002867301499019602970451954029061768869088759393251506897897744452864672173481141879892491509058639348281784527436102992888107555299178494584902052603590861359256793140821450011844002521820312650947723701179940501189649000077680488367998511783215680129597435 :=
  replay_one_prime 98782361 1223 1 3 2 1251 6 71340164006565630613804750508699459029425002058675465793598729796554637972797145650896187479259099653304183884505342284002867301499019602970451954029061768869088759393251506897897744452864672173481141879892491509058639348281784527436102992888107555299178494584902052603590861359256793140821450011844002521820312650947723701179940501189649000077680488367998511783215680129597435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime98782361.2 (lucasChecks_of_half (98782361) (runP 98782361 1223) 3 1251 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 98782361 1223) (runQ 98782361 1223 1) 2 1251 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain556 : intervalExcluded (runQ 116063459 497 3) 71340164006565630613804750508699459029425002058675465793598729796554637972797145650896187479259099653304183884505342284002867301499019602970451954029061768869088759393251506897897744452864672173481141879892491509058639348281784527436102992888107555299178494584902052603590861359256793140821450011844002521820312650947723701179940501189649000077680488367998511783215680129597435 :=
  intervalExcluded_join _ 28897345354368862148340280049978420880101072795645023533384613245880463944285496917495518766841724190422439731348854540028310680874544149952122299753230389668418952909451043789353120297451273872524498772453086656093843173736563976912441182172897751687881254350661569671136102336855454972406873841969027246191166738703554369215980180230860337567116305767227903812598429500047370 _ _ midreplayChain555 rw556 (by decide +kernel)
private theorem smallPrime100333 : IsPrimeNat 100333 :=
  primeNatOfCompact 100333 2 17 [2,2,3,3,3,929]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime929 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime121603597 : IsPrimeNat 121603597 :=
  primeNatOfCompact 121603597 6 27 [2,2,3,101,100333]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime101 (PrimeFactors.cons smallPrime100333 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw557 : intervalExcluded (runQ 121603597 1224 1) 175643110084568889767920722557854919258959787204667879848550392876155737652897789363060125097926529875576504908711023569297847055426510319888362302367171678143303646173974739568224684640917645013994246690707644470929149560958575754535271972243289411704919992478598714385453165218716229967591397338557706866925786599084196034262309425680645506679056330760615829449265966229749755 :=
  replay_one_prime 121603597 1224 1 3 2 1252 6 175643110084568889767920722557854919258959787204667879848550392876155737652897789363060125097926529875576504908711023569297847055426510319888362302367171678143303646173974739568224684640917645013994246690707644470929149560958575754535271972243289411704919992478598714385453165218716229967591397338557706866925786599084196034262309425680645506679056330760615829449265966229749755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime121603597.2 (lucasChecks_of_half (121603597) (runP 121603597 1224) 3 1252 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 121603597 1224) (runQ 121603597 1224 1) 2 1252 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain557 : intervalExcluded (runQ 116063459 497 3) 175643110084568889767920722557854919258959787204667879848550392876155737652897789363060125097926529875576504908711023569297847055426510319888362302367171678143303646173974739568224684640917645013994246690707644470929149560958575754535271972243289411704919992478598714385453165218716229967591397338557706866925786599084196034262309425680645506679056330760615829449265966229749755 :=
  intervalExcluded_join _ 71340164006565630613804750508699459029425002058675465793598729796554637972797145650896187479259099653304183884505342284002867301499019602970451954029061768869088759393251506897897744452864672173481141879892491509058639348281784527436102992888107555299178494584902052603590861359256793140821450011844002521820312650947723701179940501189649000077680488367998511783215680129597435 _ _ midreplayChain556 rw557 (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3163 : IsPrimeNat 3163 :=
  primeNatOfCompact 3163 3 12 [2,3,17,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime31 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73919311 : IsPrimeNat 73919311 :=
  primeNatOfCompact 73919311 3 27 [2,3,5,19,41,3163]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime3163 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw558 : intervalExcluded (runQ 73919311 1224 3) 427073474787048743753185186260527910850628474316451861608522300214022138045767239702310230142700026119244843411664434904742418371736370725301401678417621132278406691833893659585994193308242838480412386924414388226494394417033911235916892471061857740501640626770051850122771825433310760494096516595423387857289215993745217975471640234955188764324520502465492959014468944679403530 :=
  replay_one_prime 73919311 1224 3 3 3 1254 24 427073474787048743753185186260527910850628474316451861608522300214022138045767239702310230142700026119244843411664434904742418371736370725301401678417621132278406691833893659585994193308242838480412386924414388226494394417033911235916892471061857740501640626770051850122771825433310760494096516595423387857289215993745217975471640234955188764324520502465492959014468944679403530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73919311.2 (lucasChecks_of_half (73919311) (runP 73919311 1224) 3 1254 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73919311 1224) (runQ 73919311 1224 3) 3 1254 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain558 : intervalExcluded (runQ 116063459 497 3) 427073474787048743753185186260527910850628474316451861608522300214022138045767239702310230142700026119244843411664434904742418371736370725301401678417621132278406691833893659585994193308242838480412386924414388226494394417033911235916892471061857740501640626770051850122771825433310760494096516595423387857289215993745217975471640234955188764324520502465492959014468944679403530 :=
  intervalExcluded_join _ 175643110084568889767920722557854919258959787204667879848550392876155737652897789363060125097926529875576504908711023569297847055426510319888362302367171678143303646173974739568224684640917645013994246690707644470929149560958575754535271972243289411704919992478598714385453165218716229967591397338557706866925786599084196034262309425680645506679056330760615829449265966229749755 _ _ midreplayChain557 rw558 (by decide +kernel)
private theorem smallPrime11539207 : IsPrimeNat 11539207 :=
  primeNatOfCompact 11539207 3 24 [2,3,3,3,7,7,7,7,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime89 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime46156829 : IsPrimeNat 46156829 :=
  primeNatOfCompact 46156829 2 26 [2,2,11539207]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11539207 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime92313659 : IsPrimeNat 92313659 :=
  primeNatOfCompact 92313659 2 27 [2,46156829]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime46156829 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw559 : intervalExcluded (runQ 92313659 1227 1) 1066695957689235370367830334574029206583035302202402704820782734726866344033100724092255895015166782343603332888554312045037570558627273055428134787768028216506042065605079677576636209096624595991509370695201653311790698147215475892861083727181161181634361872236521195511485934382104205091486779309340575084162712220733285381092347054488459067766071331566068744481740697643253755 :=
  replay_one_prime 92313659 1227 1 3 2 1255 6 1066695957689235370367830334574029206583035302202402704820782734726866344033100724092255895015166782343603332888554312045037570558627273055428134787768028216506042065605079677576636209096624595991509370695201653311790698147215475892861083727181161181634361872236521195511485934382104205091486779309340575084162712220733285381092347054488459067766071331566068744481740697643253755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime92313659.2 (lucasChecks_of_half (92313659) (runP 92313659 1227) 3 1255 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 92313659 1227) (runQ 92313659 1227 1) 2 1255 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain559 : intervalExcluded (runQ 116063459 497 3) 1066695957689235370367830334574029206583035302202402704820782734726866344033100724092255895015166782343603332888554312045037570558627273055428134787768028216506042065605079677576636209096624595991509370695201653311790698147215475892861083727181161181634361872236521195511485934382104205091486779309340575084162712220733285381092347054488459067766071331566068744481740697643253755 :=
  intervalExcluded_join _ 427073474787048743753185186260527910850628474316451861608522300214022138045767239702310230142700026119244843411664434904742418371736370725301401678417621132278406691833893659585994193308242838480412386924414388226494394417033911235916892471061857740501640626770051850122771825433310760494096516595423387857289215993745217975471640234955188764324520502465492959014468944679403530 _ _ midreplayChain558 rw559 (by decide +kernel)
private theorem smallPrime359 : IsPrimeNat 359 :=
  primeNatOfCompact 359 7 9 [2,179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime179 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime719 : IsPrimeNat 719 :=
  primeNatOfCompact 719 11 10 [2,359]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime359 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1439 : IsPrimeNat 1439 :=
  primeNatOfCompact 1439 7 11 [2,719]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime719 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime106487 : IsPrimeNat 106487 :=
  primeNatOfCompact 106487 5 17 [2,37,1439]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime1439 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113728117 : IsPrimeNat 113728117 :=
  primeNatOfCompact 113728117 2 27 [2,2,3,89,106487]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime89 (PrimeFactors.cons smallPrime106487 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw560 : intervalExcluded (runQ 113728117 1228 1) 2628285434542431252600028373408627184146012651583991757817214089338545634239429963930880417647070074362166795800813241756835618310553974887696270347924405896772014707900510743827367069364618866596981248831665636099133932030539594721383209279390716796541906289860184920112637874948977371654970455482560042734714735605418585035509426261989438594533679767296227731639637649402101755 :=
  replay_one_prime 113728117 1228 1 3 2 1256 6 2628285434542431252600028373408627184146012651583991757817214089338545634239429963930880417647070074362166795800813241756835618310553974887696270347924405896772014707900510743827367069364618866596981248831665636099133932030539594721383209279390716796541906289860184920112637874948977371654970455482560042734714735605418585035509426261989438594533679767296227731639637649402101755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime113728117.2 (lucasChecks_of_half (113728117) (runP 113728117 1228) 3 1256 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 113728117 1228) (runQ 113728117 1228 1) 2 1256 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain560 : intervalExcluded (runQ 116063459 497 3) 2628285434542431252600028373408627184146012651583991757817214089338545634239429963930880417647070074362166795800813241756835618310553974887696270347924405896772014707900510743827367069364618866596981248831665636099133932030539594721383209279390716796541906289860184920112637874948977371654970455482560042734714735605418585035509426261989438594533679767296227731639637649402101755 :=
  intervalExcluded_join _ 1066695957689235370367830334574029206583035302202402704820782734726866344033100724092255895015166782343603332888554312045037570558627273055428134787768028216506042065605079677576636209096624595991509370695201653311790698147215475892861083727181161181634361872236521195511485934382104205091486779309340575084162712220733285381092347054488459067766071331566068744481740697643253755 _ _ midreplayChain559 rw560 (by decide +kernel)
private theorem smallPrime197 : IsPrimeNat 197 :=
  primeNatOfCompact 197 2 8 [2,2,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime139871 : IsPrimeNat 139871 :=
  primeNatOfCompact 139871 7 18 [2,5,71,197]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime197 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68816533 : IsPrimeNat 68816533 :=
  primeNatOfCompact 68816533 5 27 [2,2,3,41,139871]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime139871 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw561 : intervalExcluded (runQ 68816533 1228 3) 6361469656254259804364163995069437933364575321550334683675676133705123203988110064779785001806136652228454824578900778888170857626830904485662826278038573694158883985486926098299879606097534640992737365399465101196814557476560876426036084885537935436770851664731984648652319040452456435649859179985917611045469322186229920114106544265364486662245558618281640114375384177269800970 :=
  replay_one_prime 68816533 1228 3 3 3 1258 24 6361469656254259804364163995069437933364575321550334683675676133705123203988110064779785001806136652228454824578900778888170857626830904485662826278038573694158883985486926098299879606097534640992737365399465101196814557476560876426036084885537935436770851664731984648652319040452456435649859179985917611045469322186229920114106544265364486662245558618281640114375384177269800970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68816533.2 (lucasChecks_of_half (68816533) (runP 68816533 1228) 3 1258 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68816533 1228) (runQ 68816533 1228 3) 3 1258 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain561 : intervalExcluded (runQ 116063459 497 3) 6361469656254259804364163995069437933364575321550334683675676133705123203988110064779785001806136652228454824578900778888170857626830904485662826278038573694158883985486926098299879606097534640992737365399465101196814557476560876426036084885537935436770851664731984648652319040452456435649859179985917611045469322186229920114106544265364486662245558618281640114375384177269800970 :=
  intervalExcluded_join _ 2628285434542431252600028373408627184146012651583991757817214089338545634239429963930880417647070074362166795800813241756835618310553974887696270347924405896772014707900510743827367069364618866596981248831665636099133932030539594721383209279390716796541906289860184920112637874948977371654970455482560042734714735605418585035509426261989438594533679767296227731639637649402101755 _ _ midreplayChain560 rw561 (by decide +kernel)
private theorem smallPrime199 : IsPrimeNat 199 :=
  primeNatOfCompact 199 3 8 [2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime797 : IsPrimeNat 797 :=
  primeNatOfCompact 797 2 10 [2,2,199]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime199 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4783 : IsPrimeNat 4783 :=
  primeNatOfCompact 4783 6 13 [2,3,797]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime797 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime401 : IsPrimeNat 401 :=
  primeNatOfCompact 401 3 9 [2,2,2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime84391253 : IsPrimeNat 84391253 :=
  primeNatOfCompact 84391253 2 27 [2,2,11,401,4783]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime401 (PrimeFactors.cons smallPrime4783 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw562 : intervalExcluded (runQ 84391253 1229 3) 15602424935088673283724615067178571440161538425613817148409640298082755192096969066101520266155434920581789405174150057604578410051923611108638862847827617714565975028613414992990943316127750538210992703337138632653027728499123618807455674255048796211288192791225564754229451378480240657645612151735807717918419286608252766948295818565985401535084322992026823442186545000056094730 :=
  replay_one_prime 84391253 1229 3 3 3 1259 24 15602424935088673283724615067178571440161538425613817148409640298082755192096969066101520266155434920581789405174150057604578410051923611108638862847827617714565975028613414992990943316127750538210992703337138632653027728499123618807455674255048796211288192791225564754229451378480240657645612151735807717918419286608252766948295818565985401535084322992026823442186545000056094730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime84391253.2 (lucasChecks_of_half (84391253) (runP 84391253 1229) 3 1259 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 84391253 1229) (runQ 84391253 1229 3) 3 1259 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain562 : intervalExcluded (runQ 116063459 497 3) 15602424935088673283724615067178571440161538425613817148409640298082755192096969066101520266155434920581789405174150057604578410051923611108638862847827617714565975028613414992990943316127750538210992703337138632653027728499123618807455674255048796211288192791225564754229451378480240657645612151735807717918419286608252766948295818565985401535084322992026823442186545000056094730 :=
  intervalExcluded_join _ 6361469656254259804364163995069437933364575321550334683675676133705123203988110064779785001806136652228454824578900778888170857626830904485662826278038573694158883985486926098299879606097534640992737365399465101196814557476560876426036084885537935436770851664731984648652319040452456435649859179985917611045469322186229920114106544265364486662245558618281640114375384177269800970 _ _ midreplayChain561 rw562 (by decide +kernel)
private theorem smallPrime2153699 : IsPrimeNat 2153699 :=
  primeNatOfCompact 2153699 2 22 [2,43,79,317]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime79 (PrimeFactors.cons smallPrime317 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103377553 : IsPrimeNat 103377553 :=
  primeNatOfCompact 103377553 7 27 [2,2,2,2,3,2153699]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2153699 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw563 : intervalExcluded (runQ 103377553 1232 1) 38225300687398275318602638392200464887506428353550549600016638113572879958472226991825098619996970058982172597158361229924394122405042756251876075401108939220307179359385973921939892779717165380508935526098855905491435341370930050222611240538211761067669995338240534367591083972642618258992176012210945709193829352849325288548425729464724024050678829465356356726123784218020413435 :=
  replay_one_prime 103377553 1232 1 3 2 1260 6 38225300687398275318602638392200464887506428353550549600016638113572879958472226991825098619996970058982172597158361229924394122405042756251876075401108939220307179359385973921939892779717165380508935526098855905491435341370930050222611240538211761067669995338240534367591083972642618258992176012210945709193829352849325288548425729464724024050678829465356356726123784218020413435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime103377553.2 (lucasChecks_of_half (103377553) (runP 103377553 1232) 3 1260 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 103377553 1232) (runQ 103377553 1232 1) 2 1260 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain563 : intervalExcluded (runQ 116063459 497 3) 38225300687398275318602638392200464887506428353550549600016638113572879958472226991825098619996970058982172597158361229924394122405042756251876075401108939220307179359385973921939892779717165380508935526098855905491435341370930050222611240538211761067669995338240534367591083972642618258992176012210945709193829352849325288548425729464724024050678829465356356726123784218020413435 :=
  intervalExcluded_join _ 15602424935088673283724615067178571440161538425613817148409640298082755192096969066101520266155434920581789405174150057604578410051923611108638862847827617714565975028613414992990943316127750538210992703337138632653027728499123618807455674255048796211288192791225564754229451378480240657645612151735807717918419286608252766948295818565985401535084322992026823442186545000056094730 _ _ midreplayChain562 rw563 (by decide +kernel)
private theorem smallPrime149 : IsPrimeNat 149 :=
  primeNatOfCompact 149 2 8 [2,2,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7451 : IsPrimeNat 7451 :=
  primeNatOfCompact 7451 2 13 [2,5,5,149]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime149 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime125906999 : IsPrimeNat 125906999 :=
  primeNatOfCompact 125906999 7 27 [2,7,17,71,7451]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime7451 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw564 : intervalExcluded (runQ 125906999 1233 1) 93111758902301623702411046108706897722580200504534300496332027803927270040111758601743953063444244791116275429894247742887268009627923692609791310762624605929727835815479796841461553230534608646551600322278727653649419309326355373539326535226334631127037124498039833122762273975520201459833541352584879411810449085312952730772053576684858815170925845590788811589682541110535127035 :=
  replay_one_prime 125906999 1233 1 3 2 1261 6 93111758902301623702411046108706897722580200504534300496332027803927270040111758601743953063444244791116275429894247742887268009627923692609791310762624605929727835815479796841461553230534608646551600322278727653649419309326355373539326535226334631127037124498039833122762273975520201459833541352584879411810449085312952730772053576684858815170925845590788811589682541110535127035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime125906999.2 (lucasChecks_of_half (125906999) (runP 125906999 1233) 3 1261 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 125906999 1233) (runQ 125906999 1233 1) 2 1261 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain564 : intervalExcluded (runQ 116063459 497 3) 93111758902301623702411046108706897722580200504534300496332027803927270040111758601743953063444244791116275429894247742887268009627923692609791310762624605929727835815479796841461553230534608646551600322278727653649419309326355373539326535226334631127037124498039833122762273975520201459833541352584879411810449085312952730772053576684858815170925845590788811589682541110535127035 :=
  intervalExcluded_join _ 38225300687398275318602638392200464887506428353550549600016638113572879958472226991825098619996970058982172597158361229924394122405042756251876075401108939220307179359385973921939892779717165380508935526098855905491435341370930050222611240538211761067669995338240534367591083972642618258992176012210945709193829352849325288548425729464724024050678829465356356726123784218020413435 _ _ midreplayChain563 rw564 (by decide +kernel)
private theorem smallPrime409 : IsPrimeNat 409 :=
  primeNatOfCompact 409 21 9 [2,2,2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4091 : IsPrimeNat 4091 :=
  primeNatOfCompact 4091 2 12 [2,5,409]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime409 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime24547 : IsPrimeNat 24547 :=
  primeNatOfCompact 24547 2 15 [2,3,4091]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime4091 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2798359 : IsPrimeNat 2798359 :=
  primeNatOfCompact 2798359 7 22 [2,3,19,24547]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime24547 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78354053 : IsPrimeNat 78354053 :=
  primeNatOfCompact 78354053 2 27 [2,2,7,2798359]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime2798359 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw565 : intervalExcluded (runQ 78354053 1233 3) 231780083709378642105980822705084537059631715218084336087067757437261797491280968722135981996127879083452654580275769166456564361496403970066931598693227809905055687112720468292477089038954218715868602630633568109954308226572238235465692861933134969980924303847064498157471634169548606833349261872824951643287272809493700023885351023779225868179732494918427302205971888166425067530 :=
  replay_one_prime 78354053 1233 3 3 3 1263 24 231780083709378642105980822705084537059631715218084336087067757437261797491280968722135981996127879083452654580275769166456564361496403970066931598693227809905055687112720468292477089038954218715868602630633568109954308226572238235465692861933134969980924303847064498157471634169548606833349261872824951643287272809493700023885351023779225868179732494918427302205971888166425067530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime78354053.2 (lucasChecks_of_half (78354053) (runP 78354053 1233) 3 1263 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78354053 1233) (runQ 78354053 1233 3) 3 1263 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain565 : intervalExcluded (runQ 116063459 497 3) 231780083709378642105980822705084537059631715218084336087067757437261797491280968722135981996127879083452654580275769166456564361496403970066931598693227809905055687112720468292477089038954218715868602630633568109954308226572238235465692861933134969980924303847064498157471634169548606833349261872824951643287272809493700023885351023779225868179732494918427302205971888166425067530 :=
  intervalExcluded_join _ 93111758902301623702411046108706897722580200504534300496332027803927270040111758601743953063444244791116275429894247742887268009627923692609791310762624605929727835815479796841461553230534608646551600322278727653649419309326355373539326535226334631127037124498039833122762273975520201459833541352584879411810449085312952730772053576684858815170925845590788811589682541110535127035 _ _ midreplayChain564 rw565 (by decide +kernel)
private theorem smallPrime21401 : IsPrimeNat 21401 :=
  primeNatOfCompact 21401 3 15 [2,2,2,5,5,107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime107 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime95277253 : IsPrimeNat 95277253 :=
  primeNatOfCompact 95277253 14 27 [2,2,3,7,53,21401]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime21401 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw566 : intervalExcluded (runQ 95277253 1236 1) 563681617744512778598140613301024359871171106302755556619504666937717284562460148705365289962690786545209771955677730382168774247863766272467653175832247897398744559649709698508660875757581243487408314860121914027978832016337545809831646912424488612427488085944594021148273178136567549583135066690689165560593202323564603839493296728030707465425050121929601074609014589193495511035 :=
  replay_one_prime 95277253 1236 1 3 2 1264 6 563681617744512778598140613301024359871171106302755556619504666937717284562460148705365289962690786545209771955677730382168774247863766272467653175832247897398744559649709698508660875757581243487408314860121914027978832016337545809831646912424488612427488085944594021148273178136567549583135066690689165560593202323564603839493296728030707465425050121929601074609014589193495511035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime95277253.2 (lucasChecks_of_half (95277253) (runP 95277253 1236) 3 1264 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95277253 1236) (runQ 95277253 1236 1) 2 1264 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain566 : intervalExcluded (runQ 116063459 497 3) 563681617744512778598140613301024359871171106302755556619504666937717284562460148705365289962690786545209771955677730382168774247863766272467653175832247897398744559649709698508660875757581243487408314860121914027978832016337545809831646912424488612427488085944594021148273178136567549583135066690689165560593202323564603839493296728030707465425050121929601074609014589193495511035 :=
  intervalExcluded_join _ 231780083709378642105980822705084537059631715218084336087067757437261797491280968722135981996127879083452654580275769166456564361496403970066931598693227809905055687112720468292477089038954218715868602630633568109954308226572238235465692861933134969980924303847064498157471634169548606833349261872824951643287272809493700023885351023779225868179732494918427302205971888166425067530 _ _ midreplayChain565 rw566 (by decide +kernel)
private theorem smallPrime712981 : IsPrimeNat 712981 :=
  primeNatOfCompact 712981 2 20 [2,2,3,3,5,17,233]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime233 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime114076961 : IsPrimeNat 114076961 :=
  primeNatOfCompact 114076961 3 27 [2,2,2,2,2,5,712981]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime712981 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw567 : intervalExcluded (runQ 114076961 1237 1) 1349809821319212303657447416458512655923729272883765862246606243561030545245834668384407696427342805774998989364370993722398406160835875450300983070973750385811156511410380543572016394847644084945324406558485644875069900026468848260851479447973144290481058972350222992079016689526749244705047599569356748830244588985586910092345485036286397180987203549674303614394311883443100712955 :=
  replay_one_prime 114076961 1237 1 3 2 1265 6 1349809821319212303657447416458512655923729272883765862246606243561030545245834668384407696427342805774998989364370993722398406160835875450300983070973750385811156511410380543572016394847644084945324406558485644875069900026468848260851479447973144290481058972350222992079016689526749244705047599569356748830244588985586910092345485036286397180987203549674303614394311883443100712955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime114076961.2 (lucasChecks_of_half (114076961) (runP 114076961 1237) 3 1265 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 114076961 1237) (runQ 114076961 1237 1) 2 1265 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain567 : intervalExcluded (runQ 116063459 497 3) 1349809821319212303657447416458512655923729272883765862246606243561030545245834668384407696427342805774998989364370993722398406160835875450300983070973750385811156511410380543572016394847644084945324406558485644875069900026468848260851479447973144290481058972350222992079016689526749244705047599569356748830244588985586910092345485036286397180987203549674303614394311883443100712955 :=
  intervalExcluded_join _ 563681617744512778598140613301024359871171106302755556619504666937717284562460148705365289962690786545209771955677730382168774247863766272467653175832247897398744559649709698508660875757581243487408314860121914027978832016337545809831646912424488612427488085944594021148273178136567549583135066690689165560593202323564603839493296728030707465425050121929601074609014589193495511035 _ _ midreplayChain566 rw567 (by decide +kernel)
private theorem smallPrime13807 : IsPrimeNat 13807 :=
  primeNatOfCompact 13807 5 14 [2,3,3,13,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime59 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime138071 : IsPrimeNat 138071 :=
  primeNatOfCompact 138071 13 18 [2,5,13807]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13807 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70692353 : IsPrimeNat 70692353 :=
  primeNatOfCompact 70692353 3 27 [2,2,2,2,2,2,2,2,2,138071]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime138071 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw568 : intervalExcluded (runQ 70692353 1237 3) 3345854641817279191092598052054461251909675638541335416650394872346585331925208496992429122362702368197086425918704475698106022826438529771027510156070879763623733540477858601107891151004874222458182722730419943530616397550977718095402238694221970050644023053426158622327467216063596243563066368521497176673210555141244401152213359756011585849190084291127948478148487032590376632330 :=
  replay_one_prime 70692353 1237 3 3 3 1267 24 3345854641817279191092598052054461251909675638541335416650394872346585331925208496992429122362702368197086425918704475698106022826438529771027510156070879763623733540477858601107891151004874222458182722730419943530616397550977718095402238694221970050644023053426158622327467216063596243563066368521497176673210555141244401152213359756011585849190084291127948478148487032590376632330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime70692353.2 (lucasChecks_of_half (70692353) (runP 70692353 1237) 3 1267 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 70692353 1237) (runQ 70692353 1237 3) 3 1267 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain568 : intervalExcluded (runQ 116063459 497 3) 3345854641817279191092598052054461251909675638541335416650394872346585331925208496992429122362702368197086425918704475698106022826438529771027510156070879763623733540477858601107891151004874222458182722730419943530616397550977718095402238694221970050644023053426158622327467216063596243563066368521497176673210555141244401152213359756011585849190084291127948478148487032590376632330 :=
  intervalExcluded_join _ 1349809821319212303657447416458512655923729272883765862246606243561030545245834668384407696427342805774998989364370993722398406160835875450300983070973750385811156511410380543572016394847644084945324406558485644875069900026468848260851479447973144290481058972350222992079016689526749244705047599569356748830244588985586910092345485036286397180987203549674303614394311883443100712955 _ _ midreplayChain567 rw568 (by decide +kernel)
private theorem smallPrime19559 : IsPrimeNat 19559 :=
  primeNatOfCompact 19559 13 15 [2,7,11,127]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime127 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime273827 : IsPrimeNat 273827 :=
  primeNatOfCompact 273827 2 19 [2,7,19559]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19559 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87076987 : IsPrimeNat 87076987 :=
  primeNatOfCompact 87076987 3 27 [2,3,53,273827]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime273827 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw569 : intervalExcluded (runQ 87076987 1238 3) 8242672051089115013561386940252834580977734628566701211326379752678207512556331666167606269560681999094496349487744245468977219481702387616688200448004665179432545367266370867482937605810531433452958766015933347906985587296360572292253604814870526695138268690841000010746474162943648552029098928193368209817824532118683951090270478016216097173602608201411900519661740200005531074570 :=
  replay_one_prime 87076987 1238 3 3 3 1268 24 8242672051089115013561386940252834580977734628566701211326379752678207512556331666167606269560681999094496349487744245468977219481702387616688200448004665179432545367266370867482937605810531433452958766015933347906985587296360572292253604814870526695138268690841000010746474162943648552029098928193368209817824532118683951090270478016216097173602608201411900519661740200005531074570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87076987.2 (lucasChecks_of_half (87076987) (runP 87076987 1238) 3 1268 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 87076987 1238) (runQ 87076987 1238 3) 3 1268 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain569 : intervalExcluded (runQ 116063459 497 3) 8242672051089115013561386940252834580977734628566701211326379752678207512556331666167606269560681999094496349487744245468977219481702387616688200448004665179432545367266370867482937605810531433452958766015933347906985587296360572292253604814870526695138268690841000010746474162943648552029098928193368209817824532118683951090270478016216097173602608201411900519661740200005531074570 :=
  intervalExcluded_join _ 3345854641817279191092598052054461251909675638541335416650394872346585331925208496992429122362702368197086425918704475698106022826438529771027510156070879763623733540477858601107891151004874222458182722730419943530616397550977718095402238694221970050644023053426158622327467216063596243563066368521497176673210555141244401152213359756011585849190084291127948478148487032590376632330 _ _ midreplayChain568 rw569 (by decide +kernel)
private theorem smallPrime1453 : IsPrimeNat 1453 :=
  primeNatOfCompact 1453 2 11 [2,2,3,11,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime108649529 : IsPrimeNat 108649529 :=
  primeNatOfCompact 108649529 3 27 [2,2,2,13,719,1453]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime719 (PrimeFactors.cons smallPrime1453 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw570 : intervalExcluded (runQ 108649529 1241 1) 20569440145013200405068524101441902626652509850410006301534999721651456194815445819155310374834515946685097289001577501588674835715585531978239107389723897119868112603037659359787967546642418931751940695514702747936997863041309860519721577221954519887296961323094958833534269076501157963113574263717100751781404912858098394833457522343227914400165329888020588642004880395114423255035 :=
  replay_one_prime 108649529 1241 1 3 2 1269 6 20569440145013200405068524101441902626652509850410006301534999721651456194815445819155310374834515946685097289001577501588674835715585531978239107389723897119868112603037659359787967546642418931751940695514702747936997863041309860519721577221954519887296961323094958833534269076501157963113574263717100751781404912858098394833457522343227914400165329888020588642004880395114423255035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime108649529.2 (lucasChecks_of_half (108649529) (runP 108649529 1241) 3 1269 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 108649529 1241) (runQ 108649529 1241 1) 2 1269 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain570 : intervalExcluded (runQ 116063459 497 3) 20569440145013200405068524101441902626652509850410006301534999721651456194815445819155310374834515946685097289001577501588674835715585531978239107389723897119868112603037659359787967546642418931751940695514702747936997863041309860519721577221954519887296961323094958833534269076501157963113574263717100751781404912858098394833457522343227914400165329888020588642004880395114423255035 :=
  intervalExcluded_join _ 8242672051089115013561386940252834580977734628566701211326379752678207512556331666167606269560681999094496349487744245468977219481702387616688200448004665179432545367266370867482937605810531433452958766015933347906985587296360572292253604814870526695138268690841000010746474162943648552029098928193368209817824532118683951090270478016216097173602608201411900519661740200005531074570 _ _ midreplayChain569 rw570 (by decide +kernel)
private theorem smallPrime1279 : IsPrimeNat 1279 :=
  primeNatOfCompact 1279 3 11 [2,3,3,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime71 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1979893 : IsPrimeNat 1979893 :=
  primeNatOfCompact 1979893 2 21 [2,2,3,3,43,1279]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime1279 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67316363 : IsPrimeNat 67316363 :=
  primeNatOfCompact 67316363 2 27 [2,17,1979893]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime1979893 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw571 : intervalExcluded (runQ 67316363 1241 3) 50977115584494848137237292884607422113220346420508668124145020397376536613933973658333713589132129248212117175280017961958263507244314715002409328579515013941595508623363032899437030284852887084596045172501031348869425813294159740581109977980875445128676124761568751294200251161454246869870700511323452990375685835285641009500422265765637727798873628131668874385967290348736106987530 :=
  replay_one_prime 67316363 1241 3 3 3 1271 24 50977115584494848137237292884607422113220346420508668124145020397376536613933973658333713589132129248212117175280017961958263507244314715002409328579515013941595508623363032899437030284852887084596045172501031348869425813294159740581109977980875445128676124761568751294200251161454246869870700511323452990375685835285641009500422265765637727798873628131668874385967290348736106987530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67316363.2 (lucasChecks_of_half (67316363) (runP 67316363 1241) 3 1271 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67316363 1241) (runQ 67316363 1241 3) 3 1271 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain571 : intervalExcluded (runQ 116063459 497 3) 50977115584494848137237292884607422113220346420508668124145020397376536613933973658333713589132129248212117175280017961958263507244314715002409328579515013941595508623363032899437030284852887084596045172501031348869425813294159740581109977980875445128676124761568751294200251161454246869870700511323452990375685835285641009500422265765637727798873628131668874385967290348736106987530 :=
  intervalExcluded_join _ 20569440145013200405068524101441902626652509850410006301534999721651456194815445819155310374834515946685097289001577501588674835715585531978239107389723897119868112603037659359787967546642418931751940695514702747936997863041309860519721577221954519887296961323094958833534269076501157963113574263717100751781404912858098394833457522343227914400165329888020588642004880395114423255035 _ _ midreplayChain570 rw571 (by decide +kernel)
private theorem smallPrime80027377 : IsPrimeNat 80027377 :=
  primeNatOfCompact 80027377 5 27 [2,2,2,2,3,11,13,89,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime89 (PrimeFactors.cons smallPrime131 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw572 : intervalExcluded (runQ 80027377 1244 1) 121205741529825209553773324804725283998270118873316067766133959138985031219158336378438665475955675447272683972968328012860873424180180524730528511962231901859116178041544652128833826342232404452908384243182302307235227884608778803385640049696006839744309351567109992892521582403148752481063556302760288502293933555916082268257745128673124663255614092337426805118733103700411322204155 :=
  replay_one_prime 80027377 1244 1 3 2 1272 6 121205741529825209553773324804725283998270118873316067766133959138985031219158336378438665475955675447272683972968328012860873424180180524730528511962231901859116178041544652128833826342232404452908384243182302307235227884608778803385640049696006839744309351567109992892521582403148752481063556302760288502293933555916082268257745128673124663255614092337426805118733103700411322204155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80027377.2 (lucasChecks_of_half (80027377) (runP 80027377 1244) 3 1272 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80027377 1244) (runQ 80027377 1244 1) 2 1272 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain572 : intervalExcluded (runQ 116063459 497 3) 121205741529825209553773324804725283998270118873316067766133959138985031219158336378438665475955675447272683972968328012860873424180180524730528511962231901859116178041544652128833826342232404452908384243182302307235227884608778803385640049696006839744309351567109992892521582403148752481063556302760288502293933555916082268257745128673124663255614092337426805118733103700411322204155 :=
  intervalExcluded_join _ 50977115584494848137237292884607422113220346420508668124145020397376536613933973658333713589132129248212117175280017961958263507244314715002409328579515013941595508623363032899437030284852887084596045172501031348869425813294159740581109977980875445128676124761568751294200251161454246869870700511323452990375685835285641009500422265765637727798873628131668874385967290348736106987530 _ _ midreplayChain571 rw572 (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime519787 : IsPrimeNat 519787 :=
  primeNatOfCompact 519787 2 19 [2,3,3,67,431]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime431 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime24949777 : IsPrimeNat 24949777 :=
  primeNatOfCompact 24949777 5 25 [2,2,2,2,3,519787]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime519787 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime99799109 : IsPrimeNat 99799109 :=
  primeNatOfCompact 99799109 2 27 [2,2,24949777]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime24949777 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw573 : intervalExcluded (runQ 99799109 1245 1) 302302173676412081810575033678266934396695655909877626963677429955329243891354472369885761110212004902547045632666911497130680884241928154842791126164901929921187797921491823133790054821252557992195326009478808603978610877023020213594481807253965189047439630734500544624122484661825772249706054751408659391944809711447288573329648082572247585693963845975332229208667002995878595133435 :=
  replay_one_prime 99799109 1245 1 3 2 1273 6 302302173676412081810575033678266934396695655909877626963677429955329243891354472369885761110212004902547045632666911497130680884241928154842791126164901929921187797921491823133790054821252557992195326009478808603978610877023020213594481807253965189047439630734500544624122484661825772249706054751408659391944809711447288573329648082572247585693963845975332229208667002995878595133435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime99799109.2 (lucasChecks_of_half (99799109) (runP 99799109 1245) 3 1273 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 99799109 1245) (runQ 99799109 1245 1) 2 1273 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain573 : intervalExcluded (runQ 116063459 497 3) 302302173676412081810575033678266934396695655909877626963677429955329243891354472369885761110212004902547045632666911497130680884241928154842791126164901929921187797921491823133790054821252557992195326009478808603978610877023020213594481807253965189047439630734500544624122484661825772249706054751408659391944809711447288573329648082572247585693963845975332229208667002995878595133435 :=
  intervalExcluded_join _ 121205741529825209553773324804725283998270118873316067766133959138985031219158336378438665475955675447272683972968328012860873424180180524730528511962231901859116178041544652128833826342232404452908384243182302307235227884608778803385640049696006839744309351567109992892521582403148752481063556302760288502293933555916082268257745128673124663255614092337426805118733103700411322204155 _ _ midreplayChain572 rw573 (by decide +kernel)
private theorem smallPrime1201 : IsPrimeNat 1201 :=
  primeNatOfCompact 1201 11 11 [2,2,2,2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime293 : IsPrimeNat 293 :=
  primeNatOfCompact 293 2 9 [2,2,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime73 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime120347407 : IsPrimeNat 120347407 :=
  primeNatOfCompact 120347407 3 27 [2,3,3,19,293,1201]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime293 (PrimeFactors.cons smallPrime1201 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw574 : intervalExcluded (runQ 120347407 1246 1) 729090331506263269532287517358839302031873482095275982722287868913699426586966832891642273796962576295001283777035269791399948962730382975976757561564117805406672835924647994319353035108271234094441338604745099216028385634419168251585934199306098032801558569985522535789391279624510547003474353694521696685022599467919085269207213121714180576507528627632910425057857695643659917066235 :=
  replay_one_prime 120347407 1246 1 3 2 1274 6 729090331506263269532287517358839302031873482095275982722287868913699426586966832891642273796962576295001283777035269791399948962730382975976757561564117805406672835924647994319353035108271234094441338604745099216028385634419168251585934199306098032801558569985522535789391279624510547003474353694521696685022599467919085269207213121714180576507528627632910425057857695643659917066235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime120347407.2 (lucasChecks_of_half (120347407) (runP 120347407 1246) 3 1274 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 120347407 1246) (runQ 120347407 1246 1) 2 1274 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain574 : intervalExcluded (runQ 116063459 497 3) 729090331506263269532287517358839302031873482095275982722287868913699426586966832891642273796962576295001283777035269791399948962730382975976757561564117805406672835924647994319353035108271234094441338604745099216028385634419168251585934199306098032801558569985522535789391279624510547003474353694521696685022599467919085269207213121714180576507528627632910425057857695643659917066235 :=
  intervalExcluded_join _ 302302173676412081810575033678266934396695655909877626963677429955329243891354472369885761110212004902547045632666911497130680884241928154842791126164901929921187797921491823133790054821252557992195326009478808603978610877023020213594481807253965189047439630734500544624122484661825772249706054751408659391944809711447288573329648082572247585693963845975332229208667002995878595133435 _ _ midreplayChain573 rw574 (by decide +kernel)
private theorem smallPrime312937 : IsPrimeNat 312937 :=
  primeNatOfCompact 312937 5 19 [2,2,2,3,13,17,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime59 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71349637 : IsPrimeNat 71349637 :=
  primeNatOfCompact 71349637 2 27 [2,2,3,19,312937]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime312937 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw575 : intervalExcluded (runQ 71349637 1246 3) 1729005444817985900022320352716345037373594110836935299555012805768088993029595808669424396298555614787218357335291999629487723995892636198033626846803768946712835922455203168522406174644823323868719937679842135912163355433551546668307729452829033417456357726185363617643796056268144566882752459300223458810391014368341808289396112506717942062059148323776226539933472786225684660879370 :=
  replay_one_prime 71349637 1246 3 3 3 1276 24 1729005444817985900022320352716345037373594110836935299555012805768088993029595808669424396298555614787218357335291999629487723995892636198033626846803768946712835922455203168522406174644823323868719937679842135912163355433551546668307729452829033417456357726185363617643796056268144566882752459300223458810391014368341808289396112506717942062059148323776226539933472786225684660879370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71349637.2 (lucasChecks_of_half (71349637) (runP 71349637 1246) 3 1276 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71349637 1246) (runQ 71349637 1246 3) 3 1276 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain575 : intervalExcluded (runQ 116063459 497 3) 1729005444817985900022320352716345037373594110836935299555012805768088993029595808669424396298555614787218357335291999629487723995892636198033626846803768946712835922455203168522406174644823323868719937679842135912163355433551546668307729452829033417456357726185363617643796056268144566882752459300223458810391014368341808289396112506717942062059148323776226539933472786225684660879370 :=
  intervalExcluded_join _ 729090331506263269532287517358839302031873482095275982722287868913699426586966832891642273796962576295001283777035269791399948962730382975976757561564117805406672835924647994319353035108271234094441338604745099216028385634419168251585934199306098032801558569985522535789391279624510547003474353694521696685022599467919085269207213121714180576507528627632910425057857695643659917066235 _ _ midreplayChain574 rw575 (by decide +kernel)
#print axioms midreplayChain575
end Erdos287
