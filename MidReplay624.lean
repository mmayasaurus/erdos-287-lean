module

public import CompactPrime
public import MidReplay576

@[expose] public section

namespace Erdos287
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime42283 : IsPrimeNat 42283 :=
  primeNatOfCompact 42283 2 16 [2,3,3,3,3,3,3,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime193 : IsPrimeNat 193 :=
  primeNatOfCompact 193 5 8 [2,2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime81606191 : IsPrimeNat 81606191 :=
  primeNatOfCompact 81606191 7 27 [2,5,193,42283]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime193 (PrimeFactors.cons smallPrime42283 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw576 : intervalExcluded (runQ 81606191 1249 1) 3955102072063983103166407951506674713476444438405036648192858781747034594448486520403082166890340942433895371532446337814890479024135685093120963653480006021202785108480383683360425956130507274448659582102969751425531765682600328457433755871915412587462113164427409344378040519894024204794375388325346684591020467370468779274934291028858721819238763931130093465705511787986682862632955 :=
  replay_one_prime 81606191 1249 1 3 2 1277 6 3955102072063983103166407951506674713476444438405036648192858781747034594448486520403082166890340942433895371532446337814890479024135685093120963653480006021202785108480383683360425956130507274448659582102969751425531765682600328457433755871915412587462113164427409344378040519894024204794375388325346684591020467370468779274934291028858721819238763931130093465705511787986682862632955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime81606191.2 (lucasChecks_of_half (81606191) (runP 81606191 1249) 3 1277 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 81606191 1249) (runQ 81606191 1249 1) 2 1277 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain576 : intervalExcluded (runQ 116063459 497 3) 3955102072063983103166407951506674713476444438405036648192858781747034594448486520403082166890340942433895371532446337814890479024135685093120963653480006021202785108480383683360425956130507274448659582102969751425531765682600328457433755871915412587462113164427409344378040519894024204794375388325346684591020467370468779274934291028858721819238763931130093465705511787986682862632955 :=
  intervalExcluded_join _ 1729005444817985900022320352716345037373594110836935299555012805768088993029595808669424396298555614787218357335291999629487723995892636198033626846803768946712835922455203168522406174644823323868719937679842135912163355433551546668307729452829033417456357726185363617643796056268144566882752459300223458810391014368341808289396112506717942062059148323776226539933472786225684660879370 _ _ midreplayChain575 rw576 (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime727 : IsPrimeNat 727 :=
  primeNatOfCompact 727 5 10 [2,3,11,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2909 : IsPrimeNat 2909 :=
  primeNatOfCompact 2909 2 12 [2,2,727]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime727 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime471259 : IsPrimeNat 471259 :=
  primeNatOfCompact 471259 3 19 [2,3,3,3,3,2909]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2909 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime98964391 : IsPrimeNat 98964391 :=
  primeNatOfCompact 98964391 6 27 [2,3,5,7,471259]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime471259 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw577 : intervalExcluded (runQ 98964391 1248 3) 9592759154869762291421094131900252407425701726284258585750865884295400938282401867363227409284742995793946888206736387488809690635404423583708114922304946852982434035295927650148538074741127641575170597268408244694305926910208094437097329360876132798108963691018036351533232419207888037973360146928226180889129468666263669271300597198263225638833611436099392057316469027243856672849930 :=
  replay_one_prime 98964391 1248 3 3 3 1278 24 9592759154869762291421094131900252407425701726284258585750865884295400938282401867363227409284742995793946888206736387488809690635404423583708114922304946852982434035295927650148538074741127641575170597268408244694305926910208094437097329360876132798108963691018036351533232419207888037973360146928226180889129468666263669271300597198263225638833611436099392057316469027243856672849930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime98964391.2 (lucasChecks_of_half (98964391) (runP 98964391 1248) 3 1278 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 98964391 1248) (runQ 98964391 1248 3) 3 1278 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain577 : intervalExcluded (runQ 116063459 497 3) 9592759154869762291421094131900252407425701726284258585750865884295400938282401867363227409284742995793946888206736387488809690635404423583708114922304946852982434035295927650148538074741127641575170597268408244694305926910208094437097329360876132798108963691018036351533232419207888037973360146928226180889129468666263669271300597198263225638833611436099392057316469027243856672849930 :=
  intervalExcluded_join _ 3955102072063983103166407951506674713476444438405036648192858781747034594448486520403082166890340942433895371532446337814890479024135685093120963653480006021202785108480383683360425956130507274448659582102969751425531765682600328457433755871915412587462113164427409344378040519894024204794375388325346684591020467370468779274934291028858721819238763931130093465705511787986682862632955 _ _ midreplayChain576 rw577 (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11131 : IsPrimeNat 11131 :=
  primeNatOfCompact 11131 2 14 [2,3,5,7,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime53 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime197 : IsPrimeNat 197 :=
  primeNatOfCompact 197 2 8 [2,2,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime122797193 : IsPrimeNat 122797193 :=
  primeNatOfCompact 122797193 3 27 [2,2,2,7,197,11131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime197 (PrimeFactors.cons smallPrime11131 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw578 : intervalExcluded (runQ 122797193 1249 3) 23805813089741725182015384511104054621492462436169819393247337376348590232433101934819416759323635460150661347734096238203216931254112393534809041441592068475628301049051124656934967823564632980768629149462335397517232454001292587002419225988306705758498861462117908174471405321846075615650603757483916563126131761186680416886434814622774540866409197191052369809358145986408103616184330 :=
  replay_one_prime 122797193 1249 3 3 3 1279 24 23805813089741725182015384511104054621492462436169819393247337376348590232433101934819416759323635460150661347734096238203216931254112393534809041441592068475628301049051124656934967823564632980768629149462335397517232454001292587002419225988306705758498861462117908174471405321846075615650603757483916563126131761186680416886434814622774540866409197191052369809358145986408103616184330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime122797193.2 (lucasChecks_of_half (122797193) (runP 122797193 1249) 3 1279 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 122797193 1249) (runQ 122797193 1249 3) 3 1279 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain578 : intervalExcluded (runQ 116063459 497 3) 23805813089741725182015384511104054621492462436169819393247337376348590232433101934819416759323635460150661347734096238203216931254112393534809041441592068475628301049051124656934967823564632980768629149462335397517232454001292587002419225988306705758498861462117908174471405321846075615650603757483916563126131761186680416886434814622774540866409197191052369809358145986408103616184330 :=
  intervalExcluded_join _ 9592759154869762291421094131900252407425701726284258585750865884295400938282401867363227409284742995793946888206736387488809690635404423583708114922304946852982434035295927650148538074741127641575170597268408244694305926910208094437097329360876132798108963691018036351533232419207888037973360146928226180889129468666263669271300597198263225638833611436099392057316469027243856672849930 _ _ midreplayChain577 rw578 (by decide +kernel)
private theorem smallPrime127 : IsPrimeNat 127 :=
  primeNatOfCompact 127 3 7 [2,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11939 : IsPrimeNat 11939 :=
  primeNatOfCompact 11939 2 14 [2,47,127]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime127 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime72875657 : IsPrimeNat 72875657 :=
  primeNatOfCompact 72875657 3 27 [2,2,2,7,109,11939]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime109 (PrimeFactors.cons smallPrime11939 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw579 : intervalExcluded (runQ 72875657 1251 3) 56511528543950615644864642153647006439476170129839894690564826666748311558305571758401225757416810326828130825453892082379698479872166935629929627612782618447977094288902513788341575085226344235324083157386794300694625288611164788661935022678550168476775779811312891156405319152297861185221627379489336909223937259381700525666994081967587054812007615716118070264486897092554994189598730 :=
  replay_one_prime 72875657 1251 3 3 3 1281 24 56511528543950615644864642153647006439476170129839894690564826666748311558305571758401225757416810326828130825453892082379698479872166935629929627612782618447977094288902513788341575085226344235324083157386794300694625288611164788661935022678550168476775779811312891156405319152297861185221627379489336909223937259381700525666994081967587054812007615716118070264486897092554994189598730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72875657.2 (lucasChecks_of_half (72875657) (runP 72875657 1251) 3 1281 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72875657 1251) (runQ 72875657 1251 3) 3 1281 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain579 : intervalExcluded (runQ 116063459 497 3) 56511528543950615644864642153647006439476170129839894690564826666748311558305571758401225757416810326828130825453892082379698479872166935629929627612782618447977094288902513788341575085226344235324083157386794300694625288611164788661935022678550168476775779811312891156405319152297861185221627379489336909223937259381700525666994081967587054812007615716118070264486897092554994189598730 :=
  intervalExcluded_join _ 23805813089741725182015384511104054621492462436169819393247337376348590232433101934819416759323635460150661347734096238203216931254112393534809041441592068475628301049051124656934967823564632980768629149462335397517232454001292587002419225988306705758498861462117908174471405321846075615650603757483916563126131761186680416886434814622774540866409197191052369809358145986408103616184330 _ _ midreplayChain578 rw579 (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime173 : IsPrimeNat 173 :=
  primeNatOfCompact 173 2 8 [2,2,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime596851 : IsPrimeNat 596851 :=
  primeNatOfCompact 596851 3 20 [2,3,5,5,23,173]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime173 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78784333 : IsPrimeNat 78784333 :=
  primeNatOfCompact 78784333 2 27 [2,2,3,11,596851]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime596851 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw580 : intervalExcluded (runQ 78784333 1254 1) 122186838964501148539080085613739658492021140422074259995663332742245576050101204059656785466249812460329964303995895638080232950156253062343106986971286196937267284542746389259661677403717284761039010060417091320039213918803177698358630598721585410351234454132994011541027801562486425633302362413490290427309339924420448609346287165898584591362200971858536507328770532378914525135503355 :=
  replay_one_prime 78784333 1254 1 3 2 1282 6 122186838964501148539080085613739658492021140422074259995663332742245576050101204059656785466249812460329964303995895638080232950156253062343106986971286196937267284542746389259661677403717284761039010060417091320039213918803177698358630598721585410351234454132994011541027801562486425633302362413490290427309339924420448609346287165898584591362200971858536507328770532378914525135503355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime78784333.2 (lucasChecks_of_half (78784333) (runP 78784333 1254) 3 1282 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78784333 1254) (runQ 78784333 1254 1) 2 1282 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain580 : intervalExcluded (runQ 116063459 497 3) 122186838964501148539080085613739658492021140422074259995663332742245576050101204059656785466249812460329964303995895638080232950156253062343106986971286196937267284542746389259661677403717284761039010060417091320039213918803177698358630598721585410351234454132994011541027801562486425633302362413490290427309339924420448609346287165898584591362200971858536507328770532378914525135503355 :=
  intervalExcluded_join _ 56511528543950615644864642153647006439476170129839894690564826666748311558305571758401225757416810326828130825453892082379698479872166935629929627612782618447977094288902513788341575085226344235324083157386794300694625288611164788661935022678550168476775779811312891156405319152297861185221627379489336909223937259381700525666994081967587054812007615716118070264486897092554994189598730 _ _ midreplayChain579 rw580 (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime269 : IsPrimeNat 269 :=
  primeNatOfCompact 269 2 9 [2,2,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime67 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3229 : IsPrimeNat 3229 :=
  primeNatOfCompact 3229 6 12 [2,2,3,269]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime269 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime95061761 : IsPrimeNat 95061761 :=
  primeNatOfCompact 95061761 3 27 [2,2,2,2,2,2,2,2,5,23,3229]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime3229 PrimeFactors.nil))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw581 : intervalExcluded (runQ 95061761 1255 1) 294863093731818372230111544092728632526218989700672148305415209229652894409401033734240615631559976230266721882509030726404083500512180290159428941104179236139485615657152331020303879915091063486514063298345499615532500965062205563177090913823139375182524569542427653466189186788914266984966739935123831394789325562050890224950158981533006027032207360841245511831961127927481064740618235 :=
  replay_one_prime 95061761 1255 1 3 2 1283 6 294863093731818372230111544092728632526218989700672148305415209229652894409401033734240615631559976230266721882509030726404083500512180290159428941104179236139485615657152331020303879915091063486514063298345499615532500965062205563177090913823139375182524569542427653466189186788914266984966739935123831394789325562050890224950158981533006027032207360841245511831961127927481064740618235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime95061761.2 (lucasChecks_of_half (95061761) (runP 95061761 1255) 3 1283 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95061761 1255) (runQ 95061761 1255 1) 2 1283 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain581 : intervalExcluded (runQ 116063459 497 3) 294863093731818372230111544092728632526218989700672148305415209229652894409401033734240615631559976230266721882509030726404083500512180290159428941104179236139485615657152331020303879915091063486514063298345499615532500965062205563177090913823139375182524569542427653466189186788914266984966739935123831394789325562050890224950158981533006027032207360841245511831961127927481064740618235 :=
  intervalExcluded_join _ 122186838964501148539080085613739658492021140422074259995663332742245576050101204059656785466249812460329964303995895638080232950156253062343106986971286196937267284542746389259661677403717284761039010060417091320039213918803177698358630598721585410351234454132994011541027801562486425633302362413490290427309339924420448609346287165898584591362200971858536507328770532378914525135503355 _ _ midreplayChain580 rw581 (by decide +kernel)
private theorem smallPrime8609 : IsPrimeNat 8609 :=
  primeNatOfCompact 8609 3 14 [2,2,2,2,2,269]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime269 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime114775189 : IsPrimeNat 114775189 :=
  primeNatOfCompact 114775189 17 27 [2,2,3,11,101,8609]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime101 (PrimeFactors.cons smallPrime8609 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw582 : intervalExcluded (runQ 114775189 1254 3) 712020626510257241844770874049445861283977939316392408274238899546747411090691808741957608603287932708597109293513083474854541651991216312626973044341184475170517657459154748766876739316619240072265241672212828156469142916628633468519524903483189930805430102780775909367140148465247516254112265704139133015662911116635471400259606229796190636332956401422968644898448171994832233320939530 :=
  replay_one_prime 114775189 1254 3 3 3 1284 24 712020626510257241844770874049445861283977939316392408274238899546747411090691808741957608603287932708597109293513083474854541651991216312626973044341184475170517657459154748766876739316619240072265241672212828156469142916628633468519524903483189930805430102780775909367140148465247516254112265704139133015662911116635471400259606229796190636332956401422968644898448171994832233320939530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime114775189.2 (lucasChecks_of_half (114775189) (runP 114775189 1254) 3 1284 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 114775189 1254) (runQ 114775189 1254 3) 3 1284 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain582 : intervalExcluded (runQ 116063459 497 3) 712020626510257241844770874049445861283977939316392408274238899546747411090691808741957608603287932708597109293513083474854541651991216312626973044341184475170517657459154748766876739316619240072265241672212828156469142916628633468519524903483189930805430102780775909367140148465247516254112265704139133015662911116635471400259606229796190636332956401422968644898448171994832233320939530 :=
  intervalExcluded_join _ 294863093731818372230111544092728632526218989700672148305415209229652894409401033734240615631559976230266721882509030726404083500512180290159428941104179236139485615657152331020303879915091063486514063298345499615532500965062205563177090913823139375182524569542427653466189186788914266984966739935123831394789325562050890224950158981533006027032207360841245511831961127927481064740618235 _ _ midreplayChain581 rw582 (by decide +kernel)
private theorem smallPrime2179 : IsPrimeNat 2179 :=
  primeNatOfCompact 2179 7 12 [2,3,3,11,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime271 : IsPrimeNat 271 :=
  primeNatOfCompact 271 6 9 [2,3,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70861081 : IsPrimeNat 70861081 :=
  primeNatOfCompact 70861081 37 27 [2,2,2,3,5,271,2179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime271 (PrimeFactors.cons smallPrime2179 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw583 : intervalExcluded (runQ 70861081 1256 3) 1758378329965166452313971735910923437697278799867172235996262672209859975358883899735520930461857329321808362537777511572520403838136947538987063124936427322493907303856181629773811228199531542201833643458230285823694548138476089745565934263623456244543861400323614782512397406681610602595704402391514254527349593415409896170747473239279701057085819010263672801500999408157027333381816330 :=
  replay_one_prime 70861081 1256 3 3 3 1286 24 1758378329965166452313971735910923437697278799867172235996262672209859975358883899735520930461857329321808362537777511572520403838136947538987063124936427322493907303856181629773811228199531542201833643458230285823694548138476089745565934263623456244543861400323614782512397406681610602595704402391514254527349593415409896170747473239279701057085819010263672801500999408157027333381816330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime70861081.2 (lucasChecks_of_half (70861081) (runP 70861081 1256) 3 1286 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 70861081 1256) (runQ 70861081 1256 3) 3 1286 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain583 : intervalExcluded (runQ 116063459 497 3) 1758378329965166452313971735910923437697278799867172235996262672209859975358883899735520930461857329321808362537777511572520403838136947538987063124936427322493907303856181629773811228199531542201833643458230285823694548138476089745565934263623456244543861400323614782512397406681610602595704402391514254527349593415409896170747473239279701057085819010263672801500999408157027333381816330 :=
  intervalExcluded_join _ 712020626510257241844770874049445861283977939316392408274238899546747411090691808741957608603287932708597109293513083474854541651991216312626973044341184475170517657459154748766876739316619240072265241672212828156469142916628633468519524903483189930805430102780775909367140148465247516254112265704139133015662911116635471400259606229796190636332956401422968644898448171994832233320939530 _ _ midreplayChain582 rw583 (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime317 : IsPrimeNat 317 :=
  primeNatOfCompact 317 2 9 [2,2,79]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime79 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime15217 : IsPrimeNat 15217 :=
  primeNatOfCompact 15217 10 14 [2,2,2,2,3,317]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime317 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85610843 : IsPrimeNat 85610843 :=
  primeNatOfCompact 85610843 2 27 [2,29,97,15217]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime97 (PrimeFactors.cons smallPrime15217 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw584 : intervalExcluded (runQ 85610843 1257 3) 4248770947799965417347173153892685560631569164536366673543549024246999150420335196283145155546921032970655138645394137076901985372854801022848009903208274919964494096469819874355286185064754164080253146638294441415519462386948874755708430256416447377341424553115838984678994663855791764902831275394987309792888009935961614859365837902887084668807355304503432026747439110470927938140241930 :=
  replay_one_prime 85610843 1257 3 3 3 1287 24 4248770947799965417347173153892685560631569164536366673543549024246999150420335196283145155546921032970655138645394137076901985372854801022848009903208274919964494096469819874355286185064754164080253146638294441415519462386948874755708430256416447377341424553115838984678994663855791764902831275394987309792888009935961614859365837902887084668807355304503432026747439110470927938140241930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85610843.2 (lucasChecks_of_half (85610843) (runP 85610843 1257) 3 1287 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 85610843 1257) (runQ 85610843 1257 3) 3 1287 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain584 : intervalExcluded (runQ 116063459 497 3) 4248770947799965417347173153892685560631569164536366673543549024246999150420335196283145155546921032970655138645394137076901985372854801022848009903208274919964494096469819874355286185064754164080253146638294441415519462386948874755708430256416447377341424553115838984678994663855791764902831275394987309792888009935961614859365837902887084668807355304503432026747439110470927938140241930 :=
  intervalExcluded_join _ 1758378329965166452313971735910923437697278799867172235996262672209859975358883899735520930461857329321808362537777511572520403838136947538987063124936427322493907303856181629773811228199531542201833643458230285823694548138476089745565934263623456244543861400323614782512397406681610602595704402391514254527349593415409896170747473239279701057085819010263672801500999408157027333381816330 _ _ midreplayChain583 rw584 (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime89 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4297 : IsPrimeNat 4297 :=
  primeNatOfCompact 4297 5 13 [2,2,2,3,179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime179 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime360949 : IsPrimeNat 360949 :=
  primeNatOfCompact 360949 2 19 [2,2,3,7,4297]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime4297 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime106119007 : IsPrimeNat 106119007 :=
  primeNatOfCompact 106119007 5 27 [2,3,7,7,360949]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime360949 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw585 : intervalExcluded (runQ 106119007 1258 3) 10533136648379485405212575452577893112382047507520019322420048911535901417825066940100507005718885443664190608483940543611344215454013838871490031300232103746242437742955982585884541171026430439221618977163469685647987363882793779961801011592414030408536597952716610652368488591723723904698985534658491473862081962599302524307402214646510135595295105766219048556044137497773224243662684170 :=
  replay_one_prime 106119007 1258 3 3 3 1288 24 10533136648379485405212575452577893112382047507520019322420048911535901417825066940100507005718885443664190608483940543611344215454013838871490031300232103746242437742955982585884541171026430439221618977163469685647987363882793779961801011592414030408536597952716610652368488591723723904698985534658491473862081962599302524307402214646510135595295105766219048556044137497773224243662684170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime106119007.2 (lucasChecks_of_half (106119007) (runP 106119007 1258) 3 1288 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 106119007 1258) (runQ 106119007 1258 3) 3 1288 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain585 : intervalExcluded (runQ 116063459 497 3) 10533136648379485405212575452577893112382047507520019322420048911535901417825066940100507005718885443664190608483940543611344215454013838871490031300232103746242437742955982585884541171026430439221618977163469685647987363882793779961801011592414030408536597952716610652368488591723723904698985534658491473862081962599302524307402214646510135595295105766219048556044137497773224243662684170 :=
  intervalExcluded_join _ 4248770947799965417347173153892685560631569164536366673543549024246999150420335196283145155546921032970655138645394137076901985372854801022848009903208274919964494096469819874355286185064754164080253146638294441415519462386948874755708430256416447377341424553115838984678994663855791764902831275394987309792888009935961614859365837902887084668807355304503432026747439110470927938140241930 _ _ midreplayChain584 rw585 (by decide +kernel)
private theorem smallPrime2549 : IsPrimeNat 2549 :=
  primeNatOfCompact 2549 2 12 [2,2,7,7,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime130432331 : IsPrimeNat 130432331 :=
  primeNatOfCompact 130432331 2 27 [2,5,7,17,43,2549]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime2549 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw586 : intervalExcluded (runQ 130432331 1259 3) 25892846241760698985476857445398345231723388044114965180333576635628345299407643933727093828492845944913328529221324906830965428559527480506236818174377265566690303574667404097973295242056816170491108888443841528726408782354663448984568747428188503559787565101936080306666507687269116962059596668121636906750492357978469346581779292580577162785181608003163685083616000905833371537044930570 :=
  replay_one_prime 130432331 1259 3 3 3 1289 24 25892846241760698985476857445398345231723388044114965180333576635628345299407643933727093828492845944913328529221324906830965428559527480506236818174377265566690303574667404097973295242056816170491108888443841528726408782354663448984568747428188503559787565101936080306666507687269116962059596668121636906750492357978469346581779292580577162785181608003163685083616000905833371537044930570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime130432331.2 (lucasChecks_of_half (130432331) (runP 130432331 1259) 3 1289 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 130432331 1259) (runQ 130432331 1259 3) 3 1289 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain586 : intervalExcluded (runQ 116063459 497 3) 25892846241760698985476857445398345231723388044114965180333576635628345299407643933727093828492845944913328529221324906830965428559527480506236818174377265566690303574667404097973295242056816170491108888443841528726408782354663448984568747428188503559787565101936080306666507687269116962059596668121636906750492357978469346581779292580577162785181608003163685083616000905833371537044930570 :=
  intervalExcluded_join _ 10533136648379485405212575452577893112382047507520019322420048911535901417825066940100507005718885443664190608483940543611344215454013838871490031300232103746242437742955982585884541171026430439221618977163469685647987363882793779961801011592414030408536597952716610652368488591723723904698985534658491473862081962599302524307402214646510135595295105766219048556044137497773224243662684170 _ _ midreplayChain585 rw586 (by decide +kernel)
private theorem smallPrime8263 : IsPrimeNat 8263 :=
  primeNatOfCompact 8263 3 14 [2,3,3,3,3,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime33053 : IsPrimeNat 33053 :=
  primeNatOfCompact 33053 2 16 [2,2,8263]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime8263 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79789943 : IsPrimeNat 79789943 :=
  primeNatOfCompact 79789943 5 27 [2,17,71,33053]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime33053 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw587 : intervalExcluded (runQ 79789943 1261 3) 63358178448496803808293705442938364057406316653401358201159520816749566198400727599858062618879239499366629376173407456791461993567692040297163649299035408025087952184965809341711623412936921751554493347687774568043655352253974587900668530929698934608191489319999012739022295580265744635448350018444900010452718213401788070198865482012571705882688295963085233905439317684643482525467934730 :=
  replay_one_prime 79789943 1261 3 3 3 1291 24 63358178448496803808293705442938364057406316653401358201159520816749566198400727599858062618879239499366629376173407456791461993567692040297163649299035408025087952184965809341711623412936921751554493347687774568043655352253974587900668530929698934608191489319999012739022295580265744635448350018444900010452718213401788070198865482012571705882688295963085233905439317684643482525467934730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime79789943.2 (lucasChecks_of_half (79789943) (runP 79789943 1261) 3 1291 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 79789943 1261) (runQ 79789943 1261 3) 3 1291 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain587 : intervalExcluded (runQ 116063459 497 3) 63358178448496803808293705442938364057406316653401358201159520816749566198400727599858062618879239499366629376173407456791461993567692040297163649299035408025087952184965809341711623412936921751554493347687774568043655352253974587900668530929698934608191489319999012739022295580265744635448350018444900010452718213401788070198865482012571705882688295963085233905439317684643482525467934730 :=
  intervalExcluded_join _ 25892846241760698985476857445398345231723388044114965180333576635628345299407643933727093828492845944913328529221324906830965428559527480506236818174377265566690303574667404097973295242056816170491108888443841528726408782354663448984568747428188503559787565101936080306666507687269116962059596668121636906750492357978469346581779292580577162785181608003163685083616000905833371537044930570 _ _ midreplayChain586 rw587 (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2129 : IsPrimeNat 2129 :=
  primeNatOfCompact 2129 3 12 [2,2,2,2,7,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4259 : IsPrimeNat 4259 :=
  primeNatOfCompact 4259 2 13 [2,2129]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2129 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2,2,2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime227 : IsPrimeNat 227 :=
  primeNatOfCompact 227 2 8 [2,113]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime113 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime98612887 : IsPrimeNat 98612887 :=
  primeNatOfCompact 98612887 5 27 [2,3,17,227,4259]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime227 (PrimeFactors.cons smallPrime4259 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw588 : intervalExcluded (runQ 98612887 1262 3) 156609533907486326536376566597015010845611723703777712986647129081826081234872182613856093244093745283086064975468618192684604979263753629216745909163850584542387538586847629543431374708627201370826529524849672464610302988153942943348642148172142596530943169383509134311444892861681711082468735056129939595446827679048032721729574096973756860851668390990836535438699489237455637173984296970 :=
  replay_one_prime 98612887 1262 3 3 3 1292 24 156609533907486326536376566597015010845611723703777712986647129081826081234872182613856093244093745283086064975468618192684604979263753629216745909163850584542387538586847629543431374708627201370826529524849672464610302988153942943348642148172142596530943169383509134311444892861681711082468735056129939595446827679048032721729574096973756860851668390990836535438699489237455637173984296970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime98612887.2 (lucasChecks_of_half (98612887) (runP 98612887 1262) 3 1292 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 98612887 1262) (runQ 98612887 1262 3) 3 1292 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain588 : intervalExcluded (runQ 116063459 497 3) 156609533907486326536376566597015010845611723703777712986647129081826081234872182613856093244093745283086064975468618192684604979263753629216745909163850584542387538586847629543431374708627201370826529524849672464610302988153942943348642148172142596530943169383509134311444892861681711082468735056129939595446827679048032721729574096973756860851668390990836535438699489237455637173984296970 :=
  intervalExcluded_join _ 63358178448496803808293705442938364057406316653401358201159520816749566198400727599858062618879239499366629376173407456791461993567692040297163649299035408025087952184965809341711623412936921751554493347687774568043655352253974587900668530929698934608191489319999012739022295580265744635448350018444900010452718213401788070198865482012571705882688295963085233905439317684643482525467934730 _ _ midreplayChain587 rw588 (by decide +kernel)
private theorem smallPrime14983 : IsPrimeNat 14983 :=
  primeNatOfCompact 14983 3 14 [2,3,11,227]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime227 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4013 : IsPrimeNat 4013 :=
  primeNatOfCompact 4013 2 12 [2,2,17,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime120253559 : IsPrimeNat 120253559 :=
  primeNatOfCompact 120253559 31 27 [2,4013,14983]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime4013 (PrimeFactors.cons smallPrime14983 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw589 : intervalExcluded (runQ 120253559 1265 1) 381955227123741088927564307036088981567052373337450950635383725237087693974855332435691045662989840261558548967445786887518494682456413097660959423602388741249457342676079609013194550951033589941476288935375191963575520963986106173336342868353615727493039925808212253434183765434043533942508100320147609162025673655923604928764288600845960267202822996236823079193153323100382133113784893435 :=
  replay_one_prime 120253559 1265 1 3 2 1293 6 381955227123741088927564307036088981567052373337450950635383725237087693974855332435691045662989840261558548967445786887518494682456413097660959423602388741249457342676079609013194550951033589941476288935375191963575520963986106173336342868353615727493039925808212253434183765434043533942508100320147609162025673655923604928764288600845960267202822996236823079193153323100382133113784893435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime120253559.2 (lucasChecks_of_half (120253559) (runP 120253559 1265) 3 1293 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 120253559 1265) (runQ 120253559 1265 1) 2 1293 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain589 : intervalExcluded (runQ 116063459 497 3) 381955227123741088927564307036088981567052373337450950635383725237087693974855332435691045662989840261558548967445786887518494682456413097660959423602388741249457342676079609013194550951033589941476288935375191963575520963986106173336342868353615727493039925808212253434183765434043533942508100320147609162025673655923604928764288600845960267202822996236823079193153323100382133113784893435 :=
  intervalExcluded_join _ 156609533907486326536376566597015010845611723703777712986647129081826081234872182613856093244093745283086064975468618192684604979263753629216745909163850584542387538586847629543431374708627201370826529524849672464610302988153942943348642148172142596530943169383509134311444892861681711082468735056129939595446827679048032721729574096973756860851668390990836535438699489237455637173984296970 _ _ midreplayChain588 rw589 (by decide +kernel)
private theorem smallPrime8521 : IsPrimeNat 8521 :=
  primeNatOfCompact 8521 13 14 [2,2,2,3,5,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime71 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime357883 : IsPrimeNat 357883 :=
  primeNatOfCompact 357883 2 19 [2,3,7,8521]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime8521 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70145069 : IsPrimeNat 70145069 :=
  primeNatOfCompact 70145069 2 27 [2,2,7,7,357883]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime357883 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw590 : intervalExcluded (runQ 70145069 1263 5) 891192775808173468561013959478193808872155437973166589320972537643815020989677704548253294048871288423022971481829106612446457348577539770874697766734364571106501106202445079358476323744705694332508204575827294431202669177708143592490388769560567986332428884389922439926665527963319526780943680178835326939648349480159452959123184325621608964245306238822210500424231242135813997941919580230 :=
  replay_one_prime 70145069 1263 5 3 3 1295 96 891192775808173468561013959478193808872155437973166589320972537643815020989677704548253294048871288423022971481829106612446457348577539770874697766734364571106501106202445079358476323744705694332508204575827294431202669177708143592490388769560567986332428884389922439926665527963319526780943680178835326939648349480159452959123184325621608964245306238822210500424231242135813997941919580230
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime70145069.2 (lucasChecks_of_half (70145069) (runP 70145069 1263) 3 1295 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 70145069 1263) (runQ 70145069 1263 5) 3 1295 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain590 : intervalExcluded (runQ 116063459 497 3) 891192775808173468561013959478193808872155437973166589320972537643815020989677704548253294048871288423022971481829106612446457348577539770874697766734364571106501106202445079358476323744705694332508204575827294431202669177708143592490388769560567986332428884389922439926665527963319526780943680178835326939648349480159452959123184325621608964245306238822210500424231242135813997941919580230 :=
  intervalExcluded_join _ 381955227123741088927564307036088981567052373337450950635383725237087693974855332435691045662989840261558548967445786887518494682456413097660959423602388741249457342676079609013194550951033589941476288935375191963575520963986106173336342868353615727493039925808212253434183765434043533942508100320147609162025673655923604928764288600845960267202822996236823079193153323100382133113784893435 _ _ midreplayChain589 rw590 (by decide +kernel)
private theorem smallPrime191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime788449 : IsPrimeNat 788449 :=
  primeNatOfCompact 788449 11 20 [2,2,2,2,2,3,43,191]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime191 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85152493 : IsPrimeNat 85152493 :=
  primeNatOfCompact 85152493 5 27 [2,2,3,3,3,788449]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime788449 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw591 : intervalExcluded (runQ 85152493 1264 5) 2163724056031823437921985970457001958687347041512554565595708196249894488466990710602942219180751081600402862757057167568331871546082519793276682227198710489559696283152731981857686950121519886842196835320974640662536785550417191928417168775392747237363078116040079163266581343964117285592166692710004003998659335599793378405132547219397667938045244200534312907494633667730833838342972375110 :=
  replay_one_prime 85152493 1264 5 3 3 1296 96 2163724056031823437921985970457001958687347041512554565595708196249894488466990710602942219180751081600402862757057167568331871546082519793276682227198710489559696283152731981857686950121519886842196835320974640662536785550417191928417168775392747237363078116040079163266581343964117285592166692710004003998659335599793378405132547219397667938045244200534312907494633667730833838342972375110
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85152493.2 (lucasChecks_of_half (85152493) (runP 85152493 1264) 3 1296 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 85152493 1264) (runQ 85152493 1264 5) 3 1296 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain591 : intervalExcluded (runQ 116063459 497 3) 2163724056031823437921985970457001958687347041512554565595708196249894488466990710602942219180751081600402862757057167568331871546082519793276682227198710489559696283152731981857686950121519886842196835320974640662536785550417191928417168775392747237363078116040079163266581343964117285592166692710004003998659335599793378405132547219397667938045244200534312907494633667730833838342972375110 :=
  intervalExcluded_join _ 891192775808173468561013959478193808872155437973166589320972537643815020989677704548253294048871288423022971481829106612446457348577539770874697766734364571106501106202445079358476323744705694332508204575827294431202669177708143592490388769560567986332428884389922439926665527963319526780943680178835326939648349480159452959123184325621608964245306238822210500424231242135813997941919580230 _ _ midreplayChain590 rw591 (by decide +kernel)
private theorem smallPrime409 : IsPrimeNat 409 :=
  primeNatOfCompact 409 21 9 [2,2,2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1637 : IsPrimeNat 1637 :=
  primeNatOfCompact 1637 2 11 [2,2,409]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime409 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1297 : IsPrimeNat 1297 :=
  primeNatOfCompact 1297 10 11 [2,2,2,2,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime106159451 : IsPrimeNat 106159451 :=
  primeNatOfCompact 106159451 2 27 [2,5,5,1297,1637]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1297 (PrimeFactors.cons smallPrime1637 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw592 : intervalExcluded (runQ 106159451 1265 5) 5395021327298817069248474297832185536603689162064744300350287338506673144697749846494998683666259884848115234608986381283496103141328851098954579670165907496791634489109662974732965404894603249554883605618265965217417214580834924376962115158978054960768583967798314442042692563847140793354684894512242343211242912249176797793204405537318396044686211065826494708072589151615836686090040770630 :=
  replay_one_prime 106159451 1265 5 3 3 1297 96 5395021327298817069248474297832185536603689162064744300350287338506673144697749846494998683666259884848115234608986381283496103141328851098954579670165907496791634489109662974732965404894603249554883605618265965217417214580834924376962115158978054960768583967798314442042692563847140793354684894512242343211242912249176797793204405537318396044686211065826494708072589151615836686090040770630
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime106159451.2 (lucasChecks_of_half (106159451) (runP 106159451 1265) 3 1297 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 106159451 1265) (runQ 106159451 1265 5) 3 1297 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain592 : intervalExcluded (runQ 116063459 497 3) 5395021327298817069248474297832185536603689162064744300350287338506673144697749846494998683666259884848115234608986381283496103141328851098954579670165907496791634489109662974732965404894603249554883605618265965217417214580834924376962115158978054960768583967798314442042692563847140793354684894512242343211242912249176797793204405537318396044686211065826494708072589151615836686090040770630 :=
  intervalExcluded_join _ 2163724056031823437921985970457001958687347041512554565595708196249894488466990710602942219180751081600402862757057167568331871546082519793276682227198710489559696283152731981857686950121519886842196835320974640662536785550417191928417168775392747237363078116040079163266581343964117285592166692710004003998659335599793378405132547219397667938045244200534312907494633667730833838342972375110 _ _ midreplayChain591 rw592 (by decide +kernel)
private theorem smallPrime1013 : IsPrimeNat 1013 :=
  primeNatOfCompact 1013 3 10 [2,2,11,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2027 : IsPrimeNat 2027 :=
  primeNatOfCompact 2027 2 11 [2,1013]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1013 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5525603 : IsPrimeNat 5525603 :=
  primeNatOfCompact 5525603 2 23 [2,29,47,2027]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime2027 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime132614473 : IsPrimeNat 132614473 :=
  primeNatOfCompact 132614473 5 27 [2,2,2,3,5525603]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5525603 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw593 : intervalExcluded (runQ 132614473 1266 5) 13478930107569850547960933314567731277640470240996774884804313292739900587227883086523594542140101355840159476351136933028937749793769564768818038327940592783468177479212890703472543822731890926674222795960129450012775863597209812176697941717373537984618278364039814788035795660917791085176833466608669828054105262524574015047861640158816588542292788060129453856130722757544239383451543797830 :=
  replay_one_prime 132614473 1266 5 3 3 1298 96 13478930107569850547960933314567731277640470240996774884804313292739900587227883086523594542140101355840159476351136933028937749793769564768818038327940592783468177479212890703472543822731890926674222795960129450012775863597209812176697941717373537984618278364039814788035795660917791085176833466608669828054105262524574015047861640158816588542292788060129453856130722757544239383451543797830
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime132614473.2 (lucasChecks_of_half (132614473) (runP 132614473 1266) 3 1298 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 132614473 1266) (runQ 132614473 1266 5) 3 1298 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain593 : intervalExcluded (runQ 116063459 497 3) 13478930107569850547960933314567731277640470240996774884804313292739900587227883086523594542140101355840159476351136933028937749793769564768818038327940592783468177479212890703472543822731890926674222795960129450012775863597209812176697941717373537984618278364039814788035795660917791085176833466608669828054105262524574015047861640158816588542292788060129453856130722757544239383451543797830 :=
  intervalExcluded_join _ 5395021327298817069248474297832185536603689162064744300350287338506673144697749846494998683666259884848115234608986381283496103141328851098954579670165907496791634489109662974732965404894603249554883605618265965217417214580834924376962115158978054960768583967798314442042692563847140793354684894512242343211242912249176797793204405537318396044686211065826494708072589151615836686090040770630 _ _ midreplayChain592 rw593 (by decide +kernel)
private theorem smallPrime383 : IsPrimeNat 383 :=
  primeNatOfCompact 383 5 9 [2,191]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime191 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime263 : IsPrimeNat 263 :=
  primeNatOfCompact 263 5 9 [2,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime131 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime137 : IsPrimeNat 137 :=
  primeNatOfCompact 137 3 8 [2,2,2,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime82799239 : IsPrimeNat 82799239 :=
  primeNatOfCompact 82799239 3 27 [2,3,137,263,383]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime137 (PrimeFactors.cons smallPrime263 (PrimeFactors.cons smallPrime383 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw594 : intervalExcluded (runQ 82799239 1270 3) 33662846300070785327176115390541295255009719838246601090549439639410941023250813330008853064891456414306556427834619071768735548533877653134265202050045126512852239770112140602864704998416016621643716019501159358452418139411277529913753021725309937290599862476025874797249624043176498342337822854823086242333165749199333537151333169568659453086329790461618922114880759020763730057838167326730 :=
  replay_one_prime 82799239 1270 3 3 3 1300 24 33662846300070785327176115390541295255009719838246601090549439639410941023250813330008853064891456414306556427834619071768735548533877653134265202050045126512852239770112140602864704998416016621643716019501159358452418139411277529913753021725309937290599862476025874797249624043176498342337822854823086242333165749199333537151333169568659453086329790461618922114880759020763730057838167326730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime82799239.2 (lucasChecks_of_half (82799239) (runP 82799239 1270) 3 1300 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 82799239 1270) (runQ 82799239 1270 3) 3 1300 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain594 : intervalExcluded (runQ 116063459 497 3) 33662846300070785327176115390541295255009719838246601090549439639410941023250813330008853064891456414306556427834619071768735548533877653134265202050045126512852239770112140602864704998416016621643716019501159358452418139411277529913753021725309937290599862476025874797249624043176498342337822854823086242333165749199333537151333169568659453086329790461618922114880759020763730057838167326730 :=
  intervalExcluded_join _ 13478930107569850547960933314567731277640470240996774884804313292739900587227883086523594542140101355840159476351136933028937749793769564768818038327940592783468177479212890703472543822731890926674222795960129450012775863597209812176697941717373537984618278364039814788035795660917791085176833466608669828054105262524574015047861640158816588542292788060129453856130722757544239383451543797830 _ _ midreplayChain593 rw594 (by decide +kernel)
private theorem smallPrime229 : IsPrimeNat 229 :=
  primeNatOfCompact 229 6 8 [2,2,3,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime26107 : IsPrimeNat 26107 :=
  primeNatOfCompact 26107 2 15 [2,3,19,229]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime229 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime939853 : IsPrimeNat 939853 :=
  primeNatOfCompact 939853 2 20 [2,2,3,3,26107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime26107 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93985301 : IsPrimeNat 93985301 :=
  primeNatOfCompact 93985301 2 27 [2,2,5,5,939853]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime939853 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw595 : intervalExcluded (runQ 93985301 1273 1) 76421300008056573570224013411300946557539261367445131125473685570742232419877088225791408251194097651718330699718664121551291381273603249590192693159880570373201090008041265652563805847354076416238264336012516543856578513008528531125282003775730203862094736048670619463249411938068179414804073856167375215480942408695081641718053241846691341325349242444177134098119542274414971842160712744955 :=
  replay_one_prime 93985301 1273 1 3 2 1301 6 76421300008056573570224013411300946557539261367445131125473685570742232419877088225791408251194097651718330699718664121551291381273603249590192693159880570373201090008041265652563805847354076416238264336012516543856578513008528531125282003775730203862094736048670619463249411938068179414804073856167375215480942408695081641718053241846691341325349242444177134098119542274414971842160712744955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93985301.2 (lucasChecks_of_half (93985301) (runP 93985301 1273) 3 1301 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93985301 1273) (runQ 93985301 1273 1) 2 1301 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain595 : intervalExcluded (runQ 116063459 497 3) 76421300008056573570224013411300946557539261367445131125473685570742232419877088225791408251194097651718330699718664121551291381273603249590192693159880570373201090008041265652563805847354076416238264336012516543856578513008528531125282003775730203862094736048670619463249411938068179414804073856167375215480942408695081641718053241846691341325349242444177134098119542274414971842160712744955 :=
  intervalExcluded_join _ 33662846300070785327176115390541295255009719838246601090549439639410941023250813330008853064891456414306556427834619071768735548533877653134265202050045126512852239770112140602864704998416016621643716019501159358452418139411277529913753021725309937290599862476025874797249624043176498342337822854823086242333165749199333537151333169568659453086329790461618922114880759020763730057838167326730 _ _ midreplayChain594 rw595 (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime149 : IsPrimeNat 149 :=
  primeNatOfCompact 149 2 8 [2,2,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime116719747 : IsPrimeNat 116719747 :=
  primeNatOfCompact 116719747 5 27 [2,3,11,11,13,83,149]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime83 (PrimeFactors.cons smallPrime149 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw596 : intervalExcluded (runQ 116719747 1270 5) 189814251961622407929585363113145818898989396849940816625082976219325700095661799472473936022252831340123232132511773249424268536322195937225229396815357131732242402582991238013421637493298838692275867798061399406110413974712740644310423409387309918495491555251445423153642869310172184691870903409910245960802021185514116284325690880553239408076916373651365264343146300079956547384555853578310 :=
  replay_one_prime 116719747 1270 5 3 3 1302 96 189814251961622407929585363113145818898989396849940816625082976219325700095661799472473936022252831340123232132511773249424268536322195937225229396815357131732242402582991238013421637493298838692275867798061399406110413974712740644310423409387309918495491555251445423153642869310172184691870903409910245960802021185514116284325690880553239408076916373651365264343146300079956547384555853578310
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime116719747.2 (lucasChecks_of_half (116719747) (runP 116719747 1270) 3 1302 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 116719747 1270) (runQ 116719747 1270 5) 3 1302 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain596 : intervalExcluded (runQ 116063459 497 3) 189814251961622407929585363113145818898989396849940816625082976219325700095661799472473936022252831340123232132511773249424268536322195937225229396815357131732242402582991238013421637493298838692275867798061399406110413974712740644310423409387309918495491555251445423153642869310172184691870903409910245960802021185514116284325690880553239408076916373651365264343146300079956547384555853578310 :=
  intervalExcluded_join _ 76421300008056573570224013411300946557539261367445131125473685570742232419877088225791408251194097651718330699718664121551291381273603249590192693159880570373201090008041265652563805847354076416238264336012516543856578513008528531125282003775730203862094736048670619463249411938068179414804073856167375215480942408695081641718053241846691341325349242444177134098119542274414971842160712744955 _ _ midreplayChain595 rw596 (by decide +kernel)
private theorem smallPrime2221 : IsPrimeNat 2221 :=
  primeNatOfCompact 2221 2 12 [2,2,3,5,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68642227 : IsPrimeNat 68642227 :=
  primeNatOfCompact 68642227 2 27 [2,3,3,17,101,2221]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime101 (PrimeFactors.cons smallPrime2221 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw597 : intervalExcluded (runQ 68642227 1272 5) 446514777691726169125064964737799919493153810525882050492940823371817503781955214643089867836089668708464664784222577849128074624054348529781921010616063837850282050975558433954738338750056744531894273691889367716737639025766709487431714262824015831518861322142953542016276293406296451643450790089808304771846547620596507348258066918351539779624824826948736732095803950784728670657825849999430 :=
  replay_one_prime 68642227 1272 5 3 3 1304 96 446514777691726169125064964737799919493153810525882050492940823371817503781955214643089867836089668708464664784222577849128074624054348529781921010616063837850282050975558433954738338750056744531894273691889367716737639025766709487431714262824015831518861322142953542016276293406296451643450790089808304771846547620596507348258066918351539779624824826948736732095803950784728670657825849999430
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68642227.2 (lucasChecks_of_half (68642227) (runP 68642227 1272) 3 1304 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68642227 1272) (runQ 68642227 1272 5) 3 1304 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain597 : intervalExcluded (runQ 116063459 497 3) 446514777691726169125064964737799919493153810525882050492940823371817503781955214643089867836089668708464664784222577849128074624054348529781921010616063837850282050975558433954738338750056744531894273691889367716737639025766709487431714262824015831518861322142953542016276293406296451643450790089808304771846547620596507348258066918351539779624824826948736732095803950784728670657825849999430 :=
  intervalExcluded_join _ 189814251961622407929585363113145818898989396849940816625082976219325700095661799472473936022252831340123232132511773249424268536322195937225229396815357131732242402582991238013421637493298838692275867798061399406110413974712740644310423409387309918495491555251445423153642869310172184691870903409910245960802021185514116284325690880553239408076916373651365264343146300079956547384555853578310 _ _ midreplayChain596 rw597 (by decide +kernel)
private theorem smallPrime139 : IsPrimeNat 139 :=
  primeNatOfCompact 139 2 8 [2,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85373801 : IsPrimeNat 85373801 :=
  primeNatOfCompact 85373801 3 27 [2,2,2,5,5,37,83,139]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime83 (PrimeFactors.cons smallPrime139 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw598 : intervalExcluded (runQ 85373801 1275 3) 1110705915010964586256085205731945366650896518326200562468822049124999880210686983854747032078508175280280149034789512321576287624443355095872524583389601316283816013541028661681488683038151814228689866813642226190143381082191314340800952584571570663665699373746408584568292372981627341712386187773892194370062543544743375521462084898033031626123483710275917678700531654641951502177683227279370 :=
  replay_one_prime 85373801 1275 3 3 3 1305 24 1110705915010964586256085205731945366650896518326200562468822049124999880210686983854747032078508175280280149034789512321576287624443355095872524583389601316283816013541028661681488683038151814228689866813642226190143381082191314340800952584571570663665699373746408584568292372981627341712386187773892194370062543544743375521462084898033031626123483710275917678700531654641951502177683227279370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85373801.2 (lucasChecks_of_half (85373801) (runP 85373801 1275) 3 1305 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 85373801 1275) (runQ 85373801 1275 3) 3 1305 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain598 : intervalExcluded (runQ 116063459 497 3) 1110705915010964586256085205731945366650896518326200562468822049124999880210686983854747032078508175280280149034789512321576287624443355095872524583389601316283816013541028661681488683038151814228689866813642226190143381082191314340800952584571570663665699373746408584568292372981627341712386187773892194370062543544743375521462084898033031626123483710275917678700531654641951502177683227279370 :=
  intervalExcluded_join _ 446514777691726169125064964737799919493153810525882050492940823371817503781955214643089867836089668708464664784222577849128074624054348529781921010616063837850282050975558433954738338750056744531894273691889367716737639025766709487431714262824015831518861322142953542016276293406296451643450790089808304771846547620596507348258066918351539779624824826948736732095803950784728670657825849999430 _ _ midreplayChain597 rw598 (by decide +kernel)
private theorem smallPrime35729 : IsPrimeNat 35729 :=
  primeNatOfCompact 35729 3 16 [2,2,2,2,7,11,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime29 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime105900757 : IsPrimeNat 105900757 :=
  primeNatOfCompact 105900757 2 27 [2,2,3,13,19,35729]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime35729 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw599 : intervalExcluded (runQ 105900757 1274 5) 2755519745549078059314969920186961182880272509347663049447079061189478372626775070733104380361776306360550936577300305289576044357642762286587378928626321916313707121525892605642954667572393479534585276665704264021263619155097461515524577968063899461643741470856395280727413799839617837309114855073615106352843807404891972385254453822431213065268533619473926457697931910728567140589272867799110 :=
  replay_one_prime 105900757 1274 5 3 3 1306 96 2755519745549078059314969920186961182880272509347663049447079061189478372626775070733104380361776306360550936577300305289576044357642762286587378928626321916313707121525892605642954667572393479534585276665704264021263619155097461515524577968063899461643741470856395280727413799839617837309114855073615106352843807404891972385254453822431213065268533619473926457697931910728567140589272867799110
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime105900757.2 (lucasChecks_of_half (105900757) (runP 105900757 1274) 3 1306 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 105900757 1274) (runQ 105900757 1274 5) 3 1306 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain599 : intervalExcluded (runQ 116063459 497 3) 2755519745549078059314969920186961182880272509347663049447079061189478372626775070733104380361776306360550936577300305289576044357642762286587378928626321916313707121525892605642954667572393479534585276665704264021263619155097461515524577968063899461643741470856395280727413799839617837309114855073615106352843807404891972385254453822431213065268533619473926457697931910728567140589272867799110 :=
  intervalExcluded_join _ 1110705915010964586256085205731945366650896518326200562468822049124999880210686983854747032078508175280280149034789512321576287624443355095872524583389601316283816013541028661681488683038151814228689866813642226190143381082191314340800952584571570663665699373746408584568292372981627341712386187773892194370062543544743375521462084898033031626123483710275917678700531654641951502177683227279370 _ _ midreplayChain598 rw599 (by decide +kernel)
private theorem smallPrime12923 : IsPrimeNat 12923 :=
  primeNatOfCompact 12923 2 14 [2,7,13,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime71 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime335999 : IsPrimeNat 335999 :=
  primeNatOfCompact 335999 11 19 [2,13,12923]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime12923 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime131711609 : IsPrimeNat 131711609 :=
  primeNatOfCompact 131711609 6 27 [2,2,2,7,7,335999]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime335999 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw600 : intervalExcluded (runQ 131711609 1277 3) 6854227478610746090492481106144052175523239112722267710183060230617155084724731496439557792819130828476043811151476019871723329233623885577530721480717442262469223213030174094986611640179683874603630981360219431337992069161150702785350640000045454120924385345168447291922839833631784280769281902820537139398147637395725814387623914480018596366564982724184012911089295573864574742398533327912970 :=
  replay_one_prime 131711609 1277 3 3 3 1307 24 6854227478610746090492481106144052175523239112722267710183060230617155084724731496439557792819130828476043811151476019871723329233623885577530721480717442262469223213030174094986611640179683874603630981360219431337992069161150702785350640000045454120924385345168447291922839833631784280769281902820537139398147637395725814387623914480018596366564982724184012911089295573864574742398533327912970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime131711609.2 (lucasChecks_of_half (131711609) (runP 131711609 1277) 3 1307 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 131711609 1277) (runQ 131711609 1277 3) 3 1307 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain600 : intervalExcluded (runQ 116063459 497 3) 6854227478610746090492481106144052175523239112722267710183060230617155084724731496439557792819130828476043811151476019871723329233623885577530721480717442262469223213030174094986611640179683874603630981360219431337992069161150702785350640000045454120924385345168447291922839833631784280769281902820537139398147637395725814387623914480018596366564982724184012911089295573864574742398533327912970 :=
  intervalExcluded_join _ 2755519745549078059314969920186961182880272509347663049447079061189478372626775070733104380361776306360550936577300305289576044357642762286587378928626321916313707121525892605642954667572393479534585276665704264021263619155097461515524577968063899461643741470856395280727413799839617837309114855073615106352843807404891972385254453822431213065268533619473926457697931910728567140589272867799110 _ _ midreplayChain599 rw600 (by decide +kernel)
private theorem smallPrime2053201 : IsPrimeNat 2053201 :=
  primeNatOfCompact 2053201 7 21 [2,2,2,2,3,5,5,29,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime59 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime82128041 : IsPrimeNat 82128041 :=
  primeNatOfCompact 82128041 3 27 [2,2,2,5,2053201]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime2053201 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw601 : intervalExcluded (runQ 82128041 1277 5) 17095661640172354980814369930812220780858026821385441403722901543951077785455683623258428387448188633560599617002467254668241379511370514144755509668944756647751683764728555470313883576830477399163375613641538225409524759924292490437470597183274044064161326205582786285675940947405611249170150086175109737715337893657932700792841024089090308300939514916595584339311230236401358452504249143132230 :=
  replay_one_prime 82128041 1277 5 3 3 1309 96 17095661640172354980814369930812220780858026821385441403722901543951077785455683623258428387448188633560599617002467254668241379511370514144755509668944756647751683764728555470313883576830477399163375613641538225409524759924292490437470597183274044064161326205582786285675940947405611249170150086175109737715337893657932700792841024089090308300939514916595584339311230236401358452504249143132230
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime82128041.2 (lucasChecks_of_half (82128041) (runP 82128041 1277) 3 1309 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 82128041 1277) (runQ 82128041 1277 5) 3 1309 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain601 : intervalExcluded (runQ 116063459 497 3) 17095661640172354980814369930812220780858026821385441403722901543951077785455683623258428387448188633560599617002467254668241379511370514144755509668944756647751683764728555470313883576830477399163375613641538225409524759924292490437470597183274044064161326205582786285675940947405611249170150086175109737715337893657932700792841024089090308300939514916595584339311230236401358452504249143132230 :=
  intervalExcluded_join _ 6854227478610746090492481106144052175523239112722267710183060230617155084724731496439557792819130828476043811151476019871723329233623885577530721480717442262469223213030174094986611640179683874603630981360219431337992069161150702785350640000045454120924385345168447291922839833631784280769281902820537139398147637395725814387623914480018596366564982724184012911089295573864574742398533327912970 _ _ midreplayChain600 rw601 (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1117 : IsPrimeNat 1117 :=
  primeNatOfCompact 1117 2 11 [2,2,3,3,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime257 : IsPrimeNat 257 :=
  primeNatOfCompact 257 3 9 [2,2,2,2,2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101622427 : IsPrimeNat 101622427 :=
  primeNatOfCompact 101622427 3 27 [2,3,59,257,1117]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime59 (PrimeFactors.cons smallPrime257 (PrimeFactors.cons smallPrime1117 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw602 : intervalExcluded (runQ 101622427 1282 1) 42307173186929307408072590185000515402787406752348666344363628261347563223230708029177881910958554720579339878691644122070652307602796607400580374592890452591433666304258074367010003340343989962493565367542796314340164890091532540904757580347099041700142773125442592543336190244304927924901371693776886716145246222994337070751105072458718973991348944656482086503049518129353402987913617122263035 :=
  replay_one_prime 101622427 1282 1 3 2 1310 6 42307173186929307408072590185000515402787406752348666344363628261347563223230708029177881910958554720579339878691644122070652307602796607400580374592890452591433666304258074367010003340343989962493565367542796314340164890091532540904757580347099041700142773125442592543336190244304927924901371693776886716145246222994337070751105072458718973991348944656482086503049518129353402987913617122263035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime101622427.2 (lucasChecks_of_half (101622427) (runP 101622427 1282) 3 1310 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 101622427 1282) (runQ 101622427 1282 1) 2 1310 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain602 : intervalExcluded (runQ 116063459 497 3) 42307173186929307408072590185000515402787406752348666344363628261347563223230708029177881910958554720579339878691644122070652307602796607400580374592890452591433666304258074367010003340343989962493565367542796314340164890091532540904757580347099041700142773125442592543336190244304927924901371693776886716145246222994337070751105072458718973991348944656482086503049518129353402987913617122263035 :=
  intervalExcluded_join _ 17095661640172354980814369930812220780858026821385441403722901543951077785455683623258428387448188633560599617002467254668241379511370514144755509668944756647751683764728555470313883576830477399163375613641538225409524759924292490437470597183274044064161326205582786285675940947405611249170150086175109737715337893657932700792841024089090308300939514916595584339311230236401358452504249143132230 _ _ midreplayChain601 rw602 (by decide +kernel)
private theorem smallPrime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23279 : IsPrimeNat 23279 :=
  primeNatOfCompact 23279 7 15 [2,103,113]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime103 (PrimeFactors.cons smallPrime113 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime126451529 : IsPrimeNat 126451529 :=
  primeNatOfCompact 126451529 3 27 [2,2,2,7,97,23279]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime97 (PrimeFactors.cons smallPrime23279 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw603 : intervalExcluded (runQ 126451529 1279 5) 105287915179491112462051432247011932483575076312228071473939927170505600500993572020123467049692704151760226971773325562470509198205863665936970858896407783287616214996502941507274217740963909801484351350656751523635200652395189100348127670858146785599163326024723354202687168993262514353029093172029971496672784069191909398854613359156651585235556454961433652818011810132618808428475053150044230 :=
  replay_one_prime 126451529 1279 5 3 3 1311 96 105287915179491112462051432247011932483575076312228071473939927170505600500993572020123467049692704151760226971773325562470509198205863665936970858896407783287616214996502941507274217740963909801484351350656751523635200652395189100348127670858146785599163326024723354202687168993262514353029093172029971496672784069191909398854613359156651585235556454961433652818011810132618808428475053150044230
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime126451529.2 (lucasChecks_of_half (126451529) (runP 126451529 1279) 3 1311 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 126451529 1279) (runQ 126451529 1279 5) 3 1311 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain603 : intervalExcluded (runQ 116063459 497 3) 105287915179491112462051432247011932483575076312228071473939927170505600500993572020123467049692704151760226971773325562470509198205863665936970858896407783287616214996502941507274217740963909801484351350656751523635200652395189100348127670858146785599163326024723354202687168993262514353029093172029971496672784069191909398854613359156651585235556454961433652818011810132618808428475053150044230 :=
  intervalExcluded_join _ 42307173186929307408072590185000515402787406752348666344363628261347563223230708029177881910958554720579339878691644122070652307602796607400580374592890452591433666304258074367010003340343989962493565367542796314340164890091532540904757580347099041700142773125442592543336190244304927924901371693776886716145246222994337070751105072458718973991348944656482086503049518129353402987913617122263035 _ _ midreplayChain602 rw603 (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8297 : IsPrimeNat 8297 :=
  primeNatOfCompact 8297 3 14 [2,2,2,17,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime61 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime761 : IsPrimeNat 761 :=
  primeNatOfCompact 761 6 10 [2,2,2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4567 : IsPrimeNat 4567 :=
  primeNatOfCompact 4567 3 13 [2,3,761]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime761 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75784799 : IsPrimeNat 75784799 :=
  primeNatOfCompact 75784799 17 27 [2,4567,8297]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime4567 (PrimeFactors.cons smallPrime8297 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw604 : intervalExcluded (runQ 75784799 1285 1) 252404175801046514201436438795514055156084604077246567380301779306801601816680197068620053002098048048358965979769850036795980000010360920015019611516808964120554178278089816534761983918159944766175867078836205522248368567103313540380320290546200090917957575062777720271186356695882483302481059511571862823456286066864749297524356661480990076446066969815914274335071380924992365742655046250659835 :=
  replay_one_prime 75784799 1285 1 3 2 1313 6 252404175801046514201436438795514055156084604077246567380301779306801601816680197068620053002098048048358965979769850036795980000010360920015019611516808964120554178278089816534761983918159944766175867078836205522248368567103313540380320290546200090917957575062777720271186356695882483302481059511571862823456286066864749297524356661480990076446066969815914274335071380924992365742655046250659835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75784799.2 (lucasChecks_of_half (75784799) (runP 75784799 1285) 3 1313 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75784799 1285) (runQ 75784799 1285 1) 2 1313 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain604 : intervalExcluded (runQ 116063459 497 3) 252404175801046514201436438795514055156084604077246567380301779306801601816680197068620053002098048048358965979769850036795980000010360920015019611516808964120554178278089816534761983918159944766175867078836205522248368567103313540380320290546200090917957575062777720271186356695882483302481059511571862823456286066864749297524356661480990076446066969815914274335071380924992365742655046250659835 :=
  intervalExcluded_join _ 105287915179491112462051432247011932483575076312228071473939927170505600500993572020123467049692704151760226971773325562470509198205863665936970858896407783287616214996502941507274217740963909801484351350656751523635200652395189100348127670858146785599163326024723354202687168993262514353029093172029971496672784069191909398854613359156651585235556454961433652818011810132618808428475053150044230 _ _ midreplayChain603 rw604 (by decide +kernel)
private theorem smallPrime769 : IsPrimeNat 769 :=
  primeNatOfCompact 769 11 10 [2,2,2,2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93387361 : IsPrimeNat 93387361 :=
  primeNatOfCompact 93387361 13 27 [2,2,2,2,2,3,5,11,23,769]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime769 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw605 : intervalExcluded (runQ 93387361 1284 3) 622060365521053766983565435816517142162907478780906895958253225770688154605584409749463415784636815372102371440992689900836959866047743399774267709882030466303994302786613766361129662460182739750195188572824272714014902303485158439007934777760982781488623475667520623119216775676429376866072334645095389932658961189448255469342961557197770357786037095390987046950730739846938855953246241444331530 :=
  replay_one_prime 93387361 1284 3 3 3 1314 24 622060365521053766983565435816517142162907478780906895958253225770688154605584409749463415784636815372102371440992689900836959866047743399774267709882030466303994302786613766361129662460182739750195188572824272714014902303485158439007934777760982781488623475667520623119216775676429376866072334645095389932658961189448255469342961557197770357786037095390987046950730739846938855953246241444331530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93387361.2 (lucasChecks_of_half (93387361) (runP 93387361 1284) 3 1314 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93387361 1284) (runQ 93387361 1284 3) 3 1314 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain605 : intervalExcluded (runQ 116063459 497 3) 622060365521053766983565435816517142162907478780906895958253225770688154605584409749463415784636815372102371440992689900836959866047743399774267709882030466303994302786613766361129662460182739750195188572824272714014902303485158439007934777760982781488623475667520623119216775676429376866072334645095389932658961189448255469342961557197770357786037095390987046950730739846938855953246241444331530 :=
  intervalExcluded_join _ 252404175801046514201436438795514055156084604077246567380301779306801601816680197068620053002098048048358965979769850036795980000010360920015019611516808964120554178278089816534761983918159944766175867078836205522248368567103313540380320290546200090917957575062777720271186356695882483302481059511571862823456286066864749297524356661480990076446066969815914274335071380924992365742655046250659835 _ _ midreplayChain604 rw605 (by decide +kernel)
private theorem smallPrime6481 : IsPrimeNat 6481 :=
  primeNatOfCompact 6481 7 13 [2,2,2,2,3,3,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime583291 : IsPrimeNat 583291 :=
  primeNatOfCompact 583291 2 20 [2,3,3,5,6481]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime6481 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime110825291 : IsPrimeNat 110825291 :=
  primeNatOfCompact 110825291 2 27 [2,5,19,583291]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime583291 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw606 : intervalExcluded (runQ 110825291 1283 5) 1476431506152896864760956927392076854740388064761147538765553886841822503248954265568068041845327836021118930574301252331844289308272929613533303575407374496833803089663676898666795090844927678082533011729138051462746898397103500937009240962583389527507177547940012831194331037075177818380179615828143560284253021724820107976544605289322953337396731380673684488322684199335760096491549795538698310 :=
  replay_one_prime 110825291 1283 5 3 3 1315 96 1476431506152896864760956927392076854740388064761147538765553886841822503248954265568068041845327836021118930574301252331844289308272929613533303575407374496833803089663676898666795090844927678082533011729138051462746898397103500937009240962583389527507177547940012831194331037075177818380179615828143560284253021724820107976544605289322953337396731380673684488322684199335760096491549795538698310
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime110825291.2 (lucasChecks_of_half (110825291) (runP 110825291 1283) 3 1315 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 110825291 1283) (runQ 110825291 1283 5) 3 1315 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain606 : intervalExcluded (runQ 116063459 497 3) 1476431506152896864760956927392076854740388064761147538765553886841822503248954265568068041845327836021118930574301252331844289308272929613533303575407374496833803089663676898666795090844927678082533011729138051462746898397103500937009240962583389527507177547940012831194331037075177818380179615828143560284253021724820107976544605289322953337396731380673684488322684199335760096491549795538698310 :=
  intervalExcluded_join _ 622060365521053766983565435816517142162907478780906895958253225770688154605584409749463415784636815372102371440992689900836959866047743399774267709882030466303994302786613766361129662460182739750195188572824272714014902303485158439007934777760982781488623475667520623119216775676429376866072334645095389932658961189448255469342961557197770357786037095390987046950730739846938855953246241444331530 _ _ midreplayChain605 rw606 (by decide +kernel)
private theorem smallPrime359 : IsPrimeNat 359 :=
  primeNatOfCompact 359 7 9 [2,179]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime179 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime719 : IsPrimeNat 719 :=
  primeNatOfCompact 719 11 10 [2,359]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime359 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1439 : IsPrimeNat 1439 :=
  primeNatOfCompact 1439 7 11 [2,719]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime719 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime311 : IsPrimeNat 311 :=
  primeNatOfCompact 311 17 9 [2,5,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68919467 : IsPrimeNat 68919467 :=
  primeNatOfCompact 68919467 2 27 [2,7,11,311,1439]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime311 (PrimeFactors.cons smallPrime1439 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw607 : intervalExcluded (runQ 68919467 1287 3) 3672622793873462418440073713709252046150511575791838730388131779087021580029911991490379273218915018191611784309805104257049613201375451366718496382428467819360073560197511996294366716681988959613767481225091224934607628268949102183279715862539504607812904918188489387285227827528230687812397712978364036933522213820815413428543226591320883060140266874578454690865359208577844921338981439263211530 :=
  replay_one_prime 68919467 1287 3 3 3 1317 24 3672622793873462418440073713709252046150511575791838730388131779087021580029911991490379273218915018191611784309805104257049613201375451366718496382428467819360073560197511996294366716681988959613767481225091224934607628268949102183279715862539504607812904918188489387285227827528230687812397712978364036933522213820815413428543226591320883060140266874578454690865359208577844921338981439263211530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68919467.2 (lucasChecks_of_half (68919467) (runP 68919467 1287) 3 1317 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68919467 1287) (runQ 68919467 1287 3) 3 1317 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain607 : intervalExcluded (runQ 116063459 497 3) 3672622793873462418440073713709252046150511575791838730388131779087021580029911991490379273218915018191611784309805104257049613201375451366718496382428467819360073560197511996294366716681988959613767481225091224934607628268949102183279715862539504607812904918188489387285227827528230687812397712978364036933522213820815413428543226591320883060140266874578454690865359208577844921338981439263211530 :=
  intervalExcluded_join _ 1476431506152896864760956927392076854740388064761147538765553886841822503248954265568068041845327836021118930574301252331844289308272929613533303575407374496833803089663676898666795090844927678082533011729138051462746898397103500937009240962583389527507177547940012831194331037075177818380179615828143560284253021724820107976544605289322953337396731380673684488322684199335760096491549795538698310 _ _ midreplayChain606 rw607 (by decide +kernel)
private theorem smallPrime5147 : IsPrimeNat 5147 :=
  primeNatOfCompact 5147 2 13 [2,31,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime83 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime211 : IsPrimeNat 211 :=
  primeNatOfCompact 211 2 8 [2,3,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime84709327 : IsPrimeNat 84709327 :=
  primeNatOfCompact 84709327 3 27 [2,3,13,211,5147]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime211 (PrimeFactors.cons smallPrime5147 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw608 : intervalExcluded (runQ 84709327 1286 5) 9028085060317739387794482917829338828252481299399374372518379800986396847172671392492915106529289173440769392315606558094232148948535250848528878698596149462941998723084298614222373439461769424023909623940144899199996169434358900169667748111486293016201942407208024262392337024649029716533800603035318979748981821705364386023433968662563685963217984043490478693434980458333546613092438935590666310 :=
  replay_one_prime 84709327 1286 5 3 3 1318 96 9028085060317739387794482917829338828252481299399374372518379800986396847172671392492915106529289173440769392315606558094232148948535250848528878698596149462941998723084298614222373439461769424023909623940144899199996169434358900169667748111486293016201942407208024262392337024649029716533800603035318979748981821705364386023433968662563685963217984043490478693434980458333546613092438935590666310
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime84709327.2 (lucasChecks_of_half (84709327) (runP 84709327 1286) 3 1318 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 84709327 1286) (runQ 84709327 1286 5) 3 1318 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain608 : intervalExcluded (runQ 116063459 497 3) 9028085060317739387794482917829338828252481299399374372518379800986396847172671392492915106529289173440769392315606558094232148948535250848528878698596149462941998723084298614222373439461769424023909623940144899199996169434358900169667748111486293016201942407208024262392337024649029716533800603035318979748981821705364386023433968662563685963217984043490478693434980458333546613092438935590666310 :=
  intervalExcluded_join _ 3672622793873462418440073713709252046150511575791838730388131779087021580029911991490379273218915018191611784309805104257049613201375451366718496382428467819360073560197511996294366716681988959613767481225091224934607628268949102183279715862539504607812904918188489387285227827528230687812397712978364036933522213820815413428543226591320883060140266874578454690865359208577844921338981439263211530 _ _ midreplayChain607 rw608 (by decide +kernel)
private theorem smallPrime449 : IsPrimeNat 449 :=
  primeNatOfCompact 449 3 9 [2,2,2,2,2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87107 : IsPrimeNat 87107 :=
  primeNatOfCompact 87107 2 17 [2,97,449]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime97 (PrimeFactors.cons smallPrime449 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime104179973 : IsPrimeNat 104179973 :=
  primeNatOfCompact 104179973 2 27 [2,2,13,23,87107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime87107 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw609 : intervalExcluded (runQ 104179973 1289 3) 22206424986131821371723700742621216616092231235751211630942523003883815460031550764363510962364592267348592496565727613462919773478790141325239561224232651239296516369135047108888594544471927468554589177093201300365503376783407463312409067238261567024325595752413119113539376523079595481727508008925705415098775910774398566313315845905580879291569122506787685753639184063042231728419037842526699530 :=
  replay_one_prime 104179973 1289 3 3 3 1319 24 22206424986131821371723700742621216616092231235751211630942523003883815460031550764363510962364592267348592496565727613462919773478790141325239561224232651239296516369135047108888594544471927468554589177093201300365503376783407463312409067238261567024325595752413119113539376523079595481727508008925705415098775910774398566313315845905580879291569122506787685753639184063042231728419037842526699530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime104179973.2 (lucasChecks_of_half (104179973) (runP 104179973 1289) 3 1319 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 104179973 1289) (runQ 104179973 1289 3) 3 1319 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain609 : intervalExcluded (runQ 116063459 497 3) 22206424986131821371723700742621216616092231235751211630942523003883815460031550764363510962364592267348592496565727613462919773478790141325239561224232651239296516369135047108888594544471927468554589177093201300365503376783407463312409067238261567024325595752413119113539376523079595481727508008925705415098775910774398566313315845905580879291569122506787685753639184063042231728419037842526699530 :=
  intervalExcluded_join _ 9028085060317739387794482917829338828252481299399374372518379800986396847172671392492915106529289173440769392315606558094232148948535250848528878698596149462941998723084298614222373439461769424023909623940144899199996169434358900169667748111486293016201942407208024262392337024649029716533800603035318979748981821705364386023433968662563685963217984043490478693434980458333546613092438935590666310 _ _ midreplayChain608 rw609 (by decide +kernel)
private theorem smallPrime743987 : IsPrimeNat 743987 :=
  primeNatOfCompact 743987 2 20 [2,41,43,211]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime211 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime129453739 : IsPrimeNat 129453739 :=
  primeNatOfCompact 129453739 2 27 [2,3,29,743987]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime743987 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw610 : intervalExcluded (runQ 129453739 1290 3) 55187281422654763472625241245731425783380974812127947458880560411477001110128705915774511656776581238291603609223014462065980810608626688565002340156036210698766792225205050575061460195173841931043627638176639953860930233524592855985798323282256249217842518034678249377162687777649422691194824765559844005662846466141362503242310914026159054412526946718496822800398023406476187359892615973274910730 :=
  replay_one_prime 129453739 1290 3 3 3 1320 24 55187281422654763472625241245731425783380974812127947458880560411477001110128705915774511656776581238291603609223014462065980810608626688565002340156036210698766792225205050575061460195173841931043627638176639953860930233524592855985798323282256249217842518034678249377162687777649422691194824765559844005662846466141362503242310914026159054412526946718496822800398023406476187359892615973274910730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime129453739.2 (lucasChecks_of_half (129453739) (runP 129453739 1290) 3 1320 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 129453739 1290) (runQ 129453739 1290 3) 3 1320 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain610 : intervalExcluded (runQ 116063459 497 3) 55187281422654763472625241245731425783380974812127947458880560411477001110128705915774511656776581238291603609223014462065980810608626688565002340156036210698766792225205050575061460195173841931043627638176639953860930233524592855985798323282256249217842518034678249377162687777649422691194824765559844005662846466141362503242310914026159054412526946718496822800398023406476187359892615973274910730 :=
  intervalExcluded_join _ 22206424986131821371723700742621216616092231235751211630942523003883815460031550764363510962364592267348592496565727613462919773478790141325239561224232651239296516369135047108888594544471927468554589177093201300365503376783407463312409067238261567024325595752413119113539376523079595481727508008925705415098775910774398566313315845905580879291569122506787685753639184063042231728419037842526699530 _ _ midreplayChain609 rw610 (by decide +kernel)
private theorem smallPrime45233 : IsPrimeNat 45233 :=
  primeNatOfCompact 45233 3 16 [2,2,2,2,11,257]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime257 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3347243 : IsPrimeNat 3347243 :=
  primeNatOfCompact 3347243 2 22 [2,37,45233]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime45233 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80333833 : IsPrimeNat 80333833 :=
  primeNatOfCompact 80333833 11 27 [2,2,2,3,3347243]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3347243 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw611 : intervalExcluded (runQ 80333833 1294 1) 136988112781556666678105796598715478484063605329613319420445177162229503174779496157895962667931690887904006840482804550039094271989719656023961042599293540443124467577265448428756200176041043469802175382496031838975054234767700109017513132602119291058021629304884911642369522405554616078593315043013123316800302301523801324206781342992489976936513292850772638521557639856688856359608873391604367355 :=
  replay_one_prime 80333833 1294 1 3 2 1322 6 136988112781556666678105796598715478484063605329613319420445177162229503174779496157895962667931690887904006840482804550039094271989719656023961042599293540443124467577265448428756200176041043469802175382496031838975054234767700109017513132602119291058021629304884911642369522405554616078593315043013123316800302301523801324206781342992489976936513292850772638521557639856688856359608873391604367355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80333833.2 (lucasChecks_of_half (80333833) (runP 80333833 1294) 3 1322 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80333833 1294) (runQ 80333833 1294 1) 2 1322 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain611 : intervalExcluded (runQ 116063459 497 3) 136988112781556666678105796598715478484063605329613319420445177162229503174779496157895962667931690887904006840482804550039094271989719656023961042599293540443124467577265448428756200176041043469802175382496031838975054234767700109017513132602119291058021629304884911642369522405554616078593315043013123316800302301523801324206781342992489976936513292850772638521557639856688856359608873391604367355 :=
  intervalExcluded_join _ 55187281422654763472625241245731425783380974812127947458880560411477001110128705915774511656776581238291603609223014462065980810608626688565002340156036210698766792225205050575061460195173841931043627638176639953860930233524592855985798323282256249217842518034678249377162687777649422691194824765559844005662846466141362503242310914026159054412526946718496822800398023406476187359892615973274910730 _ _ midreplayChain610 rw611 (by decide +kernel)
private theorem smallPrime151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime199321 : IsPrimeNat 199321 :=
  primeNatOfCompact 199321 14 18 [2,2,2,3,5,11,151]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime151 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime251 : IsPrimeNat 251 :=
  primeNatOfCompact 251 6 8 [2,5,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime100059143 : IsPrimeNat 100059143 :=
  primeNatOfCompact 100059143 5 27 [2,251,199321]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime251 (PrimeFactors.cons smallPrime199321 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw612 : intervalExcluded (runQ 100059143 1293 3) 341248827654219020614836662181917441383640775780519305299300261331632366078790628589348219142319241079523343314761219709593898982798449405296329614643728105496344845592328877256287321571002741582470042187785316971208330744267533630302414078496999296598562837247177536582033049542627782357106444771106620963358134559106600941160014012233615257182046460816984472739296392571307528298632624357895045130 :=
  replay_one_prime 100059143 1293 3 3 3 1323 24 341248827654219020614836662181917441383640775780519305299300261331632366078790628589348219142319241079523343314761219709593898982798449405296329614643728105496344845592328877256287321571002741582470042187785316971208330744267533630302414078496999296598562837247177536582033049542627782357106444771106620963358134559106600941160014012233615257182046460816984472739296392571307528298632624357895045130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime100059143.2 (lucasChecks_of_half (100059143) (runP 100059143 1293) 3 1323 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100059143 1293) (runQ 100059143 1293 3) 3 1323 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain612 : intervalExcluded (runQ 116063459 497 3) 341248827654219020614836662181917441383640775780519305299300261331632366078790628589348219142319241079523343314761219709593898982798449405296329614643728105496344845592328877256287321571002741582470042187785316971208330744267533630302414078496999296598562837247177536582033049542627782357106444771106620963358134559106600941160014012233615257182046460816984472739296392571307528298632624357895045130 :=
  intervalExcluded_join _ 136988112781556666678105796598715478484063605329613319420445177162229503174779496157895962667931690887904006840482804550039094271989719656023961042599293540443124467577265448428756200176041043469802175382496031838975054234767700109017513132602119291058021629304884911642369522405554616078593315043013123316800302301523801324206781342992489976936513292850772638521557639856688856359608873391604367355 _ _ midreplayChain611 rw612 (by decide +kernel)
private theorem smallPrime11719 : IsPrimeNat 11719 :=
  primeNatOfCompact 11719 6 14 [2,3,3,3,7,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime31 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime124244839 : IsPrimeNat 124244839 :=
  primeNatOfCompact 124244839 3 27 [2,3,3,19,31,11719]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime11719 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw613 : intervalExcluded (runQ 124244839 1294 3) 847466895670637312714702385649849533810266302614359198005591708531954724630180031899580962876609330834016117585261230275820386238967829572769541315426658028185757705901973615539724940604987246322359479212101476296908653090907842151396578691348436585930017156856096123810520874301368190928553740190409865361858162779518022011675123265601216632777415577399579452344375351451948771397163662165168619530 :=
  replay_one_prime 124244839 1294 3 3 3 1324 24 847466895670637312714702385649849533810266302614359198005591708531954724630180031899580962876609330834016117585261230275820386238967829572769541315426658028185757705901973615539724940604987246322359479212101476296908653090907842151396578691348436585930017156856096123810520874301368190928553740190409865361858162779518022011675123265601216632777415577399579452344375351451948771397163662165168619530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime124244839.2 (lucasChecks_of_half (124244839) (runP 124244839 1294) 3 1324 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 124244839 1294) (runQ 124244839 1294 3) 3 1324 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain613 : intervalExcluded (runQ 116063459 497 3) 847466895670637312714702385649849533810266302614359198005591708531954724630180031899580962876609330834016117585261230275820386238967829572769541315426658028185757705901973615539724940604987246322359479212101476296908653090907842151396578691348436585930017156856096123810520874301368190928553740190409865361858162779518022011675123265601216632777415577399579452344375351451948771397163662165168619530 :=
  intervalExcluded_join _ 341248827654219020614836662181917441383640775780519305299300261331632366078790628589348219142319241079523343314761219709593898982798449405296329614643728105496344845592328877256287321571002741582470042187785316971208330744267533630302414078496999296598562837247177536582033049542627782357106444771106620963358134559106600941160014012233615257182046460816984472739296392571307528298632624357895045130 _ _ midreplayChain612 rw613 (by decide +kernel)
private theorem smallPrime2297 : IsPrimeNat 2297 :=
  primeNatOfCompact 2297 5 12 [2,2,2,7,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime41 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime431 : IsPrimeNat 431 :=
  primeNatOfCompact 431 7 9 [2,5,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77220547 : IsPrimeNat 77220547 :=
  primeNatOfCompact 77220547 3 27 [2,3,13,431,2297]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime431 (PrimeFactors.cons smallPrime2297 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw614 : intervalExcluded (runQ 77220547 1294 5) 2106867626045329581100406855920553173835212844649373237128122506287834163161557954830239379975162301342969772989932928796883421423222851615173819342833099773856864272944666328443477966696375246267938334738994028368609197544636660441742795303536767133170929653562915171558253498754017285238008404885110244537048022292480802557910462739209706159257694724305332727100015704070789720070929698445422755910 :=
  replay_one_prime 77220547 1294 5 3 3 1326 96 2106867626045329581100406855920553173835212844649373237128122506287834163161557954830239379975162301342969772989932928796883421423222851615173819342833099773856864272944666328443477966696375246267938334738994028368609197544636660441742795303536767133170929653562915171558253498754017285238008404885110244537048022292480802557910462739209706159257694724305332727100015704070789720070929698445422755910
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77220547.2 (lucasChecks_of_half (77220547) (runP 77220547 1294) 3 1326 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77220547 1294) (runQ 77220547 1294 5) 3 1326 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain614 : intervalExcluded (runQ 116063459 497 3) 2106867626045329581100406855920553173835212844649373237128122506287834163161557954830239379975162301342969772989932928796883421423222851615173819342833099773856864272944666328443477966696375246267938334738994028368609197544636660441742795303536767133170929653562915171558253498754017285238008404885110244537048022292480802557910462739209706159257694724305332727100015704070789720070929698445422755910 :=
  intervalExcluded_join _ 847466895670637312714702385649849533810266302614359198005591708531954724630180031899580962876609330834016117585261230275820386238967829572769541315426658028185757705901973615539724940604987246322359479212101476296908653090907842151396578691348436585930017156856096123810520874301368190928553740190409865361858162779518022011675123265601216632777415577399579452344375351451948771397163662165168619530 _ _ midreplayChain613 rw614 (by decide +kernel)
private theorem smallPrime41953 : IsPrimeNat 41953 :=
  primeNatOfCompact 41953 5 16 [2,2,2,2,2,3,19,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime96324089 : IsPrimeNat 96324089 :=
  primeNatOfCompact 96324089 3 27 [2,2,2,7,41,41953]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime41953 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw615 : intervalExcluded (runQ 96324089 1297 3) 5256168535620682526484778926155535801779169302749160828590022204804438838010676868676570186119825110899694609461704422722145742059947454809243884917028029204788421596859248652985915863393215414516807553873210780520537808428323180695759959585022301696667118407294716730888411829005649237133850082022894605229832870688546271405707474901021344118377880968877812605492023375082085634446420551405834076170 :=
  replay_one_prime 96324089 1297 3 3 3 1327 24 5256168535620682526484778926155535801779169302749160828590022204804438838010676868676570186119825110899694609461704422722145742059947454809243884917028029204788421596859248652985915863393215414516807553873210780520537808428323180695759959585022301696667118407294716730888411829005649237133850082022894605229832870688546271405707474901021344118377880968877812605492023375082085634446420551405834076170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime96324089.2 (lucasChecks_of_half (96324089) (runP 96324089 1297) 3 1327 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 96324089 1297) (runQ 96324089 1297 3) 3 1327 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain615 : intervalExcluded (runQ 116063459 497 3) 5256168535620682526484778926155535801779169302749160828590022204804438838010676868676570186119825110899694609461704422722145742059947454809243884917028029204788421596859248652985915863393215414516807553873210780520537808428323180695759959585022301696667118407294716730888411829005649237133850082022894605229832870688546271405707474901021344118377880968877812605492023375082085634446420551405834076170 :=
  intervalExcluded_join _ 2106867626045329581100406855920553173835212844649373237128122506287834163161557954830239379975162301342969772989932928796883421423222851615173819342833099773856864272944666328443477966696375246267938334738994028368609197544636660441742795303536767133170929653562915171558253498754017285238008404885110244537048022292480802557910462739209706159257694724305332727100015704070789720070929698445422755910 _ _ midreplayChain614 rw615 (by decide +kernel)
private theorem smallPrime1451 : IsPrimeNat 1451 :=
  primeNatOfCompact 1451 2 11 [2,5,5,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8707 : IsPrimeNat 8707 :=
  primeNatOfCompact 8707 5 14 [2,3,1451]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1451 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime117074323 : IsPrimeNat 117074323 :=
  primeNatOfCompact 117074323 2 27 [2,3,3,3,3,83,8707]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime83 (PrimeFactors.cons smallPrime8707 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw616 : intervalExcluded (runQ 117074323 1300 1) 12776915499957498514958912564111067724617845939279841885144553906602678056057330813106768349544681844579535391390588489579196121107378937938677457277607218090063282439990176545287400086217709828487858659965985870175082611321652476882761200864798148488880164626210318433336732692608764721624555592450500235878378102055200305688797346634164707671600657912393108239182925852284162170084788776546326282235 :=
  replay_one_prime 117074323 1300 1 3 2 1328 6 12776915499957498514958912564111067724617845939279841885144553906602678056057330813106768349544681844579535391390588489579196121107378937938677457277607218090063282439990176545287400086217709828487858659965985870175082611321652476882761200864798148488880164626210318433336732692608764721624555592450500235878378102055200305688797346634164707671600657912393108239182925852284162170084788776546326282235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime117074323.2 (lucasChecks_of_half (117074323) (runP 117074323 1300) 3 1328 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 117074323 1300) (runQ 117074323 1300 1) 2 1328 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain616 : intervalExcluded (runQ 116063459 497 3) 12776915499957498514958912564111067724617845939279841885144553906602678056057330813106768349544681844579535391390588489579196121107378937938677457277607218090063282439990176545287400086217709828487858659965985870175082611321652476882761200864798148488880164626210318433336732692608764721624555592450500235878378102055200305688797346634164707671600657912393108239182925852284162170084788776546326282235 :=
  intervalExcluded_join _ 5256168535620682526484778926155535801779169302749160828590022204804438838010676868676570186119825110899694609461704422722145742059947454809243884917028029204788421596859248652985915863393215414516807553873210780520537808428323180695759959585022301696667118407294716730888411829005649237133850082022894605229832870688546271405707474901021344118377880968877812605492023375082085634446420551405834076170 _ _ midreplayChain615 rw616 (by decide +kernel)
private theorem smallPrime2985949 : IsPrimeNat 2985949 :=
  primeNatOfCompact 2985949 6 22 [2,2,3,3,7,17,17,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime41 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71662777 : IsPrimeNat 71662777 :=
  primeNatOfCompact 71662777 5 27 [2,2,2,3,2985949]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2985949 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw617 : intervalExcluded (runQ 71662777 1298 5) 31283691342679734327580325713073383292805753957405907001841002467239432001978093771249875770764135413844824147027746223310836671374408541623470495603453309350456664195616383071651376648606390417124467586514637304356067764977680262899217314519981870496795654067763378140130680605653605342351545527054060588236742878257431775092412557449880654945665829082918988208248829337574725218838029554464891863110 :=
  replay_one_prime 71662777 1298 5 3 3 1330 96 31283691342679734327580325713073383292805753957405907001841002467239432001978093771249875770764135413844824147027746223310836671374408541623470495603453309350456664195616383071651376648606390417124467586514637304356067764977680262899217314519981870496795654067763378140130680605653605342351545527054060588236742878257431775092412557449880654945665829082918988208248829337574725218838029554464891863110
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71662777.2 (lucasChecks_of_half (71662777) (runP 71662777 1298) 3 1330 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71662777 1298) (runQ 71662777 1298 5) 3 1330 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain617 : intervalExcluded (runQ 116063459 497 3) 31283691342679734327580325713073383292805753957405907001841002467239432001978093771249875770764135413844824147027746223310836671374408541623470495603453309350456664195616383071651376648606390417124467586514637304356067764977680262899217314519981870496795654067763378140130680605653605342351545527054060588236742878257431775092412557449880654945665829082918988208248829337574725218838029554464891863110 :=
  intervalExcluded_join _ 12776915499957498514958912564111067724617845939279841885144553906602678056057330813106768349544681844579535391390588489579196121107378937938677457277607218090063282439990176545287400086217709828487858659965985870175082611321652476882761200864798148488880164626210318433336732692608764721624555592450500235878378102055200305688797346634164707671600657912393108239182925852284162170084788776546326282235 _ _ midreplayChain616 rw617 (by decide +kernel)
private theorem smallPrime283 : IsPrimeNat 283 :=
  primeNatOfCompact 283 3 9 [2,3,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime86942129 : IsPrimeNat 86942129 :=
  primeNatOfCompact 86942129 11 27 [2,2,2,2,7,13,211,283]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime211 (PrimeFactors.cons smallPrime283 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw618 : intervalExcluded (runQ 86942129 1299 5) 75907488997012903019212245598800701700676841828416581509702412843868692696703832279178999454507599941988435278560340432421522514556320772345443472179409694576148214502068788417979678114084930475691704494317161527344593569278822659572281597684383256942267304059368460246384861978612240633371414969378234550868571053597013930922144406740683100709049176339317533546070886545923452202131915586528251740230 :=
  replay_one_prime 86942129 1299 5 3 3 1331 96 75907488997012903019212245598800701700676841828416581509702412843868692696703832279178999454507599941988435278560340432421522514556320772345443472179409694576148214502068788417979678114084930475691704494317161527344593569278822659572281597684383256942267304059368460246384861978612240633371414969378234550868571053597013930922144406740683100709049176339317533546070886545923452202131915586528251740230
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime86942129.2 (lucasChecks_of_half (86942129) (runP 86942129 1299) 3 1331 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 86942129 1299) (runQ 86942129 1299 5) 3 1331 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain618 : intervalExcluded (runQ 116063459 497 3) 75907488997012903019212245598800701700676841828416581509702412843868692696703832279178999454507599941988435278560340432421522514556320772345443472179409694576148214502068788417979678114084930475691704494317161527344593569278822659572281597684383256942267304059368460246384861978612240633371414969378234550868571053597013930922144406740683100709049176339317533546070886545923452202131915586528251740230 :=
  intervalExcluded_join _ 31283691342679734327580325713073383292805753957405907001841002467239432001978093771249875770764135413844824147027746223310836671374408541623470495603453309350456664195616383071651376648606390417124467586514637304356067764977680262899217314519981870496795654067763378140130680605653605342351545527054060588236742878257431775092412557449880654945665829082918988208248829337574725218838029554464891863110 _ _ midreplayChain617 rw618 (by decide +kernel)
private theorem smallPrime16217 : IsPrimeNat 16217 :=
  primeNatOfCompact 16217 3 14 [2,2,2,2027]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2027 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime129737 : IsPrimeNat 129737 :=
  primeNatOfCompact 129737 3 17 [2,2,2,16217]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime16217 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8562643 : IsPrimeNat 8562643 :=
  primeNatOfCompact 8562643 2 24 [2,3,11,129737]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime129737 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime102751717 : IsPrimeNat 102751717 :=
  primeNatOfCompact 102751717 2 27 [2,2,3,8562643]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime8562643 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw619 : intervalExcluded (runQ 102751717 1300 5) 179421068182070481765601627323905657763438610066869265218761207900725805716850550258912236765969218066615601718597166341206894211776650938954127380360701269787051483097955148120587790007524395686306448728618207394047123918728916334900389194968381870125819793648282508148892641244394302842436268999649549012779972689502282776516083039893158410020962801734488263568146167580180468420240442628563649167430 :=
  replay_one_prime 102751717 1300 5 3 3 1332 96 179421068182070481765601627323905657763438610066869265218761207900725805716850550258912236765969218066615601718597166341206894211776650938954127380360701269787051483097955148120587790007524395686306448728618207394047123918728916334900389194968381870125819793648282508148892641244394302842436268999649549012779972689502282776516083039893158410020962801734488263568146167580180468420240442628563649167430
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime102751717.2 (lucasChecks_of_half (102751717) (runP 102751717 1300) 3 1332 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 102751717 1300) (runQ 102751717 1300 5) 3 1332 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain619 : intervalExcluded (runQ 116063459 497 3) 179421068182070481765601627323905657763438610066869265218761207900725805716850550258912236765969218066615601718597166341206894211776650938954127380360701269787051483097955148120587790007524395686306448728618207394047123918728916334900389194968381870125819793648282508148892641244394302842436268999649549012779972689502282776516083039893158410020962801734488263568146167580180468420240442628563649167430 :=
  intervalExcluded_join _ 75907488997012903019212245598800701700676841828416581509702412843868692696703832279178999454507599941988435278560340432421522514556320772345443472179409694576148214502068788417979678114084930475691704494317161527344593569278822659572281597684383256942267304059368460246384861978612240633371414969378234550868571053597013930922144406740683100709049176339317533546070886545923452202131915586528251740230 _ _ midreplayChain618 rw619 (by decide +kernel)
private theorem smallPrime241 : IsPrimeNat 241 :=
  primeNatOfCompact 241 7 8 [2,2,2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1447 : IsPrimeNat 1447 :=
  primeNatOfCompact 1447 3 11 [2,3,241]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime241 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime260461 : IsPrimeNat 260461 :=
  primeNatOfCompact 260461 2 18 [2,2,3,3,5,1447]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1447 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime127625891 : IsPrimeNat 127625891 :=
  primeNatOfCompact 127625891 2 27 [2,5,7,7,260461]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime260461 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw620 : intervalExcluded (runQ 127625891 1305 1) 445710774660991708004921432860599403355954038871890764687848653167837000744346592098971054820617351519782652855077733141369109951140529731099425132643387378945771306055118593432886228916859806901356539239839971092415950306994666273189703822751934218346035682689335414652334889978708027926964207163486180586241968130876006400687571455304301861604292339936672981667595761064622330796293144662581507522555 :=
  replay_one_prime 127625891 1305 1 3 2 1333 6 445710774660991708004921432860599403355954038871890764687848653167837000744346592098971054820617351519782652855077733141369109951140529731099425132643387378945771306055118593432886228916859806901356539239839971092415950306994666273189703822751934218346035682689335414652334889978708027926964207163486180586241968130876006400687571455304301861604292339936672981667595761064622330796293144662581507522555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime127625891.2 (lucasChecks_of_half (127625891) (runP 127625891 1305) 3 1333 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 127625891 1305) (runQ 127625891 1305 1) 2 1333 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain620 : intervalExcluded (runQ 116063459 497 3) 445710774660991708004921432860599403355954038871890764687848653167837000744346592098971054820617351519782652855077733141369109951140529731099425132643387378945771306055118593432886228916859806901356539239839971092415950306994666273189703822751934218346035682689335414652334889978708027926964207163486180586241968130876006400687571455304301861604292339936672981667595761064622330796293144662581507522555 :=
  intervalExcluded_join _ 179421068182070481765601627323905657763438610066869265218761207900725805716850550258912236765969218066615601718597166341206894211776650938954127380360701269787051483097955148120587790007524395686306448728618207394047123918728916334900389194968381870125819793648282508148892641244394302842436268999649549012779972689502282776516083039893158410020962801734488263568146167580180468420240442628563649167430 _ _ midreplayChain619 rw620 (by decide +kernel)
private theorem smallPrime3257 : IsPrimeNat 3257 :=
  primeNatOfCompact 3257 3 12 [2,2,2,11,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19543 : IsPrimeNat 19543 :=
  primeNatOfCompact 19543 3 15 [2,3,3257]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3257 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78173 : IsPrimeNat 78173 :=
  primeNatOfCompact 78173 2 17 [2,2,19543]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19543 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime156347 : IsPrimeNat 156347 :=
  primeNatOfCompact 156347 2 18 [2,78173]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime78173 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77235419 : IsPrimeNat 77235419 :=
  primeNatOfCompact 77235419 6 27 [2,13,19,156347]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime156347 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw621 : intervalExcluded (runQ 77235419 1307 1) 1078923975817924829164507409521435223808846634011362805150450073990192729034672781935324357906103894962839475328512299960948501922181553009911489848994436459360379316806315472727383075264049152856777751360152515143518446245171731819681485827547245015179358957547630130385121450186762358919877219529841532179017313782290622876945445793373306260670494549526768708868832181659754032065744549429773504348155 :=
  replay_one_prime 77235419 1307 1 3 2 1335 6 1078923975817924829164507409521435223808846634011362805150450073990192729034672781935324357906103894962839475328512299960948501922181553009911489848994436459360379316806315472727383075264049152856777751360152515143518446245171731819681485827547245015179358957547630130385121450186762358919877219529841532179017313782290622876945445793373306260670494549526768708868832181659754032065744549429773504348155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77235419.2 (lucasChecks_of_half (77235419) (runP 77235419 1307) 3 1335 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77235419 1307) (runQ 77235419 1307 1) 2 1335 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain621 : intervalExcluded (runQ 116063459 497 3) 1078923975817924829164507409521435223808846634011362805150450073990192729034672781935324357906103894962839475328512299960948501922181553009911489848994436459360379316806315472727383075264049152856777751360152515143518446245171731819681485827547245015179358957547630130385121450186762358919877219529841532179017313782290622876945445793373306260670494549526768708868832181659754032065744549429773504348155 :=
  intervalExcluded_join _ 445710774660991708004921432860599403355954038871890764687848653167837000744346592098971054820617351519782652855077733141369109951140529731099425132643387378945771306055118593432886228916859806901356539239839971092415950306994666273189703822751934218346035682689335414652334889978708027926964207163486180586241968130876006400687571455304301861604292339936672981667595761064622330796293144662581507522555 _ _ midreplayChain620 rw621 (by decide +kernel)
private theorem smallPrime239 : IsPrimeNat 239 :=
  primeNatOfCompact 239 7 8 [2,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7649 : IsPrimeNat 7649 :=
  primeNatOfCompact 7649 3 13 [2,2,2,2,2,239]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime239 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime15299 : IsPrimeNat 15299 :=
  primeNatOfCompact 15299 2 14 [2,7649]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7649 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5354651 : IsPrimeNat 5354651 :=
  primeNatOfCompact 5354651 2 23 [2,5,5,7,15299]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime15299 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime96383719 : IsPrimeNat 96383719 :=
  primeNatOfCompact 96383719 3 27 [2,3,3,5354651]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5354651 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw622 : intervalExcluded (runQ 96383719 1306 3) 2692824267777913185071602626580738484458638948709452470729076582208997785099632661305367660044087964277214199671028189993499520802457397746257147966707662873230369082466475334294703675566412460354121055070570868961975245948008317439218889963030979938548609890092101697615517762276227198868710466675025310656290023304648002795362097425229862810206433870776816999299410257753652795895150440707025870520330 :=
  replay_one_prime 96383719 1306 3 3 3 1336 24 2692824267777913185071602626580738484458638948709452470729076582208997785099632661305367660044087964277214199671028189993499520802457397746257147966707662873230369082466475334294703675566412460354121055070570868961975245948008317439218889963030979938548609890092101697615517762276227198868710466675025310656290023304648002795362097425229862810206433870776816999299410257753652795895150440707025870520330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime96383719.2 (lucasChecks_of_half (96383719) (runP 96383719 1306) 3 1336 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 96383719 1306) (runQ 96383719 1306 3) 3 1336 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain622 : intervalExcluded (runQ 116063459 497 3) 2692824267777913185071602626580738484458638948709452470729076582208997785099632661305367660044087964277214199671028189993499520802457397746257147966707662873230369082466475334294703675566412460354121055070570868961975245948008317439218889963030979938548609890092101697615517762276227198868710466675025310656290023304648002795362097425229862810206433870776816999299410257753652795895150440707025870520330 :=
  intervalExcluded_join _ 1078923975817924829164507409521435223808846634011362805150450073990192729034672781935324357906103894962839475328512299960948501922181553009911489848994436459360379316806315472727383075264049152856777751360152515143518446245171731819681485827547245015179358957547630130385121450186762358919877219529841532179017313782290622876945445793373306260670494549526768708868832181659754032065744549429773504348155 _ _ midreplayChain621 rw622 (by decide +kernel)
private theorem smallPrime11471 : IsPrimeNat 11471 :=
  primeNatOfCompact 11471 11 14 [2,5,31,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime37 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1031 : IsPrimeNat 1031 :=
  primeNatOfCompact 1031 14 11 [2,5,103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime103 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime118266011 : IsPrimeNat 118266011 :=
  primeNatOfCompact 118266011 2 27 [2,5,1031,11471]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1031 (PrimeFactors.cons smallPrime11471 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw623 : intervalExcluded (runQ 118266011 1305 5) 6608368877612818121341078196470640648159856188016578644516137608082372010392518521056442863380658048029390141869292599076433318696037355207059878448128279655815199150824219161265734146163788663659627921066373049268549660737097249761822389770529843671069991007430233946115225071239587070507335364546447451677086938621610088519707868153029177731570308475689003404903499227644584597311847177578029944668230 :=
  replay_one_prime 118266011 1305 5 3 3 1337 96 6608368877612818121341078196470640648159856188016578644516137608082372010392518521056442863380658048029390141869292599076433318696037355207059878448128279655815199150824219161265734146163788663659627921066373049268549660737097249761822389770529843671069991007430233946115225071239587070507335364546447451677086938621610088519707868153029177731570308475689003404903499227644584597311847177578029944668230
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime118266011.2 (lucasChecks_of_half (118266011) (runP 118266011 1305) 3 1337 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 118266011 1305) (runQ 118266011 1305 5) 3 1337 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain623 : intervalExcluded (runQ 116063459 497 3) 6608368877612818121341078196470640648159856188016578644516137608082372010392518521056442863380658048029390141869292599076433318696037355207059878448128279655815199150824219161265734146163788663659627921066373049268549660737097249761822389770529843671069991007430233946115225071239587070507335364546447451677086938621610088519707868153029177731570308475689003404903499227644584597311847177578029944668230 :=
  intervalExcluded_join _ 2692824267777913185071602626580738484458638948709452470729076582208997785099632661305367660044087964277214199671028189993499520802457397746257147966707662873230369082466475334294703675566412460354121055070570868961975245948008317439218889963030979938548609890092101697615517762276227198868710466675025310656290023304648002795362097425229862810206433870776816999299410257753652795895150440707025870520330 _ _ midreplayChain622 rw623 (by decide +kernel)
#print axioms midreplayChain623
end Erdos287
