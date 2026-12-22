module

public import CompactPrime
public import MidReplay240

@[expose] public section

namespace Erdos287
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime307 : IsPrimeNat 307 :=
  primeNatOfCompact 307 5 9 [2,3,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1229 : IsPrimeNat 1229 :=
  primeNatOfCompact 1229 2 11 [2,2,307]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime307 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime46703 : IsPrimeNat 46703 :=
  primeNatOfCompact 46703 5 16 [2,19,1229]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime1229 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89669761 : IsPrimeNat 89669761 :=
  primeNatOfCompact 89669761 29 27 [2,2,2,2,2,2,2,3,5,46703]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime46703 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw240 : intervalExcluded (runQ 89669761 812 3) 48981545823509469140710916504731418975384122258622746725636677900309643879236176235664321071501825224658373633856678038752328276123753523792111856055943907177674486858740546077319557711626406352805427836867878512459803504839207594156393782979725486981130 :=
  replay_one_prime 89669761 812 3 3 3 842 24 48981545823509469140710916504731418975384122258622746725636677900309643879236176235664321071501825224658373633856678038752328276123753523792111856055943907177674486858740546077319557711626406352805427836867878512459803504839207594156393782979725486981130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime89669761.2 (lucasChecks_of_half (89669761) (runP 89669761 812) 3 842 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 89669761 812) (runQ 89669761 812 3) 3 842 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain240 : intervalExcluded (runQ 116063459 497 3) 48981545823509469140710916504731418975384122258622746725636677900309643879236176235664321071501825224658373633856678038752328276123753523792111856055943907177674486858740546077319557711626406352805427836867878512459803504839207594156393782979725486981130 :=
  intervalExcluded_join _ 19695063120441859478863133174004374598465640917828208837254923315182054504875285343984788714681629150808943503811472313473831790572897532355194007177787600706702260650602676792599818919048125326147004383034501396856082326224216770154152156019972762501130 _ _ midreplayChain239 rw240 (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime757 : IsPrimeNat 757 :=
  primeNatOfCompact 757 2 10 [2,2,3,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime172597 : IsPrimeNat 172597 :=
  primeNatOfCompact 172597 2 18 [2,2,3,19,757]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime757 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime110462081 : IsPrimeNat 110462081 :=
  primeNatOfCompact 110462081 3 27 [2,2,2,2,2,2,2,5,172597]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime172597 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw241 : intervalExcluded (runQ 110462081 815 1) 120678441024543707314848528625606103402100467716109755154801036902393746923655583680528095151502442604125073237818504097665227968562834192658541534524933470183259673437149760191222216970687604270128650102139881526872683958545009197504578978935894746071035 :=
  replay_one_prime 110462081 815 1 3 2 843 6 120678441024543707314848528625606103402100467716109755154801036902393746923655583680528095151502442604125073237818504097665227968562834192658541534524933470183259673437149760191222216970687604270128650102139881526872683958545009197504578978935894746071035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime110462081.2 (lucasChecks_of_half (110462081) (runP 110462081 815) 3 843 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 110462081 815) (runQ 110462081 815 1) 2 843 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain241 : intervalExcluded (runQ 116063459 497 3) 120678441024543707314848528625606103402100467716109755154801036902393746923655583680528095151502442604125073237818504097665227968562834192658541534524933470183259673437149760191222216970687604270128650102139881526872683958545009197504578978935894746071035 :=
  intervalExcluded_join _ 48981545823509469140710916504731418975384122258622746725636677900309643879236176235664321071501825224658373633856678038752328276123753523792111856055943907177674486858740546077319557711626406352805427836867878512459803504839207594156393782979725486981130 _ _ midreplayChain240 rw241 (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime877 : IsPrimeNat 877 :=
  primeNatOfCompact 877 2 10 [2,2,3,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime73 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime199 : IsPrimeNat 199 :=
  primeNatOfCompact 199 3 8 [2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime66667787 : IsPrimeNat 66667787 :=
  primeNatOfCompact 66667787 2 26 [2,191,199,877]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime191 (PrimeFactors.cons smallPrime199 (PrimeFactors.cons smallPrime877 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw242 : intervalExcluded (runQ 66667787 815 3) 291334891716057446046364585279732705651678220123264982678804595600110995918614848987830424635078079816784755448461427259976122141482731112859501922813183676282484914416828996713523151195009134221225736553233679015653629421180124357507847526152461950648330 :=
  replay_one_prime 66667787 815 3 3 3 844 24 291334891716057446046364585279732705651678220123264982678804595600110995918614848987830424635078079816784755448461427259976122141482731112859501922813183676282484914416828996713523151195009134221225736553233679015653629421180124357507847526152461950648330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime66667787.2 (lucasChecks_of_half (66667787) (runP 66667787 815) 3 844 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 66667787 815) (runQ 66667787 815 3) 3 844 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain242 : intervalExcluded (runQ 116063459 497 3) 291334891716057446046364585279732705651678220123264982678804595600110995918614848987830424635078079816784755448461427259976122141482731112859501922813183676282484914416828996713523151195009134221225736553233679015653629421180124357507847526152461950648330 :=
  intervalExcluded_join _ 120678441024543707314848528625606103402100467716109755154801036902393746923655583680528095151502442604125073237818504097665227968562834192658541534524933470183259673437149760191222216970687604270128650102139881526872683958545009197504578978935894746071035 _ _ midreplayChain241 rw242 (by decide +kernel)
private theorem smallPrime409 : IsPrimeNat 409 :=
  primeNatOfCompact 409 21 9 [2,2,2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime38447 : IsPrimeNat 38447 :=
  primeNatOfCompact 38447 5 16 [2,47,409]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime409 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83276203 : IsPrimeNat 83276203 :=
  primeNatOfCompact 83276203 2 27 [2,3,19,19,38447]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime38447 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw243 : intervalExcluded (runQ 83276203 816 3) 727825676395390722557465560264234736982897084904399173182443128059065470964282694523065869022679966733342149246124814497637526879568107972412637383721197012355802333064197200564095123904900975586936501913033596274746957518327960565454740073520671395676170 :=
  replay_one_prime 83276203 816 3 3 3 846 24 727825676395390722557465560264234736982897084904399173182443128059065470964282694523065869022679966733342149246124814497637526879568107972412637383721197012355802333064197200564095123904900975586936501913033596274746957518327960565454740073520671395676170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83276203.2 (lucasChecks_of_half (83276203) (runP 83276203 816) 3 846 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83276203 816) (runQ 83276203 816 3) 3 846 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain243 : intervalExcluded (runQ 116063459 497 3) 727825676395390722557465560264234736982897084904399173182443128059065470964282694523065869022679966733342149246124814497637526879568107972412637383721197012355802333064197200564095123904900975586936501913033596274746957518327960565454740073520671395676170 :=
  intervalExcluded_join _ 291334891716057446046364585279732705651678220123264982678804595600110995918614848987830424635078079816784755448461427259976122141482731112859501922813183676282484914416828996713523151195009134221225736553233679015653629421180124357507847526152461950648330 _ _ midreplayChain242 rw243 (by decide +kernel)
private theorem smallPrime2129 : IsPrimeNat 2129 :=
  primeNatOfCompact 2129 3 12 [2,2,2,2,7,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103895201 : IsPrimeNat 103895201 :=
  primeNatOfCompact 103895201 12 27 [2,2,2,2,2,5,5,61,2129]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime2129 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw244 : intervalExcluded (runQ 103895201 819 1) 1816067308978054020874201443459910896994672684547267792265306295503538915625003084453683067138664059946006327826885576743208738282547089016138582012963004366548882323800803311271143721123298374775825474187181901286197843950813767214338383711879489325629435 :=
  replay_one_prime 103895201 819 1 3 2 847 6 1816067308978054020874201443459910896994672684547267792265306295503538915625003084453683067138664059946006327826885576743208738282547089016138582012963004366548882323800803311271143721123298374775825474187181901286197843950813767214338383711879489325629435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime103895201.2 (lucasChecks_of_half (103895201) (runP 103895201 819) 3 847 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 103895201 819) (runQ 103895201 819 1) 2 847 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain244 : intervalExcluded (runQ 116063459 497 3) 1816067308978054020874201443459910896994672684547267792265306295503538915625003084453683067138664059946006327826885576743208738282547089016138582012963004366548882323800803311271143721123298374775825474187181901286197843950813767214338383711879489325629435 :=
  intervalExcluded_join _ 727825676395390722557465560264234736982897084904399173182443128059065470964282694523065869022679966733342149246124814497637526879568107972412637383721197012355802333064197200564095123904900975586936501913033596274746957518327960565454740073520671395676170 _ _ midreplayChain243 rw244 (by decide +kernel)
private theorem smallPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime489901 : IsPrimeNat 489901 :=
  primeNatOfCompact 489901 2 19 [2,2,3,5,5,23,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime71 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime126394459 : IsPrimeNat 126394459 :=
  primeNatOfCompact 126394459 7 27 [2,3,43,489901]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime489901 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw245 : intervalExcluded (runQ 126394459 818 3) 4418699666905057161228638433514066275570252370856466652997721688597800274256534942992305906958149526841360825054005105151312049519883569178901311188677327337276794495473671749160479759649845046748014994230721419898121774712761347211951340316429435975761930 :=
  replay_one_prime 126394459 818 3 3 3 848 24 4418699666905057161228638433514066275570252370856466652997721688597800274256534942992305906958149526841360825054005105151312049519883569178901311188677327337276794495473671749160479759649845046748014994230721419898121774712761347211951340316429435975761930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime126394459.2 (lucasChecks_of_half (126394459) (runP 126394459 818) 3 848 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 126394459 818) (runQ 126394459 818 3) 3 848 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain245 : intervalExcluded (runQ 116063459 497 3) 4418699666905057161228638433514066275570252370856466652997721688597800274256534942992305906958149526841360825054005105151312049519883569178901311188677327337276794495473671749160479759649845046748014994230721419898121774712761347211951340316429435975761930 :=
  intervalExcluded_join _ 1816067308978054020874201443459910896994672684547267792265306295503538915625003084453683067138664059946006327826885576743208738282547089016138582012963004366548882323800803311271143721123298374775825474187181901286197843950813767214338383711879489325629435 _ _ midreplayChain244 rw245 (by decide +kernel)
private theorem smallPrime173 : IsPrimeNat 173 :=
  primeNatOfCompact 173 2 8 [2,2,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime139439 : IsPrimeNat 139439 :=
  primeNatOfCompact 139439 11 18 [2,13,31,173]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime173 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78643597 : IsPrimeNat 78643597 :=
  primeNatOfCompact 78643597 5 27 [2,2,3,47,139439]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime139439 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw246 : intervalExcluded (runQ 78643597 822 1) 10997394620538406755619850893115228160666058079078625062267695339278912530655174011167843357675551497226715093804378900042205452809787077815717716546227099849365368263615092973379849144955295072512539549102803007075988035438648276418945700505909963721277435 :=
  replay_one_prime 78643597 822 1 3 2 850 6 10997394620538406755619850893115228160666058079078625062267695339278912530655174011167843357675551497226715093804378900042205452809787077815717716546227099849365368263615092973379849144955295072512539549102803007075988035438648276418945700505909963721277435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime78643597.2 (lucasChecks_of_half (78643597) (runP 78643597 822) 3 850 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78643597 822) (runQ 78643597 822 1) 2 850 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain246 : intervalExcluded (runQ 116063459 497 3) 10997394620538406755619850893115228160666058079078625062267695339278912530655174011167843357675551497226715093804378900042205452809787077815717716546227099849365368263615092973379849144955295072512539549102803007075988035438648276418945700505909963721277435 :=
  intervalExcluded_join _ 4418699666905057161228638433514066275570252370856466652997721688597800274256534942992305906958149526841360825054005105151312049519883569178901311188677327337276794495473671749160479759649845046748014994230721419898121774712761347211951340316429435975761930 _ _ midreplayChain245 rw246 (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime145361 : IsPrimeNat 145361 :=
  primeNatOfCompact 145361 6 18 [2,2,2,2,5,23,79]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime79 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime167 : IsPrimeNat 167 :=
  primeNatOfCompact 167 5 8 [2,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime83 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97101149 : IsPrimeNat 97101149 :=
  primeNatOfCompact 97101149 2 27 [2,2,167,145361]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime167 (PrimeFactors.cons smallPrime145361 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw247 : intervalExcluded (runQ 97101149 823 1) 27156938247895713483198123018970377049204167118125773287973838811719846389963956487883849511163992653830021256633212553221702154897508151903545320702840258191931485005833607062937616279729084751171946194826874236378927798822463999126317502688330463009832955 :=
  replay_one_prime 97101149 823 1 3 2 851 6 27156938247895713483198123018970377049204167118125773287973838811719846389963956487883849511163992653830021256633212553221702154897508151903545320702840258191931485005833607062937616279729084751171946194826874236378927798822463999126317502688330463009832955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime97101149.2 (lucasChecks_of_half (97101149) (runP 97101149 823) 3 851 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 97101149 823) (runQ 97101149 823 1) 2 851 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain247 : intervalExcluded (runQ 116063459 497 3) 27156938247895713483198123018970377049204167118125773287973838811719846389963956487883849511163992653830021256633212553221702154897508151903545320702840258191931485005833607062937616279729084751171946194826874236378927798822463999126317502688330463009832955 :=
  intervalExcluded_join _ 10997394620538406755619850893115228160666058079078625062267695339278912530655174011167843357675551497226715093804378900042205452809787077815717716546227099849365368263615092973379849144955295072512539549102803007075988035438648276418945700505909963721277435 _ _ midreplayChain246 rw247 (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1069 : IsPrimeNat 1069 :=
  primeNatOfCompact 1069 6 11 [2,2,3,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime89 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1051 : IsPrimeNat 1051 :=
  primeNatOfCompact 1051 7 11 [2,3,5,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime121340053 : IsPrimeNat 121340053 :=
  primeNatOfCompact 121340053 5 27 [2,2,3,3,3,1051,1069]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1051 (PrimeFactors.cons smallPrime1069 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw248 : intervalExcluded (runQ 121340053 824 1) 67871994518157411556974981966946355219347965613346935604824405610844897048748313953103071056938017495701218371185301067203368731001892649486737589520895044806167032338135467175533107132975119982332974523163289152563037687479704678769132164873345852233482235 :=
  replay_one_prime 121340053 824 1 3 2 852 6 67871994518157411556974981966946355219347965613346935604824405610844897048748313953103071056938017495701218371185301067203368731001892649486737589520895044806167032338135467175533107132975119982332974523163289152563037687479704678769132164873345852233482235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime121340053.2 (lucasChecks_of_half (121340053) (runP 121340053 824) 3 852 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 121340053 824) (runQ 121340053 824 1) 2 852 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain248 : intervalExcluded (runQ 116063459 497 3) 67871994518157411556974981966946355219347965613346935604824405610844897048748313953103071056938017495701218371185301067203368731001892649486737589520895044806167032338135467175533107132975119982332974523163289152563037687479704678769132164873345852233482235 :=
  intervalExcluded_join _ 27156938247895713483198123018970377049204167118125773287973838811719846389963956487883849511163992653830021256633212553221702154897508151903545320702840258191931485005833607062937616279729084751171946194826874236378927798822463999126317502688330463009832955 _ _ midreplayChain247 rw248 (by decide +kernel)
private theorem smallPrime641 : IsPrimeNat 641 :=
  primeNatOfCompact 641 3 10 [2,2,2,2,2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime35897 : IsPrimeNat 35897 :=
  primeNatOfCompact 35897 3 16 [2,2,2,7,641]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime641 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75383701 : IsPrimeNat 75383701 :=
  primeNatOfCompact 75383701 2 27 [2,2,3,5,5,7,35897]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime35897 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw249 : intervalExcluded (runQ 75383701 824 3) 168664575777972254017226991159355301250613973433976561816742807919184082654014509892948536316791273741365826864411860813841564898957019770644274563285509206429955936209631784322879841290762043269828281149498392378429418246082404499118961391793524487560888330 :=
  replay_one_prime 75383701 824 3 3 3 854 24 168664575777972254017226991159355301250613973433976561816742807919184082654014509892948536316791273741365826864411860813841564898957019770644274563285509206429955936209631784322879841290762043269828281149498392378429418246082404499118961391793524487560888330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75383701.2 (lucasChecks_of_half (75383701) (runP 75383701 824) 3 854 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75383701 824) (runQ 75383701 824 3) 3 854 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain249 : intervalExcluded (runQ 116063459 497 3) 168664575777972254017226991159355301250613973433976561816742807919184082654014509892948536316791273741365826864411860813841564898957019770644274563285509206429955936209631784322879841290762043269828281149498392378429418246082404499118961391793524487560888330 :=
  intervalExcluded_join _ 67871994518157411556974981966946355219347965613346935604824405610844897048748313953103071056938017495701218371185301067203368731001892649486737589520895044806167032338135467175533107132975119982332974523163289152563037687479704678769132164873345852233482235 _ _ midreplayChain248 rw249 (by decide +kernel)
private theorem smallPrime14879 : IsPrimeNat 14879 :=
  primeNatOfCompact 14879 7 14 [2,43,173]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime173 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29759 : IsPrimeNat 29759 :=
  primeNatOfCompact 29759 7 15 [2,14879]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime14879 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime357109 : IsPrimeNat 357109 :=
  primeNatOfCompact 357109 6 19 [2,2,3,29759]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29759 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93562559 : IsPrimeNat 93562559 :=
  primeNatOfCompact 93562559 19 27 [2,131,357109]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime131 (PrimeFactors.cons smallPrime357109 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw250 : intervalExcluded (runQ 93562559 827 1) 418676427744944491829866176953547525484941199043566849274119511690314275367751158004701337577029449379559937408361516442256912605312259761697595793011003505164755220734357687983101816682562715470652242848053617248427555234645788744457724972627803208689909755 :=
  replay_one_prime 93562559 827 1 3 2 855 6 418676427744944491829866176953547525484941199043566849274119511690314275367751158004701337577029449379559937408361516442256912605312259761697595793011003505164755220734357687983101816682562715470652242848053617248427555234645788744457724972627803208689909755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93562559.2 (lucasChecks_of_half (93562559) (runP 93562559 827) 3 855 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93562559 827) (runQ 93562559 827 1) 2 855 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain250 : intervalExcluded (runQ 116063459 497 3) 418676427744944491829866176953547525484941199043566849274119511690314275367751158004701337577029449379559937408361516442256912605312259761697595793011003505164755220734357687983101816682562715470652242848053617248427555234645788744457724972627803208689909755 :=
  intervalExcluded_join _ 168664575777972254017226991159355301250613973433976561816742807919184082654014509892948536316791273741365826864411860813841564898957019770644274563285509206429955936209631784322879841290762043269828281149498392378429418246082404499118961391793524487560888330 _ _ midreplayChain249 rw250 (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime709 : IsPrimeNat 709 :=
  primeNatOfCompact 709 2 10 [2,2,3,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime116363917 : IsPrimeNat 116363917 :=
  primeNatOfCompact 116363917 5 27 [2,2,3,3,47,97,709]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime97 (PrimeFactors.cons smallPrime709 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw251 : intervalExcluded (runQ 116363917 826 3) 1041417199543873485052877314655960128475859289726910787741176534224812300031429029783440447703069685260720884154350130703050109415686451115400099647926081029094141126064101710872990491826948494863668564743611912732010513261768269631436928071274514081392885770 :=
  replay_one_prime 116363917 826 3 3 3 856 24 1041417199543873485052877314655960128475859289726910787741176534224812300031429029783440447703069685260720884154350130703050109415686451115400099647926081029094141126064101710872990491826948494863668564743611912732010513261768269631436928071274514081392885770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime116363917.2 (lucasChecks_of_half (116363917) (runP 116363917 826) 3 856 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 116363917 826) (runQ 116363917 826 3) 3 856 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain251 : intervalExcluded (runQ 116063459 497 3) 1041417199543873485052877314655960128475859289726910787741176534224812300031429029783440447703069685260720884154350130703050109415686451115400099647926081029094141126064101710872990491826948494863668564743611912732010513261768269631436928071274514081392885770 :=
  intervalExcluded_join _ 418676427744944491829866176953547525484941199043566849274119511690314275367751158004701337577029449379559937408361516442256912605312259761697595793011003505164755220734357687983101816682562715470652242848053617248427555234645788744457724972627803208689909755 _ _ midreplayChain250 rw251 (by decide +kernel)
private theorem smallPrime1951 : IsPrimeNat 1951 :=
  primeNatOfCompact 1951 3 11 [2,3,5,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime81943 : IsPrimeNat 81943 :=
  primeNatOfCompact 81943 5 17 [2,3,7,1951]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1951 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71290411 : IsPrimeNat 71290411 :=
  primeNatOfCompact 71290411 2 27 [2,3,5,29,81943]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime81943 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw252 : intervalExcluded (runQ 71290411 828 3) 2552099038671988096840087653439844970452715590273556976202588187141979253486143421954168507778088763508276676098725973816235878475601915227665687236761052455235733550258973262783467866982693581023482423622855627424819752217602318381357242306602566590734008330 :=
  replay_one_prime 71290411 828 3 3 3 858 24 2552099038671988096840087653439844970452715590273556976202588187141979253486143421954168507778088763508276676098725973816235878475601915227665687236761052455235733550258973262783467866982693581023482423622855627424819752217602318381357242306602566590734008330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71290411.2 (lucasChecks_of_half (71290411) (runP 71290411 828) 3 858 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71290411 828) (runQ 71290411 828 3) 3 858 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain252 : intervalExcluded (runQ 116063459 497 3) 2552099038671988096840087653439844970452715590273556976202588187141979253486143421954168507778088763508276676098725973816235878475601915227665687236761052455235733550258973262783467866982693581023482423622855627424819752217602318381357242306602566590734008330 :=
  intervalExcluded_join _ 1041417199543873485052877314655960128475859289726910787741176534224812300031429029783440447703069685260720884154350130703050109415686451115400099647926081029094141126064101710872990491826948494863668564743611912732010513261768269631436928071274514081392885770 _ _ midreplayChain251 rw252 (by decide +kernel)
private theorem smallPrime163 : IsPrimeNat 163 :=
  primeNatOfCompact 163 2 8 [2,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2973121 : IsPrimeNat 2973121 :=
  primeNatOfCompact 2973121 11 22 [2,2,2,2,2,2,3,5,19,163]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime163 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83247389 : IsPrimeNat 83247389 :=
  primeNatOfCompact 83247389 2 27 [2,2,7,2973121]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime2973121 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw253 : intervalExcluded (runQ 83247389 829 3) 5960284937587273455360397562583948698373213779055570713755615790230558360643778237081837161481705610374514832712007889719811061019557304729313708889993141820725769067561128184477280466000078153772037012214578246913825147332713591610369498312052125197517455370 :=
  replay_one_prime 83247389 829 3 3 3 859 24 5960284937587273455360397562583948698373213779055570713755615790230558360643778237081837161481705610374514832712007889719811061019557304729313708889993141820725769067561128184477280466000078153772037012214578246913825147332713591610369498312052125197517455370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83247389.2 (lucasChecks_of_half (83247389) (runP 83247389 829) 3 859 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83247389 829) (runQ 83247389 829 3) 3 859 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain253 : intervalExcluded (runQ 116063459 497 3) 5960284937587273455360397562583948698373213779055570713755615790230558360643778237081837161481705610374514832712007889719811061019557304729313708889993141820725769067561128184477280466000078153772037012214578246913825147332713591610369498312052125197517455370 :=
  intervalExcluded_join _ 2552099038671988096840087653439844970452715590273556976202588187141979253486143421954168507778088763508276676098725973816235878475601915227665687236761052455235733550258973262783467866982693581023482423622855627424819752217602318381357242306602566590734008330 _ _ midreplayChain252 rw253 (by decide +kernel)
private theorem smallPrime463 : IsPrimeNat 463 :=
  primeNatOfCompact 463 3 9 [2,3,7,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime193 : IsPrimeNat 193 :=
  primeNatOfCompact 193 5 8 [2,2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2144617 : IsPrimeNat 2144617 :=
  primeNatOfCompact 2144617 5 22 [2,2,2,3,193,463]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime193 (PrimeFactors.cons smallPrime463 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime102941617 : IsPrimeNat 102941617 :=
  primeNatOfCompact 102941617 10 27 [2,2,2,2,3,2144617]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2144617 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw254 : intervalExcluded (runQ 102941617 832 1) 14740675392377243401975685816530543132243676637177441856629214695900347828507623049045146118243225416953906685766651191535028865730284887925969678001628835180304208252905680480966569436371429433676728033385345832536187298839913744760188697899496075633528668155 :=
  replay_one_prime 102941617 832 1 3 2 860 6 14740675392377243401975685816530543132243676637177441856629214695900347828507623049045146118243225416953906685766651191535028865730284887925969678001628835180304208252905680480966569436371429433676728033385345832536187298839913744760188697899496075633528668155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime102941617.2 (lucasChecks_of_half (102941617) (runP 102941617 832) 3 860 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 102941617 832) (runQ 102941617 832 1) 2 860 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain254 : intervalExcluded (runQ 116063459 497 3) 14740675392377243401975685816530543132243676637177441856629214695900347828507623049045146118243225416953906685766651191535028865730284887925969678001628835180304208252905680480966569436371429433676728033385345832536187298839913744760188697899496075633528668155 :=
  intervalExcluded_join _ 5960284937587273455360397562583948698373213779055570713755615790230558360643778237081837161481705610374514832712007889719811061019557304729313708889993141820725769067561128184477280466000078153772037012214578246913825147332713591610369498312052125197517455370 _ _ midreplayChain253 rw254 (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6661 : IsPrimeNat 6661 :=
  primeNatOfCompact 6661 6 13 [2,2,3,3,5,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime37 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime346373 : IsPrimeNat 346373 :=
  primeNatOfCompact 346373 2 19 [2,2,13,6661]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime6661 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4849223 : IsPrimeNat 4849223 :=
  primeNatOfCompact 4849223 5 23 [2,7,346373]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime346373 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime126079799 : IsPrimeNat 126079799 :=
  primeNatOfCompact 126079799 19 27 [2,13,4849223]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime4849223 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw255 : intervalExcluded (runQ 126079799 833 1) 36107872496216354951859181901821529682676602397577022646108195607359887852710290804765174118330317148238301856210701316880362212504827991626433920938702278440737594696622831580321657474202160868342406189848167862209705815366961995879701291912680707495863255035 :=
  replay_one_prime 126079799 833 1 3 2 861 6 36107872496216354951859181901821529682676602397577022646108195607359887852710290804765174118330317148238301856210701316880362212504827991626433920938702278440737594696622831580321657474202160868342406189848167862209705815366961995879701291912680707495863255035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime126079799.2 (lucasChecks_of_half (126079799) (runP 126079799 833) 3 861 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 126079799 833) (runQ 126079799 833 1) 2 861 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain255 : intervalExcluded (runQ 116063459 497 3) 36107872496216354951859181901821529682676602397577022646108195607359887852710290804765174118330317148238301856210701316880362212504827991626433920938702278440737594696622831580321657474202160868342406189848167862209705815366961995879701291912680707495863255035 :=
  intervalExcluded_join _ 14740675392377243401975685816530543132243676637177441856629214695900347828507623049045146118243225416953906685766651191535028865730284887925969678001628835180304208252905680480966569436371429433676728033385345832536187298839913744760188697899496075633528668155 _ _ midreplayChain254 rw255 (by decide +kernel)
private theorem smallPrime3541 : IsPrimeNat 3541 :=
  primeNatOfCompact 3541 7 12 [2,2,3,5,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime59 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime277 : IsPrimeNat 277 :=
  primeNatOfCompact 277 5 9 [2,2,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1109 : IsPrimeNat 1109 :=
  primeNatOfCompact 1109 2 11 [2,2,277]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime277 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78539381 : IsPrimeNat 78539381 :=
  primeNatOfCompact 78539381 2 27 [2,2,5,1109,3541]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1109 (PrimeFactors.cons smallPrime3541 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw256 : intervalExcluded (runQ 78539381 835 1) 89971271451019916679762630196942674813450385513029419041136629414485809457271911169092159660276230686450300203220961258152656135688149375105310990793334494196811842027179627175189730717063125503936917862670247051458055923170419489863440849290130889798362071035 :=
  replay_one_prime 78539381 835 1 3 2 863 6 89971271451019916679762630196942674813450385513029419041136629414485809457271911169092159660276230686450300203220961258152656135688149375105310990793334494196811842027179627175189730717063125503936917862670247051458055923170419489863440849290130889798362071035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime78539381.2 (lucasChecks_of_half (78539381) (runP 78539381 835) 3 863 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78539381 835) (runQ 78539381 835 1) 2 863 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain256 : intervalExcluded (runQ 116063459 497 3) 89971271451019916679762630196942674813450385513029419041136629414485809457271911169092159660276230686450300203220961258152656135688149375105310990793334494196811842027179627175189730717063125503936917862670247051458055923170419489863440849290130889798362071035 :=
  intervalExcluded_join _ 36107872496216354951859181901821529682676602397577022646108195607359887852710290804765174118330317148238301856210701316880362212504827991626433920938702278440737594696622831580321657474202160868342406189848167862209705815366961995879701291912680707495863255035 _ _ midreplayChain255 rw256 (by decide +kernel)
private theorem smallPrime2251 : IsPrimeNat 2251 :=
  primeNatOfCompact 2251 7 12 [2,3,3,5,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime257 : IsPrimeNat 257 :=
  primeNatOfCompact 257 3 9 [2,2,2,2,2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97189177 : IsPrimeNat 97189177 :=
  primeNatOfCompact 97189177 11 27 [2,2,2,3,7,257,2251]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime257 (PrimeFactors.cons smallPrime2251 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw257 : intervalExcluded (runQ 97189177 834 3) 222671320161492525965151229908374411081693437292154161831150621300360584693965787984531602930123588651106117787049479644580880773469084672810178209177858342853489485751755532586220019922056300005097807098569323670067761425135456592523632406287715850517856911370 :=
  replay_one_prime 97189177 834 3 3 3 864 24 222671320161492525965151229908374411081693437292154161831150621300360584693965787984531602930123588651106117787049479644580880773469084672810178209177858342853489485751755532586220019922056300005097807098569323670067761425135456592523632406287715850517856911370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime97189177.2 (lucasChecks_of_half (97189177) (runP 97189177 834) 3 864 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 97189177 834) (runQ 97189177 834 3) 3 864 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain257 : intervalExcluded (runQ 116063459 497 3) 222671320161492525965151229908374411081693437292154161831150621300360584693965787984531602930123588651106117787049479644580880773469084672810178209177858342853489485751755532586220019922056300005097807098569323670067761425135456592523632406287715850517856911370 :=
  intervalExcluded_join _ 89971271451019916679762630196942674813450385513029419041136629414485809457271911169092159660276230686450300203220961258152656135688149375105310990793334494196811842027179627175189730717063125503936917862670247051458055923170419489863440849290130889798362071035 _ _ midreplayChain256 rw257 (by decide +kernel)
private theorem smallPrime1009609 : IsPrimeNat 1009609 :=
  primeNatOfCompact 1009609 11 20 [2,2,2,3,23,31,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime59 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime12115309 : IsPrimeNat 12115309 :=
  primeNatOfCompact 12115309 2 24 [2,2,3,1009609]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1009609 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime121153091 : IsPrimeNat 121153091 :=
  primeNatOfCompact 121153091 10 27 [2,5,12115309]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime12115309 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw258 : intervalExcluded (runQ 121153091 837 1) 555150677212040568963266965124135307532274163456680917348608021592962439639575181557030036012531102657532057070739969922423668742626566352170607356881766927542518676432986801589476972721740401642477435266550620969003029547327593068939467541113649117945145589755 :=
  replay_one_prime 121153091 837 1 3 2 865 6 555150677212040568963266965124135307532274163456680917348608021592962439639575181557030036012531102657532057070739969922423668742626566352170607356881766927542518676432986801589476972721740401642477435266550620969003029547327593068939467541113649117945145589755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime121153091.2 (lucasChecks_of_half (121153091) (runP 121153091 837) 3 865 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 121153091 837) (runQ 121153091 837 1) 2 865 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain258 : intervalExcluded (runQ 116063459 497 3) 555150677212040568963266965124135307532274163456680917348608021592962439639575181557030036012531102657532057070739969922423668742626566352170607356881766927542518676432986801589476972721740401642477435266550620969003029547327593068939467541113649117945145589755 :=
  intervalExcluded_join _ 222671320161492525965151229908374411081693437292154161831150621300360584693965787984531602930123588651106117787049479644580880773469084672810178209177858342853489485751755532586220019922056300005097807098569323670067761425135456592523632406287715850517856911370 _ _ midreplayChain257 rw258 (by decide +kernel)
private theorem smallPrime613 : IsPrimeNat 613 :=
  primeNatOfCompact 613 2 10 [2,2,3,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime89 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75272723 : IsPrimeNat 75272723 :=
  primeNatOfCompact 75272723 2 27 [2,7,7,7,179,613]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime179 (PrimeFactors.cons smallPrime613 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw259 : intervalExcluded (runQ 75272723 837 3) 1379666100274547415792615359383268153460374747382432535409853176422715635654527790100445084094512395700245878019108935850392073146775522928030241550050865336567238851659734990292593026208868953438190001064669363084686188626481029801707673937588231127319047045130 :=
  replay_one_prime 75272723 837 3 3 3 867 24 1379666100274547415792615359383268153460374747382432535409853176422715635654527790100445084094512395700245878019108935850392073146775522928030241550050865336567238851659734990292593026208868953438190001064669363084686188626481029801707673937588231127319047045130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75272723.2 (lucasChecks_of_half (75272723) (runP 75272723 837) 3 867 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75272723 837) (runQ 75272723 837 3) 3 867 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain259 : intervalExcluded (runQ 116063459 497 3) 1379666100274547415792615359383268153460374747382432535409853176422715635654527790100445084094512395700245878019108935850392073146775522928030241550050865336567238851659734990292593026208868953438190001064669363084686188626481029801707673937588231127319047045130 :=
  intervalExcluded_join _ 555150677212040568963266965124135307532274163456680917348608021592962439639575181557030036012531102657532057070739969922423668742626566352170607356881766927542518676432986801589476972721740401642477435266550620969003029547327593068939467541113649117945145589755 _ _ midreplayChain258 rw259 (by decide +kernel)
private theorem smallPrime239 : IsPrimeNat 239 :=
  primeNatOfCompact 239 7 8 [2,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime43499 : IsPrimeNat 43499 :=
  primeNatOfCompact 43499 2 16 [2,7,13,239]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime239 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5219881 : IsPrimeNat 5219881 :=
  primeNatOfCompact 5219881 11 23 [2,2,2,3,5,43499]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43499 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93957859 : IsPrimeNat 93957859 :=
  primeNatOfCompact 93957859 2 27 [2,3,3,5219881]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5219881 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw260 : intervalExcluded (runQ 93957859 838 3) 3444288123246870911840320355573357858251527651038191224703043942253228705222301970232675521744984258081268256291210209049330751683911338983263102712402755726564380354449706733613923447433041944732702743734780363886417393727454452904105716676302246175418792017930 :=
  replay_one_prime 93957859 838 3 3 3 868 24 3444288123246870911840320355573357858251527651038191224703043942253228705222301970232675521744984258081268256291210209049330751683911338983263102712402755726564380354449706733613923447433041944732702743734780363886417393727454452904105716676302246175418792017930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93957859.2 (lucasChecks_of_half (93957859) (runP 93957859 838) 3 868 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93957859 838) (runQ 93957859 838 3) 3 868 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain260 : intervalExcluded (runQ 116063459 497 3) 3444288123246870911840320355573357858251527651038191224703043942253228705222301970232675521744984258081268256291210209049330751683911338983263102712402755726564380354449706733613923447433041944732702743734780363886417393727454452904105716676302246175418792017930 :=
  intervalExcluded_join _ 1379666100274547415792615359383268153460374747382432535409853176422715635654527790100445084094512395700245878019108935850392073146775522928030241550050865336567238851659734990292593026208868953438190001064669363084686188626481029801707673937588231127319047045130 _ _ midreplayChain259 rw260 (by decide +kernel)
private theorem smallPrime2459 : IsPrimeNat 2459 :=
  primeNatOfCompact 2459 2 12 [2,1229]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1229 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1829497 : IsPrimeNat 1829497 :=
  primeNatOfCompact 1829497 11 21 [2,2,2,3,31,2459]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime2459 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime117087809 : IsPrimeNat 117087809 :=
  primeNatOfCompact 117087809 3 27 [2,2,2,2,2,2,1829497]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1829497 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw261 : intervalExcluded (runQ 117087809 841 1) 8584362270657914441690615114850273682707136686947674825657874788933900085364571698700099095469003045678728036371886024691518580281660935501022099005836133273016074007075013536257801454451224894638164433103864359099185891220403075336900247375857983874630774947835 :=
  replay_one_prime 117087809 841 1 3 2 869 6 8584362270657914441690615114850273682707136686947674825657874788933900085364571698700099095469003045678728036371886024691518580281660935501022099005836133273016074007075013536257801454451224894638164433103864359099185891220403075336900247375857983874630774947835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime117087809.2 (lucasChecks_of_half (117087809) (runP 117087809 841) 3 869 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 117087809 841) (runQ 117087809 841 1) 2 869 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain261 : intervalExcluded (runQ 116063459 497 3) 8584362270657914441690615114850273682707136686947674825657874788933900085364571698700099095469003045678728036371886024691518580281660935501022099005836133273016074007075013536257801454451224894638164433103864359099185891220403075336900247375857983874630774947835 :=
  intervalExcluded_join _ 3444288123246870911840320355573357858251527651038191224703043942253228705222301970232675521744984258081268256291210209049330751683911338983263102712402755726564380354449706733613923447433041944732702743734780363886417393727454452904105716676302246175418792017930 _ _ midreplayChain260 rw261 (by decide +kernel)
private theorem smallPrime673 : IsPrimeNat 673 :=
  primeNatOfCompact 673 5 10 [2,2,2,2,2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71339 : IsPrimeNat 71339 :=
  primeNatOfCompact 71339 2 17 [2,53,673]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime673 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2282849 : IsPrimeNat 2282849 :=
  primeNatOfCompact 2282849 3 22 [2,2,2,2,2,71339]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime71339 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73051169 : IsPrimeNat 73051169 :=
  primeNatOfCompact 73051169 3 27 [2,2,2,2,2,2282849]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2282849 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw262 : intervalExcluded (runQ 73051169 841 3) 21423159399662352519295386950792861876566207490459222372029489334359298326782483521383785372219349522592620432073873475195980366317920616312267488999134567733985708520938982110920062792107152061756309535263729799560304909350802910815612986906112765335797770485770 :=
  replay_one_prime 73051169 841 3 3 3 871 24 21423159399662352519295386950792861876566207490459222372029489334359298326782483521383785372219349522592620432073873475195980366317920616312267488999134567733985708520938982110920062792107152061756309535263729799560304909350802910815612986906112765335797770485770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73051169.2 (lucasChecks_of_half (73051169) (runP 73051169 841) 3 871 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73051169 841) (runQ 73051169 841 3) 3 871 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain262 : intervalExcluded (runQ 116063459 497 3) 21423159399662352519295386950792861876566207490459222372029489334359298326782483521383785372219349522592620432073873475195980366317920616312267488999134567733985708520938982110920062792107152061756309535263729799560304909350802910815612986906112765335797770485770 :=
  intervalExcluded_join _ 8584362270657914441690615114850273682707136686947674825657874788933900085364571698700099095469003045678728036371886024691518580281660935501022099005836133273016074007075013536257801454451224894638164433103864359099185891220403075336900247375857983874630774947835 _ _ midreplayChain261 rw262 (by decide +kernel)
private theorem smallPrime1063 : IsPrimeNat 1063 :=
  primeNatOfCompact 1063 3 11 [2,3,3,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6379 : IsPrimeNat 6379 :=
  primeNatOfCompact 6379 2 13 [2,3,1063]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1063 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime593 : IsPrimeNat 593 :=
  primeNatOfCompact 593 3 10 [2,2,2,2,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1187 : IsPrimeNat 1187 :=
  primeNatOfCompact 1187 2 11 [2,593]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime593 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime90862477 : IsPrimeNat 90862477 :=
  primeNatOfCompact 90862477 5 27 [2,2,3,1187,6379]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1187 (PrimeFactors.cons smallPrime6379 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw263 : intervalExcluded (runQ 90862477 842 3) 53293091811279688448253830216529910535002495773314149489282366390740908032653437564143927842036780683182029691517801472578894296051953301048453571962184963272366484889859114518944540210886752154420287367414512910717768662644520155879139627831499104408043687772170 :=
  replay_one_prime 90862477 842 3 3 3 872 24 53293091811279688448253830216529910535002495773314149489282366390740908032653437564143927842036780683182029691517801472578894296051953301048453571962184963272366484889859114518944540210886752154420287367414512910717768662644520155879139627831499104408043687772170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime90862477.2 (lucasChecks_of_half (90862477) (runP 90862477 842) 3 872 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 90862477 842) (runQ 90862477 842 3) 3 872 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain263 : intervalExcluded (runQ 116063459 497 3) 53293091811279688448253830216529910535002495773314149489282366390740908032653437564143927842036780683182029691517801472578894296051953301048453571962184963272366484889859114518944540210886752154420287367414512910717768662644520155879139627831499104408043687772170 :=
  intervalExcluded_join _ 21423159399662352519295386950792861876566207490459222372029489334359298326782483521383785372219349522592620432073873475195980366317920616312267488999134567733985708520938982110920062792107152061756309535263729799560304909350802910815612986906112765335797770485770 _ _ midreplayChain262 rw263 (by decide +kernel)
private theorem smallPrime433 : IsPrimeNat 433 :=
  primeNatOfCompact 433 5 9 [2,2,2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime56643329 : IsPrimeNat 56643329 :=
  primeNatOfCompact 56643329 3 26 [2,2,2,2,2,2,2,2,7,73,433]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime73 (PrimeFactors.cons smallPrime433 PrimeFactors.nil))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113286659 : IsPrimeNat 113286659 :=
  primeNatOfCompact 113286659 2 27 [2,56643329]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime56643329 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw264 : intervalExcluded (runQ 113286659 845 1) 132890859206493664460931894013497345842318062775690813559206747049630311215169070209410288921826919570185823408508935274871343177533728909895346618917554026821525151614480465122024335013066297519829366696096027313179703514485870622208701975657871367514654968381435 :=
  replay_one_prime 113286659 845 1 3 2 873 6 132890859206493664460931894013497345842318062775690813559206747049630311215169070209410288921826919570185823408508935274871343177533728909895346618917554026821525151614480465122024335013066297519829366696096027313179703514485870622208701975657871367514654968381435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime113286659.2 (lucasChecks_of_half (113286659) (runP 113286659 845) 3 873 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 113286659 845) (runQ 113286659 845 1) 2 873 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain264 : intervalExcluded (runQ 116063459 497 3) 132890859206493664460931894013497345842318062775690813559206747049630311215169070209410288921826919570185823408508935274871343177533728909895346618917554026821525151614480465122024335013066297519829366696096027313179703514485870622208701975657871367514654968381435 :=
  intervalExcluded_join _ 53293091811279688448253830216529910535002495773314149489282366390740908032653437564143927842036780683182029691517801472578894296051953301048453571962184963272366484889859114518944540210886752154420287367414512910717768662644520155879139627831499104408043687772170 _ _ midreplayChain263 rw264 (by decide +kernel)
private theorem smallPrime73613 : IsPrimeNat 73613 :=
  primeNatOfCompact 73613 2 17 [2,2,7,11,239]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime239 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime883357 : IsPrimeNat 883357 :=
  primeNatOfCompact 883357 5 20 [2,2,3,73613]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime73613 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8833571 : IsPrimeNat 8833571 :=
  primeNatOfCompact 8833571 2 24 [2,5,883357]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime883357 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70668569 : IsPrimeNat 70668569 :=
  primeNatOfCompact 70668569 3 27 [2,2,2,8833571]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime8833571 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw265 : intervalExcluded (runQ 70668569 847 1) 331590919396903841078770391009360567901458445842603153498416352419479369502834372925043378743548656393975823909363551081112895436848272532999109288513552934972327177981420535974244597982185759325979962692318930044792811383482930592582082872342968579498270953308155 :=
  replay_one_prime 70668569 847 1 3 2 875 6 331590919396903841078770391009360567901458445842603153498416352419479369502834372925043378743548656393975823909363551081112895436848272532999109288513552934972327177981420535974244597982185759325979962692318930044792811383482930592582082872342968579498270953308155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime70668569.2 (lucasChecks_of_half (70668569) (runP 70668569 847) 3 875 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 70668569 847) (runQ 70668569 847 1) 2 875 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain265 : intervalExcluded (runQ 116063459 497 3) 331590919396903841078770391009360567901458445842603153498416352419479369502834372925043378743548656393975823909363551081112895436848272532999109288513552934972327177981420535974244597982185759325979962692318930044792811383482930592582082872342968579498270953308155 :=
  intervalExcluded_join _ 132890859206493664460931894013497345842318062775690813559206747049630311215169070209410288921826919570185823408508935274871343177533728909895346618917554026821525151614480465122024335013066297519829366696096027313179703514485870622208701975657871367514654968381435 _ _ midreplayChain264 rw265 (by decide +kernel)
private theorem smallPrime87478939 : IsPrimeNat 87478939 :=
  primeNatOfCompact 87478939 2 27 [2,3,3,47,53,1951]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime1951 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw266 : intervalExcluded (runQ 87478939 846 3) 820937008385599767913666094756043568632528596833477266706662779315826762432303063507996639961983369331295531603079598621787828533316654117323489839003546198076125636297484110647217117357029010358086698248655451051618085393924104869018131103875482053268855502929930 :=
  replay_one_prime 87478939 846 3 3 3 876 24 820937008385599767913666094756043568632528596833477266706662779315826762432303063507996639961983369331295531603079598621787828533316654117323489839003546198076125636297484110647217117357029010358086698248655451051618085393924104869018131103875482053268855502929930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87478939.2 (lucasChecks_of_half (87478939) (runP 87478939 846) 3 876 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 87478939 846) (runQ 87478939 846 3) 3 876 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain266 : intervalExcluded (runQ 116063459 497 3) 820937008385599767913666094756043568632528596833477266706662779315826762432303063507996639961983369331295531603079598621787828533316654117323489839003546198076125636297484110647217117357029010358086698248655451051618085393924104869018131103875482053268855502929930 :=
  intervalExcluded_join _ 331590919396903841078770391009360567901458445842603153498416352419479369502834372925043378743548656393975823909363551081112895436848272532999109288513552934972327177981420535974244597982185759325979962692318930044792811383482930592582082872342968579498270953308155 _ _ midreplayChain265 rw266 (by decide +kernel)
private theorem smallPrime181 : IsPrimeNat 181 :=
  primeNatOfCompact 181 2 8 [2,2,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1087 : IsPrimeNat 1087 :=
  primeNatOfCompact 1087 3 11 [2,3,181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime181 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4349 : IsPrimeNat 4349 :=
  primeNatOfCompact 4349 2 13 [2,2,1087]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1087 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime339223 : IsPrimeNat 339223 :=
  primeNatOfCompact 339223 3 19 [2,3,13,4349]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime4349 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109229807 : IsPrimeNat 109229807 :=
  primeNatOfCompact 109229807 5 27 [2,7,23,339223]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime339223 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw267 : intervalExcluded (runQ 109229807 847 3) 2050111535648973617031512926617602234186273168084526790642860929046049570992517734868439955351903176815327629361549187584347599498052238587873137137175804647823608710218270571195706221722799561956617030733943239249076637870238662759515424392081752539557454067793930 :=
  replay_one_prime 109229807 847 3 3 3 877 24 2050111535648973617031512926617602234186273168084526790642860929046049570992517734868439955351903176815327629361549187584347599498052238587873137137175804647823608710218270571195706221722799561956617030733943239249076637870238662759515424392081752539557454067793930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime109229807.2 (lucasChecks_of_half (109229807) (runP 109229807 847) 3 877 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 109229807 847) (runQ 109229807 847 3) 3 877 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain267 : intervalExcluded (runQ 116063459 497 3) 2050111535648973617031512926617602234186273168084526790642860929046049570992517734868439955351903176815327629361549187584347599498052238587873137137175804647823608710218270571195706221722799561956617030733943239249076637870238662759515424392081752539557454067793930 :=
  intervalExcluded_join _ 820937008385599767913666094756043568632528596833477266706662779315826762432303063507996639961983369331295531603079598621787828533316654117323489839003546198076125636297484110647217117357029010358086698248655451051618085393924104869018131103875482053268855502929930 _ _ midreplayChain266 rw267 (by decide +kernel)
private theorem smallPrime73877 : IsPrimeNat 73877 :=
  primeNatOfCompact 73877 2 17 [2,2,11,23,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime73 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime443263 : IsPrimeNat 443263 :=
  primeNatOfCompact 443263 3 19 [2,3,73877]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime73877 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68262503 : IsPrimeNat 68262503 :=
  primeNatOfCompact 68262503 5 27 [2,7,11,443263]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime443263 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw268 : intervalExcluded (runQ 68262503 849 3) 5124818900488313358625068421031737330230645731899517658209857171956323093311899923214552125228204666261685612802580141961583462791565288795627215104238892459069273391725422549581493247441928383759288558674351317715678532320288008101576520632715346973992120190238730 :=
  replay_one_prime 68262503 849 3 3 3 879 24 5124818900488313358625068421031737330230645731899517658209857171956323093311899923214552125228204666261685612802580141961583462791565288795627215104238892459069273391725422549581493247441928383759288558674351317715678532320288008101576520632715346973992120190238730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68262503.2 (lucasChecks_of_half (68262503) (runP 68262503 849) 3 879 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68262503 849) (runQ 68262503 849 3) 3 879 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain268 : intervalExcluded (runQ 116063459 497 3) 5124818900488313358625068421031737330230645731899517658209857171956323093311899923214552125228204666261685612802580141961583462791565288795627215104238892459069273391725422549581493247441928383759288558674351317715678532320288008101576520632715346973992120190238730 :=
  intervalExcluded_join _ 2050111535648973617031512926617602234186273168084526790642860929046049570992517734868439955351903176815327629361549187584347599498052238587873137137175804647823608710218270571195706221722799561956617030733943239249076637870238662759515424392081752539557454067793930 _ _ midreplayChain267 rw268 (by decide +kernel)
private theorem smallPrime157 : IsPrimeNat 157 :=
  primeNatOfCompact 157 5 8 [2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1571 : IsPrimeNat 1571 :=
  primeNatOfCompact 1571 2 11 [2,5,157]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime157 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83731159 : IsPrimeNat 83731159 :=
  primeNatOfCompact 83731159 3 27 [2,3,3,3,3,7,47,1571]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime1571 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw269 : intervalExcluded (runQ 83731159 850 3) 12572261705756442698061031408335183444526717821945377100012790513478980692561786931919723339511026022450396630008872469174706846444559381452144550064923001094004136425440791113129660497769513337861695696486340074740915843141487915617345346969321336465482464960184330 :=
  replay_one_prime 83731159 850 3 3 3 880 24 12572261705756442698061031408335183444526717821945377100012790513478980692561786931919723339511026022450396630008872469174706846444559381452144550064923001094004136425440791113129660497769513337861695696486340074740915843141487915617345346969321336465482464960184330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83731159.2 (lucasChecks_of_half (83731159) (runP 83731159 850) 3 880 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83731159 850) (runQ 83731159 850 3) 3 880 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain269 : intervalExcluded (runQ 116063459 497 3) 12572261705756442698061031408335183444526717821945377100012790513478980692561786931919723339511026022450396630008872469174706846444559381452144550064923001094004136425440791113129660497769513337861695696486340074740915843141487915617345346969321336465482464960184330 :=
  intervalExcluded_join _ 5124818900488313358625068421031737330230645731899517658209857171956323093311899923214552125228204666261685612802580141961583462791565288795627215104238892459069273391725422549581493247441928383759288558674351317715678532320288008101576520632715346973992120190238730 _ _ midreplayChain268 rw269 (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime14741 : IsPrimeNat 14741 :=
  primeNatOfCompact 14741 2 14 [2,2,5,11,67]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime67 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime104218871 : IsPrimeNat 104218871 :=
  primeNatOfCompact 104218871 11 27 [2,5,7,101,14741]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime101 (PrimeFactors.cons smallPrime14741 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw270 : intervalExcluded (runQ 104218871 851 3) 31296997116461045498441376703557460805396606554525925648123110606274771617805685259587232730797117572716292874477693751268156918559370301500325477080025892773056586200829130459240543742881588401072711286209833295429575187851369973889481216383161287010101292601180170 :=
  replay_one_prime 104218871 851 3 3 3 881 24 31296997116461045498441376703557460805396606554525925648123110606274771617805685259587232730797117572716292874477693751268156918559370301500325477080025892773056586200829130459240543742881588401072711286209833295429575187851369973889481216383161287010101292601180170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime104218871.2 (lucasChecks_of_half (104218871) (runP 104218871 851) 3 881 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 104218871 851) (runQ 104218871 851 3) 3 881 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain270 : intervalExcluded (runQ 116063459 497 3) 31296997116461045498441376703557460805396606554525925648123110606274771617805685259587232730797117572716292874477693751268156918559370301500325477080025892773056586200829130459240543742881588401072711286209833295429575187851369973889481216383161287010101292601180170 :=
  intervalExcluded_join _ 12572261705756442698061031408335183444526717821945377100012790513478980692561786931919723339511026022450396630008872469174706846444559381452144550064923001094004136425440791113129660497769513337861695696486340074740915843141487915617345346969321336465482464960184330 _ _ midreplayChain269 rw270 (by decide +kernel)
private theorem smallPrime13933 : IsPrimeNat 13933 :=
  primeNatOfCompact 13933 2 14 [2,2,3,3,3,3,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime55733 : IsPrimeNat 55733 :=
  primeNatOfCompact 55733 2 16 [2,2,13933]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13933 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime129412027 : IsPrimeNat 129412027 :=
  primeNatOfCompact 129412027 3 27 [2,3,3,3,43,55733]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime55733 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw271 : intervalExcluded (runQ 129412027 854 1) 77725037644178259511034693513000138214881015035034990202012464500852578109818576360651709055900256506185628451335169705241692886595212311612131379712762230867880036926316863543412586888385562648486348349219627875140408320269590390169834754601602061490494898008227835 :=
  replay_one_prime 129412027 854 1 3 2 882 6 77725037644178259511034693513000138214881015035034990202012464500852578109818576360651709055900256506185628451335169705241692886595212311612131379712762230867880036926316863543412586888385562648486348349219627875140408320269590390169834754601602061490494898008227835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime129412027.2 (lucasChecks_of_half (129412027) (runP 129412027 854) 3 882 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 129412027 854) (runQ 129412027 854 1) 2 882 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain271 : intervalExcluded (runQ 116063459 497 3) 77725037644178259511034693513000138214881015035034990202012464500852578109818576360651709055900256506185628451335169705241692886595212311612131379712762230867880036926316863543412586888385562648486348349219627875140408320269590390169834754601602061490494898008227835 :=
  intervalExcluded_join _ 31296997116461045498441376703557460805396606554525925648123110606274771617805685259587232730797117572716292874477693751268156918559370301500325477080025892773056586200829130459240543742881588401072711286209833295429575187851369973889481216383161287010101292601180170 _ _ midreplayChain270 rw271 (by decide +kernel)
private theorem smallPrime7841 : IsPrimeNat 7841 :=
  primeNatOfCompact 7841 12 13 [2,2,2,2,2,5,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime15683 : IsPrimeNat 15683 :=
  primeNatOfCompact 15683 2 14 [2,7841]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7841 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime94099 : IsPrimeNat 94099 :=
  primeNatOfCompact 94099 2 17 [2,3,15683]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime15683 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77913973 : IsPrimeNat 77913973 :=
  primeNatOfCompact 77913973 2 27 [2,2,3,3,23,94099]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime94099 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw272 : intervalExcluded (runQ 77913973 856 1) 187180948318891211517141302869328147309538938097378237670440436105150759993236041143602689162276024812315825580735559496788323021645319997227620607206559069235806707959718615505995671412575177167543286719392554057861628118210688976558630690005059538267328406502768635 :=
  replay_one_prime 77913973 856 1 3 2 884 6 187180948318891211517141302869328147309538938097378237670440436105150759993236041143602689162276024812315825580735559496788323021645319997227620607206559069235806707959718615505995671412575177167543286719392554057861628118210688976558630690005059538267328406502768635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77913973.2 (lucasChecks_of_half (77913973) (runP 77913973 856) 3 884 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77913973 856) (runQ 77913973 856 1) 2 884 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain272 : intervalExcluded (runQ 116063459 497 3) 187180948318891211517141302869328147309538938097378237670440436105150759993236041143602689162276024812315825580735559496788323021645319997227620607206559069235806707959718615505995671412575177167543286719392554057861628118210688976558630690005059538267328406502768635 :=
  intervalExcluded_join _ 77725037644178259511034693513000138214881015035034990202012464500852578109818576360651709055900256506185628451335169705241692886595212311612131379712762230867880036926316863543412586888385562648486348349219627875140408320269590390169834754601602061490494898008227835 _ _ midreplayChain271 rw272 (by decide +kernel)
private theorem smallPrime283 : IsPrimeNat 283 :=
  primeNatOfCompact 283 3 9 [2,3,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1699 : IsPrimeNat 1699 :=
  primeNatOfCompact 1699 3 11 [2,3,283]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime283 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1213087 : IsPrimeNat 1213087 :=
  primeNatOfCompact 1213087 6 21 [2,3,7,17,1699]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime1699 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4852349 : IsPrimeNat 4852349 :=
  primeNatOfCompact 4852349 2 23 [2,2,1213087]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1213087 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97046981 : IsPrimeNat 97046981 :=
  primeNatOfCompact 97046981 3 27 [2,2,5,4852349]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime4852349 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw273 : intervalExcluded (runQ 97046981 855 3) 466292379547001597394372205711418007004058859745130491061384259388961715691205689469292714586132253754184566897466717773696021002637767130932187214808912415941233496257195387645208833328482078038818715172808387660959615667835562360681950539447857521374200563142492170 :=
  replay_one_prime 97046981 855 3 3 3 885 24 466292379547001597394372205711418007004058859745130491061384259388961715691205689469292714586132253754184566897466717773696021002637767130932187214808912415941233496257195387645208833328482078038818715172808387660959615667835562360681950539447857521374200563142492170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime97046981.2 (lucasChecks_of_half (97046981) (runP 97046981 855) 3 885 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 97046981 855) (runQ 97046981 855 3) 3 885 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain273 : intervalExcluded (runQ 116063459 497 3) 466292379547001597394372205711418007004058859745130491061384259388961715691205689469292714586132253754184566897466717773696021002637767130932187214808912415941233496257195387645208833328482078038818715172808387660959615667835562360681950539447857521374200563142492170 :=
  intervalExcluded_join _ 187180948318891211517141302869328147309538938097378237670440436105150759993236041143602689162276024812315825580735559496788323021645319997227620607206559069235806707959718615505995671412575177167543286719392554057861628118210688976558630690005059538267328406502768635 _ _ midreplayChain272 rw273 (by decide +kernel)
private theorem smallPrime1181 : IsPrimeNat 1181 :=
  primeNatOfCompact 1181 7 11 [2,2,5,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19970711 : IsPrimeNat 19970711 :=
  primeNatOfCompact 19970711 19 25 [2,5,19,89,1181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime89 (PrimeFactors.cons smallPrime1181 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime119824267 : IsPrimeNat 119824267 :=
  primeNatOfCompact 119824267 5 27 [2,3,19970711]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19970711 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw274 : intervalExcluded (runQ 119824267 858 1) 1151465857282160244750112514567431545755394882274927602555311244285284989416849970570184322039312189858913053899150425176626516541667082111099207912943721048001635800805914422013148549474414566768197561786358781896086607042420242550389163440737926967951747312768778235 :=
  replay_one_prime 119824267 858 1 3 2 886 6 1151465857282160244750112514567431545755394882274927602555311244285284989416849970570184322039312189858913053899150425176626516541667082111099207912943721048001635800805914422013148549474414566768197561786358781896086607042420242550389163440737926967951747312768778235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime119824267.2 (lucasChecks_of_half (119824267) (runP 119824267 858) 3 886 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 119824267 858) (runQ 119824267 858 1) 2 886 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain274 : intervalExcluded (runQ 116063459 497 3) 1151465857282160244750112514567431545755394882274927602555311244285284989416849970570184322039312189858913053899150425176626516541667082111099207912943721048001635800805914422013148549474414566768197561786358781896086607042420242550389163440737926967951747312768778235 :=
  intervalExcluded_join _ 466292379547001597394372205711418007004058859745130491061384259388961715691205689469292714586132253754184566897466717773696021002637767130932187214808912415941233496257195387645208833328482078038818715172808387660959615667835562360681950539447857521374200563142492170 _ _ midreplayChain273 rw274 (by decide +kernel)
private theorem smallPrime22807 : IsPrimeNat 22807 :=
  primeNatOfCompact 22807 3 15 [2,3,3,7,181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime181 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime541 : IsPrimeNat 541 :=
  primeNatOfCompact 541 2 10 [2,2,3,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74031523 : IsPrimeNat 74031523 :=
  primeNatOfCompact 74031523 5 27 [2,3,541,22807]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime541 (PrimeFactors.cons smallPrime22807 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw275 : intervalExcluded (runQ 74031523 860 1) 2845659672496856205226061057391209195730479823464093300296454411975320299871086553237698462241967974240826810306636614165082437658952908016561605701752386516855294589867559033573662107787624018137656655606522216345112105188271960371256483871126004127368959213426442235 :=
  replay_one_prime 74031523 860 1 3 2 888 6 2845659672496856205226061057391209195730479823464093300296454411975320299871086553237698462241967974240826810306636614165082437658952908016561605701752386516855294589867559033573662107787624018137656655606522216345112105188271960371256483871126004127368959213426442235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime74031523.2 (lucasChecks_of_half (74031523) (runP 74031523 860) 3 888 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74031523 860) (runQ 74031523 860 1) 2 888 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain275 : intervalExcluded (runQ 116063459 497 3) 2845659672496856205226061057391209195730479823464093300296454411975320299871086553237698462241967974240826810306636614165082437658952908016561605701752386516855294589867559033573662107787624018137656655606522216345112105188271960371256483871126004127368959213426442235 :=
  intervalExcluded_join _ 1151465857282160244750112514567431545755394882274927602555311244285284989416849970570184322039312189858913053899150425176626516541667082111099207912943721048001635800805914422013148549474414566768197561786358781896086607042420242550389163440737926967951747312768778235 _ _ midreplayChain274 rw275 (by decide +kernel)
private theorem smallPrime313 : IsPrimeNat 313 :=
  primeNatOfCompact 313 10 9 [2,2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1879 : IsPrimeNat 1879 :=
  primeNatOfCompact 1879 6 11 [2,3,313]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime313 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime326947 : IsPrimeNat 326947 :=
  primeNatOfCompact 326947 2 19 [2,3,29,1879]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime1879 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime91545161 : IsPrimeNat 91545161 :=
  primeNatOfCompact 91545161 3 27 [2,2,2,5,7,326947]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime326947 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw276 : intervalExcluded (runQ 91545161 859 3) 7037714808864109773920733763499867098717590560612186754408936497860270276440669679619590616699682894777683909667440131205658225719908722012765369162686014329861811891452095627034589117314725364974017857236859194302678852966709652156481897266280292494500103087047311370 :=
  replay_one_prime 91545161 859 3 3 3 889 24 7037714808864109773920733763499867098717590560612186754408936497860270276440669679619590616699682894777683909667440131205658225719908722012765369162686014329861811891452095627034589117314725364974017857236859194302678852966709652156481897266280292494500103087047311370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91545161.2 (lucasChecks_of_half (91545161) (runP 91545161 859) 3 889 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91545161 859) (runQ 91545161 859 3) 3 889 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain276 : intervalExcluded (runQ 116063459 497 3) 7037714808864109773920733763499867098717590560612186754408936497860270276440669679619590616699682894777683909667440131205658225719908722012765369162686014329861811891452095627034589117314725364974017857236859194302678852966709652156481897266280292494500103087047311370 :=
  intervalExcluded_join _ 2845659672496856205226061057391209195730479823464093300296454411975320299871086553237698462241967974240826810306636614165082437658952908016561605701752386516855294589867559033573662107787624018137656655606522216345112105188271960371256483871126004127368959213426442235 _ _ midreplayChain275 rw276 (by decide +kernel)
private theorem smallPrime14593 : IsPrimeNat 14593 :=
  primeNatOfCompact 14593 5 14 [2,2,2,2,2,2,2,2,3,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime110673313 : IsPrimeNat 110673313 :=
  primeNatOfCompact 110673313 5 27 [2,2,2,2,2,3,79,14593]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime79 (PrimeFactors.cons smallPrime14593 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw277 : intervalExcluded (runQ 110673313 862 1) 17016458441667993690578327892120671826111569102390415071423695656066704007852796531367696720831962532994544119042803967534338165315457980848354654090400194602340183862035040909190827534990436465053761065132961702868995848570644513110538873703764269025106869110974709755 :=
  replay_one_prime 110673313 862 1 3 2 890 6 17016458441667993690578327892120671826111569102390415071423695656066704007852796531367696720831962532994544119042803967534338165315457980848354654090400194602340183862035040909190827534990436465053761065132961702868995848570644513110538873703764269025106869110974709755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime110673313.2 (lucasChecks_of_half (110673313) (runP 110673313 862) 3 890 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 110673313 862) (runQ 110673313 862 1) 2 890 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain277 : intervalExcluded (runQ 116063459 497 3) 17016458441667993690578327892120671826111569102390415071423695656066704007852796531367696720831962532994544119042803967534338165315457980848354654090400194602340183862035040909190827534990436465053761065132961702868995848570644513110538873703764269025106869110974709755 :=
  intervalExcluded_join _ 7037714808864109773920733763499867098717590560612186754408936497860270276440669679619590616699682894777683909667440131205658225719908722012765369162686014329861811891452095627034589117314725364974017857236859194302678852966709652156481897266280292494500103087047311370 _ _ midreplayChain276 rw277 (by decide +kernel)
private theorem smallPrime1721 : IsPrimeNat 1721 :=
  primeNatOfCompact 1721 3 11 [2,2,2,5,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime149 : IsPrimeNat 149 :=
  primeNatOfCompact 149 2 8 [2,2,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime64620109 : IsPrimeNat 64620109 :=
  primeNatOfCompact 64620109 2 26 [2,2,3,3,7,149,1721]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime149 (PrimeFactors.cons smallPrime1721 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw278 : intervalExcluded (runQ 64620109 862 3) 39742386650865178097505179823308553329620073506157741296518050326291648078093932827755955265533760232370509677535539865792267137988176575407680809843614473846081912673735367635425186092017804448642419546574812836125006014961621059901042307009440686923602968986748190730 :=
  replay_one_prime 64620109 862 3 3 3 891 24 39742386650865178097505179823308553329620073506157741296518050326291648078093932827755955265533760232370509677535539865792267137988176575407680809843614473846081912673735367635425186092017804448642419546574812836125006014961621059901042307009440686923602968986748190730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime64620109.2 (lucasChecks_of_half (64620109) (runP 64620109 862) 3 891 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 64620109 862) (runQ 64620109 862 3) 3 891 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain278 : intervalExcluded (runQ 116063459 497 3) 39742386650865178097505179823308553329620073506157741296518050326291648078093932827755955265533760232370509677535539865792267137988176575407680809843614473846081912673735367635425186092017804448642419546574812836125006014961621059901042307009440686923602968986748190730 :=
  intervalExcluded_join _ 17016458441667993690578327892120671826111569102390415071423695656066704007852796531367696720831962532994544119042803967534338165315457980848354654090400194602340183862035040909190827534990436465053761065132961702868995848570644513110538873703764269025106869110974709755 _ _ midreplayChain277 rw278 (by decide +kernel)
private theorem smallPrime4909 : IsPrimeNat 4909 :=
  primeNatOfCompact 4909 6 13 [2,2,3,409]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime409 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime821 : IsPrimeNat 821 :=
  primeNatOfCompact 821 2 10 [2,2,5,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime41 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80605781 : IsPrimeNat 80605781 :=
  primeNatOfCompact 80605781 2 27 [2,2,5,821,4909]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime821 (PrimeFactors.cons smallPrime4909 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw279 : intervalExcluded (runQ 80605781 863 3) 99147654325280138609902350093628840679119760019013680289576423560289665469673238927616394196407533927154669885369903852648124639287493050395241675502498224732722328309295717702227038707639227086048295501368735344741715723991711328105970785983593464463314497011932200970 :=
  replay_one_prime 80605781 863 3 3 3 893 24 99147654325280138609902350093628840679119760019013680289576423560289665469673238927616394196407533927154669885369903852648124639287493050395241675502498224732722328309295717702227038707639227086048295501368735344741715723991711328105970785983593464463314497011932200970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80605781.2 (lucasChecks_of_half (80605781) (runP 80605781 863) 3 893 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80605781 863) (runQ 80605781 863 3) 3 893 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain279 : intervalExcluded (runQ 116063459 497 3) 99147654325280138609902350093628840679119760019013680289576423560289665469673238927616394196407533927154669885369903852648124639287493050395241675502498224732722328309295717702227038707639227086048295501368735344741715723991711328105970785983593464463314497011932200970 :=
  intervalExcluded_join _ 39742386650865178097505179823308553329620073506157741296518050326291648078093932827755955265533760232370509677535539865792267137988176575407680809843614473846081912673735367635425186092017804448642419546574812836125006014961621059901042307009440686923602968986748190730 _ _ midreplayChain278 rw279 (by decide +kernel)
private theorem smallPrime3307 : IsPrimeNat 3307 :=
  primeNatOfCompact 3307 2 12 [2,3,19,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime461 : IsPrimeNat 461 :=
  primeNatOfCompact 461 2 9 [2,2,5,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime100618783 : IsPrimeNat 100618783 :=
  primeNatOfCompact 100618783 6 27 [2,3,11,461,3307]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime461 (PrimeFactors.cons smallPrime3307 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw280 : intervalExcluded (runQ 100618783 866 1) 247528556680429004986619662310842692606226934625575140102873448348050204166761803562575410686506195772273791048130139213723780641426240578246537587172371292631406200292452540154896359715354704706820364970400745441248113097000074868608654148992679132060080227635230146555 :=
  replay_one_prime 100618783 866 1 3 2 894 6 247528556680429004986619662310842692606226934625575140102873448348050204166761803562575410686506195772273791048130139213723780641426240578246537587172371292631406200292452540154896359715354704706820364970400745441248113097000074868608654148992679132060080227635230146555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime100618783.2 (lucasChecks_of_half (100618783) (runP 100618783 866) 3 894 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100618783 866) (runQ 100618783 866 1) 2 894 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain280 : intervalExcluded (runQ 116063459 497 3) 247528556680429004986619662310842692606226934625575140102873448348050204166761803562575410686506195772273791048130139213723780641426240578246537587172371292631406200292452540154896359715354704706820364970400745441248113097000074868608654148992679132060080227635230146555 :=
  intervalExcluded_join _ 99147654325280138609902350093628840679119760019013680289576423560289665469673238927616394196407533927154669885369903852648124639287493050395241675502498224732722328309295717702227038707639227086048295501368735344741715723991711328105970785983593464463314497011932200970 _ _ midreplayChain279 rw280 (by decide +kernel)
private theorem smallPrime439 : IsPrimeNat 439 :=
  primeNatOfCompact 439 15 9 [2,3,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime73 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3671797 : IsPrimeNat 3671797 :=
  primeNatOfCompact 3671797 2 22 [2,2,3,17,41,439]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime439 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime124841099 : IsPrimeNat 124841099 :=
  primeNatOfCompact 124841099 2 27 [2,17,3671797]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime3671797 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw281 : intervalExcluded (runQ 124841099 867 1) 614233965637778560172131657324745845138686377513787937536904900741849004382271704239834217443869857788278234359978861490786917144696071333454574685670907679496687054144232623411453739764755622425286681483434987109805420141203316873339344302567360724304259367679935119355 :=
  replay_one_prime 124841099 867 1 3 2 895 6 614233965637778560172131657324745845138686377513787937536904900741849004382271704239834217443869857788278234359978861490786917144696071333454574685670907679496687054144232623411453739764755622425286681483434987109805420141203316873339344302567360724304259367679935119355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime124841099.2 (lucasChecks_of_half (124841099) (runP 124841099 867) 3 895 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 124841099 867) (runQ 124841099 867 1) 2 895 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain281 : intervalExcluded (runQ 116063459 497 3) 614233965637778560172131657324745845138686377513787937536904900741849004382271704239834217443869857788278234359978861490786917144696071333454574685670907679496687054144232623411453739764755622425286681483434987109805420141203316873339344302567360724304259367679935119355 :=
  intervalExcluded_join _ 247528556680429004986619662310842692606226934625575140102873448348050204166761803562575410686506195772273791048130139213723780641426240578246537587172371292631406200292452540154896359715354704706820364970400745441248113097000074868608654148992679132060080227635230146555 _ _ midreplayChain280 rw281 (by decide +kernel)
private theorem smallPrime2243 : IsPrimeNat 2243 :=
  primeNatOfCompact 2243 2 12 [2,19,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime59 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7738351 : IsPrimeNat 7738351 :=
  primeNatOfCompact 7738351 6 23 [2,3,5,5,23,2243]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime2243 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77383511 : IsPrimeNat 77383511 :=
  primeNatOfCompact 77383511 7 27 [2,5,7738351]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7738351 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw282 : intervalExcluded (runQ 77383511 869 1) 1522946568629763800033330754258666072124015307487428046946443279628955544230015810098946911825699164110295582055265379807006851214043767035058438509546803230122681221123432141535988496771471200209764849786427709765563212075101274925640978427160712093704545876377243484155 :=
  replay_one_prime 77383511 869 1 3 2 897 6 1522946568629763800033330754258666072124015307487428046946443279628955544230015810098946911825699164110295582055265379807006851214043767035058438509546803230122681221123432141535988496771471200209764849786427709765563212075101274925640978427160712093704545876377243484155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77383511.2 (lucasChecks_of_half (77383511) (runP 77383511 869) 3 897 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77383511 869) (runQ 77383511 869 1) 2 897 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain282 : intervalExcluded (runQ 116063459 497 3) 1522946568629763800033330754258666072124015307487428046946443279628955544230015810098946911825699164110295582055265379807006851214043767035058438509546803230122681221123432141535988496771471200209764849786427709765563212075101274925640978427160712093704545876377243484155 :=
  intervalExcluded_join _ 614233965637778560172131657324745845138686377513787937536904900741849004382271704239834217443869857788278234359978861490786917144696071333454574685670907679496687054144232623411453739764755622425286681483434987109805420141203316873339344302567360724304259367679935119355 _ _ midreplayChain281 rw282 (by decide +kernel)
private theorem smallPrime49927 : IsPrimeNat 49927 :=
  primeNatOfCompact 49927 3 16 [2,3,53,157]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime157 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime96159403 : IsPrimeNat 96159403 :=
  primeNatOfCompact 96159403 2 27 [2,3,3,107,49927]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime107 (PrimeFactors.cons smallPrime49927 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw283 : intervalExcluded (runQ 96159403 868 3) 3784931206864899553141662580573606619420518511517331153398453547616427655930432388359223090041827429578506700838937947098575923484585077923442877054007807920916605683154909423562137336064064036687724410070966308926299000103630081126417380516416554425541875189885026959370 :=
  replay_one_prime 96159403 868 3 3 3 898 24 3784931206864899553141662580573606619420518511517331153398453547616427655930432388359223090041827429578506700838937947098575923484585077923442877054007807920916605683154909423562137336064064036687724410070966308926299000103630081126417380516416554425541875189885026959370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime96159403.2 (lucasChecks_of_half (96159403) (runP 96159403 868) 3 898 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 96159403 868) (runQ 96159403 868 3) 3 898 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain283 : intervalExcluded (runQ 116063459 497 3) 3784931206864899553141662580573606619420518511517331153398453547616427655930432388359223090041827429578506700838937947098575923484585077923442877054007807920916605683154909423562137336064064036687724410070966308926299000103630081126417380516416554425541875189885026959370 :=
  intervalExcluded_join _ 1522946568629763800033330754258666072124015307487428046946443279628955544230015810098946911825699164110295582055265379807006851214043767035058438509546803230122681221123432141535988496771471200209764849786427709765563212075101274925640978427160712093704545876377243484155 _ _ midreplayChain282 rw283 (by decide +kernel)
private theorem smallPrime499969 : IsPrimeNat 499969 :=
  primeNatOfCompact 499969 11 19 [2,2,2,2,2,2,2,2,3,3,7,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime31 PrimeFactors.nil)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11999257 : IsPrimeNat 11999257 :=
  primeNatOfCompact 11999257 10 24 [2,2,2,3,499969]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime499969 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime119992571 : IsPrimeNat 119992571 :=
  primeNatOfCompact 119992571 2 27 [2,5,11999257]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11999257 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw284 : intervalExcluded (runQ 119992571 871 1) 9446057533652785823518875637310720679222323090962985203946738908155785373804701749674832114685307911353119889365203758218426449623749065253020591014844439633323185097456750495951994153071396761288095270389179513987766054187417113379903107494336878786200402516962747351035 :=
  replay_one_prime 119992571 871 1 3 2 899 6 9446057533652785823518875637310720679222323090962985203946738908155785373804701749674832114685307911353119889365203758218426449623749065253020591014844439633323185097456750495951994153071396761288095270389179513987766054187417113379903107494336878786200402516962747351035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime119992571.2 (lucasChecks_of_half (119992571) (runP 119992571 871) 3 899 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 119992571 871) (runQ 119992571 871 1) 2 899 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain284 : intervalExcluded (runQ 116063459 497 3) 9446057533652785823518875637310720679222323090962985203946738908155785373804701749674832114685307911353119889365203758218426449623749065253020591014844439633323185097456750495951994153071396761288095270389179513987766054187417113379903107494336878786200402516962747351035 :=
  intervalExcluded_join _ 3784931206864899553141662580573606619420518511517331153398453547616427655930432388359223090041827429578506700838937947098575923484585077923442877054007807920916605683154909423562137336064064036687724410070966308926299000103630081126417380516416554425541875189885026959370 _ _ midreplayChain283 rw284 (by decide +kernel)
private theorem smallPrime8171 : IsPrimeNat 8171 :=
  primeNatOfCompact 8171 2 13 [2,5,19,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime43 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1117 : IsPrimeNat 1117 :=
  primeNatOfCompact 1117 2 11 [2,2,3,3,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73016057 : IsPrimeNat 73016057 :=
  primeNatOfCompact 73016057 3 27 [2,2,2,1117,8171]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1117 (PrimeFactors.cons smallPrime8171 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw285 : intervalExcluded (runQ 73016057 871 3) 22991885899418597436297824274797509183303551633448024462832176938087961786683957620084905861423470275269303096096621229215626827298676358962631808121306758245884565053529943924518762893890416965624545462374224603506929558671212624765660465806124904804491584853248804126730 :=
  replay_one_prime 73016057 871 3 3 3 901 24 22991885899418597436297824274797509183303551633448024462832176938087961786683957620084905861423470275269303096096621229215626827298676358962631808121306758245884565053529943924518762893890416965624545462374224603506929558671212624765660465806124904804491584853248804126730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73016057.2 (lucasChecks_of_half (73016057) (runP 73016057 871) 3 901 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73016057 871) (runQ 73016057 871 3) 3 901 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain285 : intervalExcluded (runQ 116063459 497 3) 22991885899418597436297824274797509183303551633448024462832176938087961786683957620084905861423470275269303096096621229215626827298676358962631808121306758245884565053529943924518762893890416965624545462374224603506929558671212624765660465806124904804491584853248804126730 :=
  intervalExcluded_join _ 9446057533652785823518875637310720679222323090962985203946738908155785373804701749674832114685307911353119889365203758218426449623749065253020591014844439633323185097456750495951994153071396761288095270389179513987766054187417113379903107494336878786200402516962747351035 _ _ midreplayChain284 rw285 (by decide +kernel)
private theorem smallPrime1327 : IsPrimeNat 1327 :=
  primeNatOfCompact 1327 3 11 [2,3,13,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7963 : IsPrimeNat 7963 :=
  primeNatOfCompact 7963 5 13 [2,3,1327]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1327 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47779 : IsPrimeNat 47779 :=
  primeNatOfCompact 47779 3 16 [2,3,7963]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7963 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87435571 : IsPrimeNat 87435571 :=
  primeNatOfCompact 87435571 11 27 [2,3,5,61,47779]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime47779 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw286 : intervalExcluded (runQ 87435571 872 3) 55064837915926181411352749204865475680777714507331194773492073606624706865365025970984021020877859682828359109538767571280662656647650940397909457254009037310461049561798063476319432966393159762583989001710934456235482242466077759000167977295309341311086274799494045368330 :=
  replay_one_prime 87435571 872 3 3 3 902 24 55064837915926181411352749204865475680777714507331194773492073606624706865365025970984021020877859682828359109538767571280662656647650940397909457254009037310461049561798063476319432966393159762583989001710934456235482242466077759000167977295309341311086274799494045368330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87435571.2 (lucasChecks_of_half (87435571) (runP 87435571 872) 3 902 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 87435571 872) (runQ 87435571 872 3) 3 902 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain286 : intervalExcluded (runQ 116063459 497 3) 55064837915926181411352749204865475680777714507331194773492073606624706865365025970984021020877859682828359109538767571280662656647650940397909457254009037310461049561798063476319432966393159762583989001710934456235482242466077759000167977295309341311086274799494045368330 :=
  intervalExcluded_join _ 22991885899418597436297824274797509183303551633448024462832176938087961786683957620084905861423470275269303096096621229215626827298676358962631808121306758245884565053529943924518762893890416965624545462374224603506929558671212624765660465806124904804491584853248804126730 _ _ midreplayChain285 rw286 (by decide +kernel)
private theorem smallPrime2437 : IsPrimeNat 2437 :=
  primeNatOfCompact 2437 2 12 [2,2,3,7,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime29 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime9749 : IsPrimeNat 9749 :=
  primeNatOfCompact 9749 2 14 [2,2,2437]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2437 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime233 : IsPrimeNat 233 :=
  primeNatOfCompact 233 3 8 [2,2,2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1399 : IsPrimeNat 1399 :=
  primeNatOfCompact 1399 13 11 [2,3,233]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime233 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109110809 : IsPrimeNat 109110809 :=
  primeNatOfCompact 109110809 3 27 [2,2,2,1399,9749]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1399 (PrimeFactors.cons smallPrime9749 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw287 : intervalExcluded (runQ 109110809 873 3) 137430772024364766556472999990289507864012969711513477567894922452244739740255875128900960906654092993385624955415331972050557513324054853062643870415985378633956408443352699109943839067155573874202456353233684324331308180754212706895123018950372821050365053650055263682570 :=
  replay_one_prime 109110809 873 3 3 3 903 24 137430772024364766556472999990289507864012969711513477567894922452244739740255875128900960906654092993385624955415331972050557513324054853062643870415985378633956408443352699109943839067155573874202456353233684324331308180754212706895123018950372821050365053650055263682570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime109110809.2 (lucasChecks_of_half (109110809) (runP 109110809 873) 3 903 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 109110809 873) (runQ 109110809 873 3) 3 903 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain287 : intervalExcluded (runQ 116063459 497 3) 137430772024364766556472999990289507864012969711513477567894922452244739740255875128900960906654092993385624955415331972050557513324054853062643870415985378633956408443352699109943839067155573874202456353233684324331308180754212706895123018950372821050365053650055263682570 :=
  intervalExcluded_join _ 55064837915926181411352749204865475680777714507331194773492073606624706865365025970984021020877859682828359109538767571280662656647650940397909457254009037310461049561798063476319432966393159762583989001710934456235482242466077759000167977295309341311086274799494045368330 _ _ midreplayChain286 rw287 (by decide +kernel)
#print axioms midreplayChain287
end Erdos287
