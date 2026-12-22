module

public import CompactPrime
public import MidReplay384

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
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5783 : IsPrimeNat 5783 :=
  primeNatOfCompact 5783 7 13 [2,7,7,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2,2,2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime227 : IsPrimeNat 227 :=
  primeNatOfCompact 227 2 8 [2,113]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime113 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime115521209 : IsPrimeNat 115521209 :=
  primeNatOfCompact 115521209 3 27 [2,2,2,11,227,5783]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime227 (PrimeFactors.cons smallPrime5783 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw384 : intervalExcluded (runQ 115521209 1001 1) 12378196975606368911315308831329572269824245258664059432203344435876249318037343091818637099762917370719221287739529684300013067466182652032417255067834671719274592262401349259311039124560026347164517975689261518232916410057768979135447826677934531150603283336788908742376135556121776371903176849570270113955835 :=
  replay_one_prime 115521209 1001 1 3 2 1029 6 12378196975606368911315308831329572269824245258664059432203344435876249318037343091818637099762917370719221287739529684300013067466182652032417255067834671719274592262401349259311039124560026347164517975689261518232916410057768979135447826677934531150603283336788908742376135556121776371903176849570270113955835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime115521209.2 (lucasChecks_of_half (115521209) (runP 115521209 1001) 3 1029 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 115521209 1001) (runQ 115521209 1001 1) 2 1029 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain384 : intervalExcluded (runQ 116063459 497 3) 12378196975606368911315308831329572269824245258664059432203344435876249318037343091818637099762917370719221287739529684300013067466182652032417255067834671719274592262401349259311039124560026347164517975689261518232916410057768979135447826677934531150603283336788908742376135556121776371903176849570270113955835 :=
  intervalExcluded_join _ 5099062853893502260969638528451507457045024791589220409265054919102617216009154602896539275177012156427474982500663450884323807593122220447407926282746170061493348249961513946285759938517146915947888074171132565080064898710776804298771508168944155277441453547644091461821609852090908460545563119145765421711355 _ _ midreplayChain383 rw384 (by decide +kernel)
private theorem smallPrime1063 : IsPrimeNat 1063 :=
  primeNatOfCompact 1063 3 11 [2,3,3,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4253 : IsPrimeNat 4253 :=
  primeNatOfCompact 4253 2 13 [2,2,1063]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1063 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime521 : IsPrimeNat 521 :=
  primeNatOfCompact 521 3 10 [2,2,2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime35453009 : IsPrimeNat 35453009 :=
  primeNatOfCompact 35453009 3 26 [2,2,2,2,521,4253]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime521 (PrimeFactors.cons smallPrime4253 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime70906019 : IsPrimeNat 70906019 :=
  primeNatOfCompact 70906019 2 27 [2,35453009]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime35453009 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw385 : intervalExcluded (runQ 70906019 1003 1) 30390563863925202879299249819489768207880548098193595349818042587618196267093876830115620647629971205846612920876323544918603760873223859091743629648742042572828229495938985756506217557878799374841996596834934970522755432622522443725071027327435007939391225371983001399377264927653111446917690200281394718965755 :=
  replay_one_prime 70906019 1003 1 3 2 1031 6 30390563863925202879299249819489768207880548098193595349818042587618196267093876830115620647629971205846612920876323544918603760873223859091743629648742042572828229495938985756506217557878799374841996596834934970522755432622522443725071027327435007939391225371983001399377264927653111446917690200281394718965755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime70906019.2 (lucasChecks_of_half (70906019) (runP 70906019 1003) 3 1031 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 70906019 1003) (runQ 70906019 1003 1) 2 1031 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain385 : intervalExcluded (runQ 116063459 497 3) 30390563863925202879299249819489768207880548098193595349818042587618196267093876830115620647629971205846612920876323544918603760873223859091743629648742042572828229495938985756506217557878799374841996596834934970522755432622522443725071027327435007939391225371983001399377264927653111446917690200281394718965755 :=
  intervalExcluded_join _ 12378196975606368911315308831329572269824245258664059432203344435876249318037343091818637099762917370719221287739529684300013067466182652032417255067834671719274592262401349259311039124560026347164517975689261518232916410057768979135447826677934531150603283336788908742376135556121776371903176849570270113955835 _ _ midreplayChain384 rw385 (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1481 : IsPrimeNat 1481 :=
  primeNatOfCompact 1481 3 11 [2,2,2,5,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87953629 : IsPrimeNat 87953629 :=
  primeNatOfCompact 87953629 2 27 [2,2,3,7,7,101,1481]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime101 (PrimeFactors.cons smallPrime1481 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw386 : intervalExcluded (runQ 87953629 1002 3) 75394456405414151873217363919464158388356864422050688124911408021865416760322131493172260187005738306072877219333453650916030425621504638033718862858140658810720697147379676184162368367598185061843195633286997670437099772266606479756486544145316639759828296726763912648580899471496590575698565658085683437240330 :=
  replay_one_prime 87953629 1002 3 3 3 1032 24 75394456405414151873217363919464158388356864422050688124911408021865416760322131493172260187005738306072877219333453650916030425621504638033718862858140658810720697147379676184162368367598185061843195633286997670437099772266606479756486544145316639759828296726763912648580899471496590575698565658085683437240330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87953629.2 (lucasChecks_of_half (87953629) (runP 87953629 1002) 3 1032 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 87953629 1002) (runQ 87953629 1002 3) 3 1032 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain386 : intervalExcluded (runQ 116063459 497 3) 75394456405414151873217363919464158388356864422050688124911408021865416760322131493172260187005738306072877219333453650916030425621504638033718862858140658810720697147379676184162368367598185061843195633286997670437099772266606479756486544145316639759828296726763912648580899471496590575698565658085683437240330 :=
  intervalExcluded_join _ 30390563863925202879299249819489768207880548098193595349818042587618196267093876830115620647629971205846612920876323544918603760873223859091743629648742042572828229495938985756506217557878799374841996596834934970522755432622522443725071027327435007939391225371983001399377264927653111446917690200281394718965755 _ _ midreplayChain385 rw386 (by decide +kernel)
private theorem smallPrime109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6977 : IsPrimeNat 6977 :=
  primeNatOfCompact 6977 3 13 [2,2,2,2,2,2,109]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime109 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1088413 : IsPrimeNat 1088413 :=
  primeNatOfCompact 1088413 2 21 [2,2,3,13,6977]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime6977 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime108841301 : IsPrimeNat 108841301 :=
  primeNatOfCompact 108841301 2 27 [2,2,5,5,1088413]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1088413 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw387 : intervalExcluded (runQ 108841301 1003 3) 186599025342162055273297817985087078598174144149904490773441722543174845169848897782488120322225882270270125121625520379355821538193229033929322982266498810320969324077527095484438686853287945796296338624628569512108321940423883319509787564394192219820924941081283315155123409455405218932430198418759206735708170 :=
  replay_one_prime 108841301 1003 3 3 3 1033 24 186599025342162055273297817985087078598174144149904490773441722543174845169848897782488120322225882270270125121625520379355821538193229033929322982266498810320969324077527095484438686853287945796296338624628569512108321940423883319509787564394192219820924941081283315155123409455405218932430198418759206735708170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime108841301.2 (lucasChecks_of_half (108841301) (runP 108841301 1003) 3 1033 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 108841301 1003) (runQ 108841301 1003 3) 3 1033 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain387 : intervalExcluded (runQ 116063459 497 3) 186599025342162055273297817985087078598174144149904490773441722543174845169848897782488120322225882270270125121625520379355821538193229033929322982266498810320969324077527095484438686853287945796296338624628569512108321940423883319509787564394192219820924941081283315155123409455405218932430198418759206735708170 :=
  intervalExcluded_join _ 75394456405414151873217363919464158388356864422050688124911408021865416760322131493172260187005738306072877219333453650916030425621504638033718862858140658810720697147379676184162368367598185061843195633286997670437099772266606479756486544145316639759828296726763912648580899471496590575698565658085683437240330 _ _ midreplayChain386 rw387 (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5563 : IsPrimeNat 5563 :=
  primeNatOfCompact 5563 2 13 [2,3,3,3,103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime103 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime122387 : IsPrimeNat 122387 :=
  primeNatOfCompact 122387 2 17 [2,11,5563]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime5563 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime65599433 : IsPrimeNat 65599433 :=
  primeNatOfCompact 65599433 3 26 [2,2,2,67,122387]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime122387 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw388 : intervalExcluded (runQ 65599433 1005 3) 449858285350648714500132514952533131211530030920670512708829471171998866974398859499343104043704702679159374062156429946227371837632248407795175094812634657949564041682266385474978406619385904987364063711499883508205862179955622743539234327039512256960766673323413963474633685435326472152635747283031852968837130 :=
  replay_one_prime 65599433 1005 3 3 3 1034 24 449858285350648714500132514952533131211530030920670512708829471171998866974398859499343104043704702679159374062156429946227371837632248407795175094812634657949564041682266385474978406619385904987364063711499883508205862179955622743539234327039512256960766673323413963474633685435326472152635747283031852968837130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime65599433.2 (lucasChecks_of_half (65599433) (runP 65599433 1005) 3 1034 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 65599433 1005) (runQ 65599433 1005 3) 3 1034 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain388 : intervalExcluded (runQ 116063459 497 3) 449858285350648714500132514952533131211530030920670512708829471171998866974398859499343104043704702679159374062156429946227371837632248407795175094812634657949564041682266385474978406619385904987364063711499883508205862179955622743539234327039512256960766673323413963474633685435326472152635747283031852968837130 :=
  intervalExcluded_join _ 186599025342162055273297817985087078598174144149904490773441722543174845169848897782488120322225882270270125121625520379355821538193229033929322982266498810320969324077527095484438686853287945796296338624628569512108321940423883319509787564394192219820924941081283315155123409455405218932430198418759206735708170 _ _ midreplayChain387 rw388 (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime383 : IsPrimeNat 383 :=
  primeNatOfCompact 383 5 9 [2,191]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime191 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime182309 : IsPrimeNat 182309 :=
  primeNatOfCompact 182309 2 18 [2,2,7,17,383]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime383 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80945197 : IsPrimeNat 80945197 :=
  primeNatOfCompact 80945197 2 27 [2,2,3,37,182309]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime182309 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw389 : intervalExcluded (runQ 80945197 1006 3) 1110188483787366707057055903179475345615994791427229745211584532549946557343552333409639346346459237481244184773912374115004134873830216213055280026554570691998361553463038742385168655178842661589025217576130855766658063361960989334571346061219027500545740376847415372812903067939582101196213529256182079983452170 :=
  replay_one_prime 80945197 1006 3 3 3 1036 24 1110188483787366707057055903179475345615994791427229745211584532549946557343552333409639346346459237481244184773912374115004134873830216213055280026554570691998361553463038742385168655178842661589025217576130855766658063361960989334571346061219027500545740376847415372812903067939582101196213529256182079983452170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80945197.2 (lucasChecks_of_half (80945197) (runP 80945197 1006) 3 1036 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80945197 1006) (runQ 80945197 1006 3) 3 1036 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain389 : intervalExcluded (runQ 116063459 497 3) 1110188483787366707057055903179475345615994791427229745211584532549946557343552333409639346346459237481244184773912374115004134873830216213055280026554570691998361553463038742385168655178842661589025217576130855766658063361960989334571346061219027500545740376847415372812903067939582101196213529256182079983452170 :=
  intervalExcluded_join _ 449858285350648714500132514952533131211530030920670512708829471171998866974398859499343104043704702679159374062156429946227371837632248407795175094812634657949564041682266385474978406619385904987364063711499883508205862179955622743539234327039512256960766673323413963474633685435326472152635747283031852968837130 _ _ midreplayChain388 rw389 (by decide +kernel)
private theorem smallPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime29683 : IsPrimeNat 29683 :=
  primeNatOfCompact 29683 11 15 [2,3,3,17,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime97 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1068589 : IsPrimeNat 1068589 :=
  primeNatOfCompact 1068589 2 21 [2,2,3,3,29683]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29683 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime100447367 : IsPrimeNat 100447367 :=
  primeNatOfCompact 100447367 5 27 [2,47,1068589]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime1068589 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw390 : intervalExcluded (runQ 100447367 1007 3) 2755333588728264472253778917758028976284823172017961733062049974195947109150264871619360065554053816876094334407537195037554125470572946376104660147163437203731887547556205799130527565796044933064765268336414488168274366026390653799329780752655951229086777907771615774914464580295064008442334123507314668884459530 :=
  replay_one_prime 100447367 1007 3 3 3 1037 24 2755333588728264472253778917758028976284823172017961733062049974195947109150264871619360065554053816876094334407537195037554125470572946376104660147163437203731887547556205799130527565796044933064765268336414488168274366026390653799329780752655951229086777907771615774914464580295064008442334123507314668884459530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime100447367.2 (lucasChecks_of_half (100447367) (runP 100447367 1007) 3 1037 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100447367 1007) (runQ 100447367 1007 3) 3 1037 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain390 : intervalExcluded (runQ 116063459 497 3) 2755333588728264472253778917758028976284823172017961733062049974195947109150264871619360065554053816876094334407537195037554125470572946376104660147163437203731887547556205799130527565796044933064765268336414488168274366026390653799329780752655951229086777907771615774914464580295064008442334123507314668884459530 :=
  intervalExcluded_join _ 1110188483787366707057055903179475345615994791427229745211584532549946557343552333409639346346459237481244184773912374115004134873830216213055280026554570691998361553463038742385168655178842661589025217576130855766658063361960989334571346061219027500545740376847415372812903067939582101196213529256182079983452170 _ _ midreplayChain389 rw390 (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1549 : IsPrimeNat 1549 :=
  primeNatOfCompact 1549 2 11 [2,2,3,3,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6197 : IsPrimeNat 6197 :=
  primeNatOfCompact 6197 2 13 [2,2,1549]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1549 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime309851 : IsPrimeNat 309851 :=
  primeNatOfCompact 309851 2 19 [2,5,5,6197]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime6197 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime124560103 : IsPrimeNat 124560103 :=
  primeNatOfCompact 124560103 5 27 [2,3,67,309851]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime309851 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw391 : intervalExcluded (runQ 124560103 1010 1) 6833521790797209481362937948093126589630211643941727836833541892183087568603151835452078431473464018178384875564120600397795011126364112055243283912273636718240228184538045534411983622027536746785513402154312861121238476355620562069722719989628853261191518382560629217882247213337208595685141413104155062813327355 :=
  replay_one_prime 124560103 1010 1 3 2 1038 6 6833521790797209481362937948093126589630211643941727836833541892183087568603151835452078431473464018178384875564120600397795011126364112055243283912273636718240228184538045534411983622027536746785513402154312861121238476355620562069722719989628853261191518382560629217882247213337208595685141413104155062813327355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime124560103.2 (lucasChecks_of_half (124560103) (runP 124560103 1010) 3 1038 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 124560103 1010) (runQ 124560103 1010 1) 2 1038 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain391 : intervalExcluded (runQ 116063459 497 3) 6833521790797209481362937948093126589630211643941727836833541892183087568603151835452078431473464018178384875564120600397795011126364112055243283912273636718240228184538045534411983622027536746785513402154312861121238476355620562069722719989628853261191518382560629217882247213337208595685141413104155062813327355 :=
  intervalExcluded_join _ 2755333588728264472253778917758028976284823172017961733062049974195947109150264871619360065554053816876094334407537195037554125470572946376104660147163437203731887547556205799130527565796044933064765268336414488168274366026390653799329780752655951229086777907771615774914464580295064008442334123507314668884459530 _ _ midreplayChain390 rw391 (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime439 : IsPrimeNat 439 :=
  primeNatOfCompact 439 15 9 [2,3,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime73 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71771233 : IsPrimeNat 71771233 :=
  primeNatOfCompact 71771233 5 27 [2,2,2,2,2,3,13,131,439]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime131 (PrimeFactors.cons smallPrime439 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw392 : intervalExcluded (runQ 71771233 1012 1) 15749835552331994376616999972684148925690766448279343089495233232398122103210537483791540584694491441317998796702616922249977215570795445766610343967135054172592479857074205001737739235129639296126949522854517559621126772352917345288227052341773031800777695999771036034651786738231117412949508527553082266841251835 :=
  replay_one_prime 71771233 1012 1 3 2 1040 6 15749835552331994376616999972684148925690766448279343089495233232398122103210537483791540584694491441317998796702616922249977215570795445766610343967135054172592479857074205001737739235129639296126949522854517559621126772352917345288227052341773031800777695999771036034651786738231117412949508527553082266841251835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime71771233.2 (lucasChecks_of_half (71771233) (runP 71771233 1012) 3 1040 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 71771233 1012) (runQ 71771233 1012 1) 2 1040 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain392 : intervalExcluded (runQ 116063459 497 3) 15749835552331994376616999972684148925690766448279343089495233232398122103210537483791540584694491441317998796702616922249977215570795445766610343967135054172592479857074205001737739235129639296126949522854517559621126772352917345288227052341773031800777695999771036034651786738231117412949508527553082266841251835 :=
  intervalExcluded_join _ 6833521790797209481362937948093126589630211643941727836833541892183087568603151835452078431473464018178384875564120600397795011126364112055243283912273636718240228184538045534411983622027536746785513402154312861121238476355620562069722719989628853261191518382560629217882247213337208595685141413104155062813327355 _ _ midreplayChain391 rw392 (by decide +kernel)
private theorem smallPrime149 : IsPrimeNat 149 :=
  primeNatOfCompact 149 2 8 [2,2,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime26821 : IsPrimeNat 26821 :=
  primeNatOfCompact 26821 2 15 [2,2,3,3,5,149]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime149 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime331 : IsPrimeNat 331 :=
  primeNatOfCompact 331 3 9 [2,3,5,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime88777511 : IsPrimeNat 88777511 :=
  primeNatOfCompact 88777511 7 27 [2,5,331,26821]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime331 (PrimeFactors.cons smallPrime26821 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw393 : intervalExcluded (runQ 88777511 1011 3) 38963555189175716304666351708405698722666509044384128448801682220975354886187245153868704358601771424799529155985193609362500348993186837553568384264935671658111956332941463116790181494077247886710892055084568048286358348196571055242045940879107680655197653220596869195425286293269258636546387206401694785664450570 :=
  replay_one_prime 88777511 1011 3 3 3 1041 24 38963555189175716304666351708405698722666509044384128448801682220975354886187245153868704358601771424799529155985193609362500348993186837553568384264935671658111956332941463116790181494077247886710892055084568048286358348196571055242045940879107680655197653220596869195425286293269258636546387206401694785664450570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime88777511.2 (lucasChecks_of_half (88777511) (runP 88777511 1011) 3 1041 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 88777511 1011) (runQ 88777511 1011 3) 3 1041 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain393 : intervalExcluded (runQ 116063459 497 3) 38963555189175716304666351708405698722666509044384128448801682220975354886187245153868704358601771424799529155985193609362500348993186837553568384264935671658111956332941463116790181494077247886710892055084568048286358348196571055242045940879107680655197653220596869195425286293269258636546387206401694785664450570 :=
  intervalExcluded_join _ 15749835552331994376616999972684148925690766448279343089495233232398122103210537483791540584694491441317998796702616922249977215570795445766610343967135054172592479857074205001737739235129639296126949522854517559621126772352917345288227052341773031800777695999771036034651786738231117412949508527553082266841251835 _ _ midreplayChain392 rw393 (by decide +kernel)
private theorem smallPrime1091 : IsPrimeNat 1091 :=
  primeNatOfCompact 1091 2 11 [2,5,109]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime109 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6547 : IsPrimeNat 6547 :=
  primeNatOfCompact 6547 2 13 [2,3,1091]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1091 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime281 : IsPrimeNat 281 :=
  primeNatOfCompact 281 3 9 [2,2,2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime110382421 : IsPrimeNat 110382421 :=
  primeNatOfCompact 110382421 2 27 [2,2,3,5,281,6547]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime281 (PrimeFactors.cons smallPrime6547 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw394 : intervalExcluded (runQ 110382421 1012 3) 96891465059170865020494784964433325354312689481405184971984723302817459112399030412207548896830768430937232919218298669246563020565261750456072043836009433670278997325715985664736781871382805105952609825024267258609967917381655292772102429126646141507967782426518569253678788666854531958598147646785136135315128330 :=
  replay_one_prime 110382421 1012 3 3 3 1042 24 96891465059170865020494784964433325354312689481405184971984723302817459112399030412207548896830768430937232919218298669246563020565261750456072043836009433670278997325715985664736781871382805105952609825024267258609967917381655292772102429126646141507967782426518569253678788666854531958598147646785136135315128330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime110382421.2 (lucasChecks_of_half (110382421) (runP 110382421 1012) 3 1042 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 110382421 1012) (runQ 110382421 1012 3) 3 1042 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain394 : intervalExcluded (runQ 116063459 497 3) 96891465059170865020494784964433325354312689481405184971984723302817459112399030412207548896830768430937232919218298669246563020565261750456072043836009433670278997325715985664736781871382805105952609825024267258609967917381655292772102429126646141507967782426518569253678788666854531958598147646785136135315128330 :=
  intervalExcluded_join _ 38963555189175716304666351708405698722666509044384128448801682220975354886187245153868704358601771424799529155985193609362500348993186837553568384264935671658111956332941463116790181494077247886710892055084568048286358348196571055242045940879107680655197653220596869195425286293269258636546387206401694785664450570 _ _ midreplayChain393 rw394 (by decide +kernel)
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1499 : IsPrimeNat 1499 :=
  primeNatOfCompact 1499 2 11 [2,7,107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime107 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68561263 : IsPrimeNat 68561263 :=
  primeNatOfCompact 68561263 3 27 [2,3,3,3,7,11,11,1499]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime1499 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw395 : intervalExcluded (runQ 68561263 1016 1) 240726780883964276833813722642483402881029416369548716327861380983723720109271257423729097969357790436054485982574472776775338859402234692310621646698188352014821404180823696790062190343062277082940942117943681228004485417299044017274820008026127508685934537582621703902841020213159954096507910879181271918801059835 :=
  replay_one_prime 68561263 1016 1 3 2 1044 6 240726780883964276833813722642483402881029416369548716327861380983723720109271257423729097969357790436054485982574472776775338859402234692310621646698188352014821404180823696790062190343062277082940942117943681228004485417299044017274820008026127508685934537582621703902841020213159954096507910879181271918801059835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68561263.2 (lucasChecks_of_half (68561263) (runP 68561263 1016) 3 1044 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68561263 1016) (runQ 68561263 1016 1) 2 1044 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain395 : intervalExcluded (runQ 116063459 497 3) 240726780883964276833813722642483402881029416369548716327861380983723720109271257423729097969357790436054485982574472776775338859402234692310621646698188352014821404180823696790062190343062277082940942117943681228004485417299044017274820008026127508685934537582621703902841020213159954096507910879181271918801059835 :=
  intervalExcluded_join _ 96891465059170865020494784964433325354312689481405184971984723302817459112399030412207548896830768430937232919218298669246563020565261750456072043836009433670278997325715985664736781871382805105952609825024267258609967917381655292772102429126646141507967782426518569253678788666854531958598147646785136135315128330 _ _ midreplayChain394 rw395 (by decide +kernel)
private theorem smallPrime1459 : IsPrimeNat 1459 :=
  primeNatOfCompact 1459 3 11 [2,3,3,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime84578231 : IsPrimeNat 84578231 :=
  primeNatOfCompact 84578231 19 27 [2,5,11,17,31,1459]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime1459 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw396 : intervalExcluded (runQ 84578231 1017 1) 593928536044918390776968202718957836658807510459627113209140608066697722286162950412527392602845549130278041815549568659997294540907122079196868977983668758208811881034048990532272967001832813917298611077484669904418973047811267449149462638173852382652095477603472971561451234171818329470501218148994912979423068155 :=
  replay_one_prime 84578231 1017 1 3 2 1045 6 593928536044918390776968202718957836658807510459627113209140608066697722286162950412527392602845549130278041815549568659997294540907122079196868977983668758208811881034048990532272967001832813917298611077484669904418973047811267449149462638173852382652095477603472971561451234171818329470501218148994912979423068155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime84578231.2 (lucasChecks_of_half (84578231) (runP 84578231 1017) 3 1045 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 84578231 1017) (runQ 84578231 1017 1) 2 1045 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain396 : intervalExcluded (runQ 116063459 497 3) 593928536044918390776968202718957836658807510459627113209140608066697722286162950412527392602845549130278041815549568659997294540907122079196868977983668758208811881034048990532272967001832813917298611077484669904418973047811267449149462638173852382652095477603472971561451234171818329470501218148994912979423068155 :=
  intervalExcluded_join _ 240726780883964276833813722642483402881029416369548716327861380983723720109271257423729097969357790436054485982574472776775338859402234692310621646698188352014821404180823696790062190343062277082940942117943681228004485417299044017274820008026127508685934537582621703902841020213159954096507910879181271918801059835 _ _ midreplayChain395 rw396 (by decide +kernel)
private theorem smallPrime617 : IsPrimeNat 617 :=
  primeNatOfCompact 617 3 10 [2,2,2,7,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77743 : IsPrimeNat 77743 :=
  primeNatOfCompact 77743 3 17 [2,3,3,7,617]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime617 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime777431 : IsPrimeNat 777431 :=
  primeNatOfCompact 777431 13 20 [2,5,77743]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime77743 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime102620893 : IsPrimeNat 102620893 :=
  primeNatOfCompact 102620893 2 27 [2,2,3,11,777431]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime777431 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw397 : intervalExcluded (runQ 102620893 1018 1) 1441256834683908519525678913658633537210655612753919499795026570427265706753125246018642300898102363782579136454226336837282296513671795708926553862888937163596844575780353476869725430731404538382837815948909336242837702772698661930953603094383390940345766896754553692261540207116985277311630037853065643390098472955 :=
  replay_one_prime 102620893 1018 1 3 2 1046 6 1441256834683908519525678913658633537210655612753919499795026570427265706753125246018642300898102363782579136454226336837282296513671795708926553862888937163596844575780353476869725430731404538382837815948909336242837702772698661930953603094383390940345766896754553692261540207116985277311630037853065643390098472955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime102620893.2 (lucasChecks_of_half (102620893) (runP 102620893 1018) 3 1046 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 102620893 1018) (runQ 102620893 1018 1) 2 1046 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain397 : intervalExcluded (runQ 116063459 497 3) 1441256834683908519525678913658633537210655612753919499795026570427265706753125246018642300898102363782579136454226336837282296513671795708926553862888937163596844575780353476869725430731404538382837815948909336242837702772698661930953603094383390940345766896754553692261540207116985277311630037853065643390098472955 :=
  intervalExcluded_join _ 593928536044918390776968202718957836658807510459627113209140608066697722286162950412527392602845549130278041815549568659997294540907122079196868977983668758208811881034048990532272967001832813917298611077484669904418973047811267449149462638173852382652095477603472971561451234171818329470501218148994912979423068155 _ _ midreplayChain396 rw397 (by decide +kernel)
private theorem smallPrime233 : IsPrimeNat 233 :=
  primeNatOfCompact 233 3 8 [2,2,2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime179 : IsPrimeNat 179 :=
  primeNatOfCompact 179 2 8 [2,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime89 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime127790249 : IsPrimeNat 127790249 :=
  primeNatOfCompact 127790249 3 27 [2,2,2,179,233,383]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime179 (PrimeFactors.cons smallPrime233 (PrimeFactors.cons smallPrime383 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw398 : intervalExcluded (runQ 127790249 1019 1) 3589494583275717665084202108248780893378124203364142399438326743005760455722069320073224431475205048064907595565175225805025437749288552340328120918816973059889363932026409867963202256577487355906616439728843430682228705686884880452626381781308880828607283661665694299073612547709775254381917201463500887332287938555 :=
  replay_one_prime 127790249 1019 1 3 2 1047 6 3589494583275717665084202108248780893378124203364142399438326743005760455722069320073224431475205048064907595565175225805025437749288552340328120918816973059889363932026409867963202256577487355906616439728843430682228705686884880452626381781308880828607283661665694299073612547709775254381917201463500887332287938555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime127790249.2 (lucasChecks_of_half (127790249) (runP 127790249 1019) 3 1047 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 127790249 1019) (runQ 127790249 1019 1) 2 1047 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain398 : intervalExcluded (runQ 116063459 497 3) 3589494583275717665084202108248780893378124203364142399438326743005760455722069320073224431475205048064907595565175225805025437749288552340328120918816973059889363932026409867963202256577487355906616439728843430682228705686884880452626381781308880828607283661665694299073612547709775254381917201463500887332287938555 :=
  intervalExcluded_join _ 1441256834683908519525678913658633537210655612753919499795026570427265706753125246018642300898102363782579136454226336837282296513671795708926553862888937163596844575780353476869725430731404538382837815948909336242837702772698661930953603094383390940345766896754553692261540207116985277311630037853065643390098472955 _ _ midreplayChain397 rw398 (by decide +kernel)
private theorem smallPrime1135531 : IsPrimeNat 1135531 :=
  primeNatOfCompact 1135531 3 21 [2,3,3,5,11,31,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79487171 : IsPrimeNat 79487171 :=
  primeNatOfCompact 79487171 7 27 [2,5,7,1135531]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1135531 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw399 : intervalExcluded (runQ 79487171 1019 3) 8930846351020435375856218963214677120270099049953157605084706635955359483774636123246434018797393717124646314693006813642805238754251250835832131247594074421556815714357536550097135485702375060221913519430978537552265346631951267263043539660437898176162998109826898845284803605556870431221210059636733168585759784970 :=
  replay_one_prime 79487171 1019 3 3 3 1049 24 8930846351020435375856218963214677120270099049953157605084706635955359483774636123246434018797393717124646314693006813642805238754251250835832131247594074421556815714357536550097135485702375060221913519430978537552265346631951267263043539660437898176162998109826898845284803605556870431221210059636733168585759784970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime79487171.2 (lucasChecks_of_half (79487171) (runP 79487171 1019) 3 1049 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 79487171 1019) (runQ 79487171 1019 3) 3 1049 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain399 : intervalExcluded (runQ 116063459 497 3) 8930846351020435375856218963214677120270099049953157605084706635955359483774636123246434018797393717124646314693006813642805238754251250835832131247594074421556815714357536550097135485702375060221913519430978537552265346631951267263043539660437898176162998109826898845284803605556870431221210059636733168585759784970 :=
  intervalExcluded_join _ 3589494583275717665084202108248780893378124203364142399438326743005760455722069320073224431475205048064907595565175225805025437749288552340328120918816973059889363932026409867963202256577487355906616439728843430682228705686884880452626381781308880828607283661665694299073612547709775254381917201463500887332287938555 _ _ midreplayChain398 rw399 (by decide +kernel)
private theorem smallPrime1213 : IsPrimeNat 1213 :=
  primeNatOfCompact 1213 2 11 [2,2,3,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime101 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime14557 : IsPrimeNat 14557 :=
  primeNatOfCompact 14557 2 14 [2,2,3,1213]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1213 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime58229 : IsPrimeNat 58229 :=
  primeNatOfCompact 58229 2 16 [2,2,14557]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime14557 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime95379103 : IsPrimeNat 95379103 :=
  primeNatOfCompact 95379103 6 27 [2,3,3,7,13,58229]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime58229 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw400 : intervalExcluded (runQ 95379103 1020 3) 21432794834053214972731486988837630167162073615770886207300233592552180165148105411542255659383840732668281896399979067267066935268870538652071764812809697968577418521329084851641766078094837674208762378193074787477010205325827560557221437979154933448260795229609696315270808856165735656062088561756163531598263746570 :=
  replay_one_prime 95379103 1020 3 3 3 1050 24 21432794834053214972731486988837630167162073615770886207300233592552180165148105411542255659383840732668281896399979067267066935268870538652071764812809697968577418521329084851641766078094837674208762378193074787477010205325827560557221437979154933448260795229609696315270808856165735656062088561756163531598263746570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime95379103.2 (lucasChecks_of_half (95379103) (runP 95379103 1020) 3 1050 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95379103 1020) (runQ 95379103 1020 3) 3 1050 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain400 : intervalExcluded (runQ 116063459 497 3) 21432794834053214972731486988837630167162073615770886207300233592552180165148105411542255659383840732668281896399979067267066935268870538652071764812809697968577418521329084851641766078094837674208762378193074787477010205325827560557221437979154933448260795229609696315270808856165735656062088561756163531598263746570 :=
  intervalExcluded_join _ 8930846351020435375856218963214677120270099049953157605084706635955359483774636123246434018797393717124646314693006813642805238754251250835832131247594074421556815714357536550097135485702375060221913519430978537552265346631951267263043539660437898176162998109826898845284803605556870431221210059636733168585759784970 _ _ midreplayChain399 rw400 (by decide +kernel)
private theorem smallPrime2053 : IsPrimeNat 2053 :=
  primeNatOfCompact 2053 2 12 [2,2,3,3,3,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime320269 : IsPrimeNat 320269 :=
  primeNatOfCompact 320269 6 19 [2,2,3,13,2053]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime2053 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime118499531 : IsPrimeNat 118499531 :=
  primeNatOfCompact 118499531 2 27 [2,5,37,320269]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime320269 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw401 : intervalExcluded (runQ 118499531 1023 1) 53256448340776046159940485016091237720282551293365051231808008446208147765817278378185613306073572023420848973578376132997704614080266989510016178463331784563502905494261359358323046092516672921842620765815421639349038176912279582098918230834597959889707014761834913176149685271128753087840106893195879916247439114235 :=
  replay_one_prime 118499531 1023 1 3 2 1051 6 53256448340776046159940485016091237720282551293365051231808008446208147765817278378185613306073572023420848973578376132997704614080266989510016178463331784563502905494261359358323046092516672921842620765815421639349038176912279582098918230834597959889707014761834913176149685271128753087840106893195879916247439114235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime118499531.2 (lucasChecks_of_half (118499531) (runP 118499531 1023) 3 1051 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 118499531 1023) (runQ 118499531 1023 1) 2 1051 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain401 : intervalExcluded (runQ 116063459 497 3) 53256448340776046159940485016091237720282551293365051231808008446208147765817278378185613306073572023420848973578376132997704614080266989510016178463331784563502905494261359358323046092516672921842620765815421639349038176912279582098918230834597959889707014761834913176149685271128753087840106893195879916247439114235 :=
  intervalExcluded_join _ 21432794834053214972731486988837630167162073615770886207300233592552180165148105411542255659383840732668281896399979067267066935268870538652071764812809697968577418521329084851641766078094837674208762378193074787477010205325827560557221437979154933448260795229609696315270808856165735656062088561756163531598263746570 _ _ midreplayChain400 rw401 (by decide +kernel)
private theorem smallPrime173 : IsPrimeNat 173 :=
  primeNatOfCompact 173 2 8 [2,2,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1039 : IsPrimeNat 1039 :=
  primeNatOfCompact 1039 3 11 [2,3,173]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime173 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime228581 : IsPrimeNat 228581 :=
  primeNatOfCompact 228581 2 18 [2,2,5,11,1039]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime1039 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73145921 : IsPrimeNat 73145921 :=
  primeNatOfCompact 73145921 3 27 [2,2,2,2,2,2,5,228581]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime228581 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw402 : intervalExcluded (runQ 73145921 1023 3) 131493920024881305263811046870343930832266588281532620127003921153871028435877848147290067982551131596055061813680764286992345813853075819299486412266079537832803844887916302216470653270773983020200797688196566172519796315967178848737232119444836163641987005498444052887416202955836081889358988920935434584270946959370 :=
  replay_one_prime 73145921 1023 3 3 3 1053 24 131493920024881305263811046870343930832266588281532620127003921153871028435877848147290067982551131596055061813680764286992345813853075819299486412266079537832803844887916302216470653270773983020200797688196566172519796315967178848737232119444836163641987005498444052887416202955836081889358988920935434584270946959370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73145921.2 (lucasChecks_of_half (73145921) (runP 73145921 1023) 3 1053 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73145921 1023) (runQ 73145921 1023 3) 3 1053 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain402 : intervalExcluded (runQ 116063459 497 3) 131493920024881305263811046870343930832266588281532620127003921153871028435877848147290067982551131596055061813680764286992345813853075819299486412266079537832803844887916302216470653270773983020200797688196566172519796315967178848737232119444836163641987005498444052887416202955836081889358988920935434584270946959370 :=
  intervalExcluded_join _ 53256448340776046159940485016091237720282551293365051231808008446208147765817278378185613306073572023420848973578376132997704614080266989510016178463331784563502905494261359358323046092516672921842620765815421639349038176912279582098918230834597959889707014761834913176149685271128753087840106893195879916247439114235 _ _ midreplayChain401 rw402 (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime739 : IsPrimeNat 739 :=
  primeNatOfCompact 739 3 10 [2,3,3,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime41 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime42863 : IsPrimeNat 42863 :=
  primeNatOfCompact 42863 5 16 [2,29,739]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime739 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime349 : IsPrimeNat 349 :=
  primeNatOfCompact 349 2 9 [2,2,3,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89755123 : IsPrimeNat 89755123 :=
  primeNatOfCompact 89755123 2 27 [2,3,349,42863]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime349 (PrimeFactors.cons smallPrime42863 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw403 : intervalExcluded (runQ 89755123 1026 1) 322704336871645504726200876207614764031847517512270272678951231324245574360837260451894294104307981034051328381237282699960953354621590562501801755145599373776877114795993857788583894109657082619221763061871855984755555631723633680992509850558090903866933923572157148052822971454389947398912058042285015624307819151355 :=
  replay_one_prime 89755123 1026 1 3 2 1054 6 322704336871645504726200876207614764031847517512270272678951231324245574360837260451894294104307981034051328381237282699960953354621590562501801755145599373776877114795993857788583894109657082619221763061871855984755555631723633680992509850558090903866933923572157148052822971454389947398912058042285015624307819151355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime89755123.2 (lucasChecks_of_half (89755123) (runP 89755123 1026) 3 1054 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 89755123 1026) (runQ 89755123 1026 1) 2 1054 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain403 : intervalExcluded (runQ 116063459 497 3) 322704336871645504726200876207614764031847517512270272678951231324245574360837260451894294104307981034051328381237282699960953354621590562501801755145599373776877114795993857788583894109657082619221763061871855984755555631723633680992509850558090903866933923572157148052822971454389947398912058042285015624307819151355 :=
  intervalExcluded_join _ 131493920024881305263811046870343930832266588281532620127003921153871028435877848147290067982551131596055061813680764286992345813853075819299486412266079537832803844887916302216470653270773983020200797688196566172519796315967178848737232119444836163641987005498444052887416202955836081889358988920935434584270946959370 _ _ midreplayChain402 rw403 (by decide +kernel)
private theorem smallPrime1049 : IsPrimeNat 1049 :=
  primeNatOfCompact 1049 3 11 [2,2,2,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime131 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2099 : IsPrimeNat 2099 :=
  primeNatOfCompact 2099 2 12 [2,1049]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1049 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109710533 : IsPrimeNat 109710533 :=
  primeNatOfCompact 109710533 2 27 [2,2,73,179,2099]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime73 (PrimeFactors.cons smallPrime179 (PrimeFactors.cons smallPrime2099 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw404 : intervalExcluded (runQ 109710533 1025 3) 788903487984742239405443568804522376301645090965960921376333637681924357365508599892111871226389744803751478031255541468856218306863057029510003212125489481007728357517167513718670751261430258000534535966658377768292332083764211650368753318124882978004343703721126306576062969751707795419691096806719892792217299845130 :=
  replay_one_prime 109710533 1025 3 3 3 1055 24 788903487984742239405443568804522376301645090965960921376333637681924357365508599892111871226389744803751478031255541468856218306863057029510003212125489481007728357517167513718670751261430258000534535966658377768292332083764211650368753318124882978004343703721126306576062969751707795419691096806719892792217299845130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime109710533.2 (lucasChecks_of_half (109710533) (runP 109710533 1025) 3 1055 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 109710533 1025) (runQ 109710533 1025 3) 3 1055 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain404 : intervalExcluded (runQ 116063459 497 3) 788903487984742239405443568804522376301645090965960921376333637681924357365508599892111871226389744803751478031255541468856218306863057029510003212125489481007728357517167513718670751261430258000534535966658377768292332083764211650368753318124882978004343703721126306576062969751707795419691096806719892792217299845130 :=
  intervalExcluded_join _ 322704336871645504726200876207614764031847517512270272678951231324245574360837260451894294104307981034051328381237282699960953354621590562501801755145599373776877114795993857788583894109657082619221763061871855984755555631723633680992509850558090903866933923572157148052822971454389947398912058042285015624307819151355 _ _ midreplayChain403 rw404 (by decide +kernel)
private theorem smallPrime3307 : IsPrimeNat 3307 :=
  primeNatOfCompact 3307 2 12 [2,3,19,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime431 : IsPrimeNat 431 :=
  primeNatOfCompact 431 7 9 [2,5,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime62713949 : IsPrimeNat 62713949 :=
  primeNatOfCompact 62713949 2 26 [2,2,11,431,3307]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime431 (PrimeFactors.cons smallPrime3307 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw405 : intervalExcluded (runQ 62713949 1029 1) 1803846969238486429747589624649250670461702299848990213517179706366705277775955411416889548586419643399070359157831470334584336154103858324442989860784802819687518784333511900076522929385495661289052888343972559272259451383478466829303685063182208283083722975391536031027014615116203850540146078440460925072949316157435 :=
  replay_one_prime 62713949 1029 1 3 2 1056 6 1803846969238486429747589624649250670461702299848990213517179706366705277775955411416889548586419643399070359157831470334584336154103858324442989860784802819687518784333511900076522929385495661289052888343972559272259451383478466829303685063182208283083722975391536031027014615116203850540146078440460925072949316157435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime62713949.2 (lucasChecks_of_half (62713949) (runP 62713949 1029) 3 1056 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 62713949 1029) (runQ 62713949 1029 1) 2 1056 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain405 : intervalExcluded (runQ 116063459 497 3) 1803846969238486429747589624649250670461702299848990213517179706366705277775955411416889548586419643399070359157831470334584336154103858324442989860784802819687518784333511900076522929385495661289052888343972559272259451383478466829303685063182208283083722975391536031027014615116203850540146078440460925072949316157435 :=
  intervalExcluded_join _ 788903487984742239405443568804522376301645090965960921376333637681924357365508599892111871226389744803751478031255541468856218306863057029510003212125489481007728357517167513718670751261430258000534535966658377768292332083764211650368753318124882978004343703721126306576062969751707795419691096806719892792217299845130 _ _ midreplayChain404 rw405 (by decide +kernel)
private theorem smallPrime181 : IsPrimeNat 181 :=
  primeNatOfCompact 181 2 8 [2,2,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2897 : IsPrimeNat 2897 :=
  primeNatOfCompact 2897 3 12 [2,2,2,2,181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime181 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17383 : IsPrimeNat 17383 :=
  primeNatOfCompact 17383 5 15 [2,3,2897]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2897 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime74051581 : IsPrimeNat 74051581 :=
  primeNatOfCompact 74051581 2 27 [2,2,3,5,71,17383]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime17383 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw406 : intervalExcluded (runQ 74051581 1028 3) 4259904601260822729241765421101885407120481449993008303925326976860292806002494341439928178504615925977086023585446641538410189096746254876248164297805087974004593202928254047053568382490068108678497167336333415544507389165980211138226840349496327027138579383472322468993795493868880553217451545890249898642945836318730 :=
  replay_one_prime 74051581 1028 3 3 3 1058 24 4259904601260822729241765421101885407120481449993008303925326976860292806002494341439928178504615925977086023585446641538410189096746254876248164297805087974004593202928254047053568382490068108678497167336333415544507389165980211138226840349496327027138579383472322468993795493868880553217451545890249898642945836318730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime74051581.2 (lucasChecks_of_half (74051581) (runP 74051581 1028) 3 1058 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74051581 1028) (runQ 74051581 1028 3) 3 1058 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain406 : intervalExcluded (runQ 116063459 497 3) 4259904601260822729241765421101885407120481449993008303925326976860292806002494341439928178504615925977086023585446641538410189096746254876248164297805087974004593202928254047053568382490068108678497167336333415544507389165980211138226840349496327027138579383472322468993795493868880553217451545890249898642945836318730 :=
  intervalExcluded_join _ 1803846969238486429747589624649250670461702299848990213517179706366705277775955411416889548586419643399070359157831470334584336154103858324442989860784802819687518784333511900076522929385495661289052888343972559272259451383478466829303685063182208283083722975391536031027014615116203850540146078440460925072949316157435 _ _ midreplayChain405 rw406 (by decide +kernel)
private theorem smallPrime24091 : IsPrimeNat 24091 :=
  primeNatOfCompact 24091 7 15 [2,3,5,11,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime73 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime379 : IsPrimeNat 379 :=
  primeNatOfCompact 379 2 9 [2,3,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime91304891 : IsPrimeNat 91304891 :=
  primeNatOfCompact 91304891 2 27 [2,5,379,24091]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime379 (PrimeFactors.cons smallPrime24091 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw407 : intervalExcluded (runQ 91304891 1031 1) 10504843246723331453618577148846470867154779116981542202373690083985878893798145689105258276286970837751645245253916585305062281621449925724990453077867036943124825812772454286601522587999896376161539019874610991653208668603426686761293795776896756440979755246624311898170800087144373249871305588878399907717168591011835 :=
  replay_one_prime 91304891 1031 1 3 2 1059 6 10504843246723331453618577148846470867154779116981542202373690083985878893798145689105258276286970837751645245253916585305062281621449925724990453077867036943124825812772454286601522587999896376161539019874610991653208668603426686761293795776896756440979755246624311898170800087144373249871305588878399907717168591011835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91304891.2 (lucasChecks_of_half (91304891) (runP 91304891 1031) 3 1059 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91304891 1031) (runQ 91304891 1031 1) 2 1059 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain407 : intervalExcluded (runQ 116063459 497 3) 10504843246723331453618577148846470867154779116981542202373690083985878893798145689105258276286970837751645245253916585305062281621449925724990453077867036943124825812772454286601522587999896376161539019874610991653208668603426686761293795776896756440979755246624311898170800087144373249871305588878399907717168591011835 :=
  intervalExcluded_join _ 4259904601260822729241765421101885407120481449993008303925326976860292806002494341439928178504615925977086023585446641538410189096746254876248164297805087974004593202928254047053568382490068108678497167336333415544507389165980211138226840349496327027138579383472322468993795493868880553217451545890249898642945836318730 _ _ midreplayChain406 rw407 (by decide +kernel)
private theorem smallPrime271 : IsPrimeNat 271 :=
  primeNatOfCompact 271 6 9 [2,3,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime24391 : IsPrimeNat 24391 :=
  primeNatOfCompact 24391 3 15 [2,3,3,5,271]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime271 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime389 : IsPrimeNat 389 :=
  primeNatOfCompact 389 2 9 [2,2,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime97 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113857189 : IsPrimeNat 113857189 :=
  primeNatOfCompact 113857189 2 27 [2,2,3,389,24391]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime389 (PrimeFactors.cons smallPrime24391 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw408 : intervalExcluded (runQ 113857189 1030 3) 26199076738562712484357383929132422172315732312202652102112196388686474343248192510826011116031448017639655421084211877396865823000536754319244519754858235187057953842952661576551243568970983902298058550154522170737530409791929291547468702203423819466310941399374670778260532391484118312942106597765595630808785978654730 :=
  replay_one_prime 113857189 1030 3 3 3 1060 24 26199076738562712484357383929132422172315732312202652102112196388686474343248192510826011116031448017639655421084211877396865823000536754319244519754858235187057953842952661576551243568970983902298058550154522170737530409791929291547468702203423819466310941399374670778260532391484118312942106597765595630808785978654730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime113857189.2 (lucasChecks_of_half (113857189) (runP 113857189 1030) 3 1060 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 113857189 1030) (runQ 113857189 1030 3) 3 1060 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain408 : intervalExcluded (runQ 116063459 497 3) 26199076738562712484357383929132422172315732312202652102112196388686474343248192510826011116031448017639655421084211877396865823000536754319244519754858235187057953842952661576551243568970983902298058550154522170737530409791929291547468702203423819466310941399374670778260532391484118312942106597765595630808785978654730 :=
  intervalExcluded_join _ 10504843246723331453618577148846470867154779116981542202373690083985878893798145689105258276286970837751645245253916585305062281621449925724990453077867036943124825812772454286601522587999896376161539019874610991653208668603426686761293795776896756440979755246624311898170800087144373249871305588878399907717168591011835 _ _ midreplayChain407 rw408 (by decide +kernel)
private theorem smallPrime137 : IsPrimeNat 137 :=
  primeNatOfCompact 137 3 8 [2,2,2,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2467 : IsPrimeNat 2467 :=
  primeNatOfCompact 2467 2 12 [2,3,3,137]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime137 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime68311231 : IsPrimeNat 68311231 :=
  primeNatOfCompact 68311231 12 27 [2,3,5,13,71,2467]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime2467 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw409 : intervalExcluded (runQ 68311231 1032 3) 62874947073379233365950081207033928111560238674539540460990015673930876176372159299998374144149722466711331727330309129968103460238941235350265327012708324499929261220502360620219288314846463094997509853194448694842549825916434447387085306716584879764261997923034842923540120295000574409288061149185395293353665909227530 :=
  replay_one_prime 68311231 1032 3 3 3 1062 24 62874947073379233365950081207033928111560238674539540460990015673930876176372159299998374144149722466711331727330309129968103460238941235350265327012708324499929261220502360620219288314846463094997509853194448694842549825916434447387085306716584879764261997923034842923540120295000574409288061149185395293353665909227530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime68311231.2 (lucasChecks_of_half (68311231) (runP 68311231 1032) 3 1062 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68311231 1032) (runQ 68311231 1032 3) 3 1062 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain409 : intervalExcluded (runQ 116063459 497 3) 62874947073379233365950081207033928111560238674539540460990015673930876176372159299998374144149722466711331727330309129968103460238941235350265327012708324499929261220502360620219288314846463094997509853194448694842549825916434447387085306716584879764261997923034842923540120295000574409288061149185395293353665909227530 :=
  intervalExcluded_join _ 26199076738562712484357383929132422172315732312202652102112196388686474343248192510826011116031448017639655421084211877396865823000536754319244519754858235187057953842952661576551243568970983902298058550154522170737530409791929291547468702203423819466310941399374670778260532391484118312942106597765595630808785978654730 _ _ midreplayChain408 rw409 (by decide +kernel)
private theorem smallPrime211 : IsPrimeNat 211 :=
  primeNatOfCompact 211 2 8 [2,3,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4643 : IsPrimeNat 4643 :=
  primeNatOfCompact 4643 5 13 [2,11,211]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime211 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime127 : IsPrimeNat 127 :=
  primeNatOfCompact 127 3 7 [2,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2287 : IsPrimeNat 2287 :=
  primeNatOfCompact 2287 19 12 [2,3,3,127]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime127 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime84948329 : IsPrimeNat 84948329 :=
  primeNatOfCompact 84948329 3 27 [2,2,2,2287,4643]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2287 (PrimeFactors.cons smallPrime4643 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw410 : intervalExcluded (runQ 84948329 1035 1) 156376092529997190586084004135479134884369683170935941897723714485081868680970606858385309620970643886094974795620163590500490680556349472671653925732011297839406564314034278645718802986157076615416481696542805053625970400411668761863515912515948135165064457461271061419818594208009100293015737756888586632990370939535355 :=
  replay_one_prime 84948329 1035 1 3 2 1063 6 156376092529997190586084004135479134884369683170935941897723714485081868680970606858385309620970643886094974795620163590500490680556349472671653925732011297839406564314034278645718802986157076615416481696542805053625970400411668761863515912515948135165064457461271061419818594208009100293015737756888586632990370939535355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime84948329.2 (lucasChecks_of_half (84948329) (runP 84948329 1035) 3 1063 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 84948329 1035) (runQ 84948329 1035 1) 2 1063 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain410 : intervalExcluded (runQ 116063459 497 3) 156376092529997190586084004135479134884369683170935941897723714485081868680970606858385309620970643886094974795620163590500490680556349472671653925732011297839406564314034278645718802986157076615416481696542805053625970400411668761863515912515948135165064457461271061419818594208009100293015737756888586632990370939535355 :=
  intervalExcluded_join _ 62874947073379233365950081207033928111560238674539540460990015673930876176372159299998374144149722466711331727330309129968103460238941235350265327012708324499929261220502360620219288314846463094997509853194448694842549825916434447387085306716584879764261997923034842923540120295000574409288061149185395293353665909227530 _ _ midreplayChain409 rw410 (by decide +kernel)
private theorem smallPrime2948041 : IsPrimeNat 2948041 :=
  primeNatOfCompact 2948041 11 22 [2,2,2,3,3,5,19,431]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime431 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime106129477 : IsPrimeNat 106129477 :=
  primeNatOfCompact 106129477 2 27 [2,2,3,3,2948041]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime2948041 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw411 : intervalExcluded (runQ 106129477 1034 3) 390734299564908655198395222982296396429189559445886995943329392831236575007710636856742549333882310221417239352344408152260634677600766898283977401437412646405026958470609157073411175633293240672057983380324305342234128989474789795896102657334091403827227714900747382652346812805964318034750442257851566371092691272335370 :=
  replay_one_prime 106129477 1034 3 3 3 1064 24 390734299564908655198395222982296396429189559445886995943329392831236575007710636856742549333882310221417239352344408152260634677600766898283977401437412646405026958470609157073411175633293240672057983380324305342234128989474789795896102657334091403827227714900747382652346812805964318034750442257851566371092691272335370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime106129477.2 (lucasChecks_of_half (106129477) (runP 106129477 1034) 3 1064 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 106129477 1034) (runQ 106129477 1034 3) 3 1064 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain411 : intervalExcluded (runQ 116063459 497 3) 390734299564908655198395222982296396429189559445886995943329392831236575007710636856742549333882310221417239352344408152260634677600766898283977401437412646405026958470609157073411175633293240672057983380324305342234128989474789795896102657334091403827227714900747382652346812805964318034750442257851566371092691272335370 :=
  intervalExcluded_join _ 156376092529997190586084004135479134884369683170935941897723714485081868680970606858385309620970643886094974795620163590500490680556349472671653925732011297839406564314034278645718802986157076615416481696542805053625970400411668761863515912515948135165064457461271061419818594208009100293015737756888586632990370939535355 _ _ midreplayChain410 rw411 (by decide +kernel)
private theorem smallPrime523 : IsPrimeNat 523 :=
  primeNatOfCompact 523 2 10 [2,3,3,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime39749 : IsPrimeNat 39749 :=
  primeNatOfCompact 39749 2 16 [2,2,19,523]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime523 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime132443669 : IsPrimeNat 132443669 :=
  primeNatOfCompact 132443669 2 27 [2,2,7,7,17,39749]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime39749 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw412 : intervalExcluded (runQ 132443669 1037 1) 975229233222766299777985078431102732911052863277690150157296278056873300167396472435902244617541631340003711874989776258275711675655910095976064613216869141018784638385772982331758375601469426774003326137773644345798268663574089667326655698830529887643537160932979142083660006135300174212772537680601318851020656046243835 :=
  replay_one_prime 132443669 1037 1 3 2 1065 6 975229233222766299777985078431102732911052863277690150157296278056873300167396472435902244617541631340003711874989776258275711675655910095976064613216869141018784638385772982331758375601469426774003326137773644345798268663574089667326655698830529887643537160932979142083660006135300174212772537680601318851020656046243835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime132443669.2 (lucasChecks_of_half (132443669) (runP 132443669 1037) 3 1065 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 132443669 1037) (runQ 132443669 1037 1) 2 1065 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain412 : intervalExcluded (runQ 116063459 497 3) 975229233222766299777985078431102732911052863277690150157296278056873300167396472435902244617541631340003711874989776258275711675655910095976064613216869141018784638385772982331758375601469426774003326137773644345798268663574089667326655698830529887643537160932979142083660006135300174212772537680601318851020656046243835 :=
  intervalExcluded_join _ 390734299564908655198395222982296396429189559445886995943329392831236575007710636856742549333882310221417239352344408152260634677600766898283977401437412646405026958470609157073411175633293240672057983380324305342234128989474789795896102657334091403827227714900747382652346812805964318034750442257851566371092691272335370 _ _ midreplayChain411 rw412 (by decide +kernel)
private theorem smallPrime7867 : IsPrimeNat 7867 :=
  primeNatOfCompact 7867 3 13 [2,3,3,19,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime23 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime31469 : IsPrimeNat 31469 :=
  primeNatOfCompact 31469 2 15 [2,2,7867]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7867 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1291 : IsPrimeNat 1291 :=
  primeNatOfCompact 1291 2 11 [2,3,5,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime81252959 : IsPrimeNat 81252959 :=
  primeNatOfCompact 81252959 7 27 [2,1291,31469]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1291 (PrimeFactors.cons smallPrime31469 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw413 : intervalExcluded (runQ 81252959 1037 3) 2393176253752102503969210659072701306153327085698139739255777881895063656887854978151624452805428724631977287214124441561124369379343937115968276082688742983209398297553627521953052740955184371203778552058570659962907809387019331250982374857168699937147616517698969996960105387852137908018940921381084785742319128108072970 :=
  replay_one_prime 81252959 1037 3 3 3 1067 24 2393176253752102503969210659072701306153327085698139739255777881895063656887854978151624452805428724631977287214124441561124369379343937115968276082688742983209398297553627521953052740955184371203778552058570659962907809387019331250982374857168699937147616517698969996960105387852137908018940921381084785742319128108072970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime81252959.2 (lucasChecks_of_half (81252959) (runP 81252959 1037) 3 1067 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 81252959 1037) (runQ 81252959 1037 3) 3 1067 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain413 : intervalExcluded (runQ 116063459 497 3) 2393176253752102503969210659072701306153327085698139739255777881895063656887854978151624452805428724631977287214124441561124369379343937115968276082688742983209398297553627521953052740955184371203778552058570659962907809387019331250982374857168699937147616517698969996960105387852137908018940921381084785742319128108072970 :=
  intervalExcluded_join _ 975229233222766299777985078431102732911052863277690150157296278056873300167396472435902244617541631340003711874989776258275711675655910095976064613216869141018784638385772982331758375601469426774003326137773644345798268663574089667326655698830529887643537160932979142083660006135300174212772537680601318851020656046243835 _ _ midreplayChain412 rw413 (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8663 : IsPrimeNat 8663 :=
  primeNatOfCompact 8663 5 14 [2,61,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime71 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime971 : IsPrimeNat 971 :=
  primeNatOfCompact 971 6 10 [2,5,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime97 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime100941277 : IsPrimeNat 100941277 :=
  primeNatOfCompact 100941277 2 27 [2,2,3,971,8663]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime971 (PrimeFactors.cons smallPrime8663 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw414 : intervalExcluded (runQ 100941277 1038 3) 5946128488436052358057500222454916520213984916636910707582360145846329252391901869947458083110701432961552634812708631770364631298428760845338195727128148286881373084682100944736958508067786434700831861889561491819360988756072711645127125095230099277627542125643132161570611992219879342868988606107583156894042116860149770 :=
  replay_one_prime 100941277 1038 3 3 3 1068 24 5946128488436052358057500222454916520213984916636910707582360145846329252391901869947458083110701432961552634812708631770364631298428760845338195727128148286881373084682100944736958508067786434700831861889561491819360988756072711645127125095230099277627542125643132161570611992219879342868988606107583156894042116860149770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime100941277.2 (lucasChecks_of_half (100941277) (runP 100941277 1038) 3 1068 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100941277 1038) (runQ 100941277 1038 3) 3 1068 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain414 : intervalExcluded (runQ 116063459 497 3) 5946128488436052358057500222454916520213984916636910707582360145846329252391901869947458083110701432961552634812708631770364631298428760845338195727128148286881373084682100944736958508067786434700831861889561491819360988756072711645127125095230099277627542125643132161570611992219879342868988606107583156894042116860149770 :=
  intervalExcluded_join _ 2393176253752102503969210659072701306153327085698139739255777881895063656887854978151624452805428724631977287214124441561124369379343937115968276082688742983209398297553627521953052740955184371203778552058570659962907809387019331250982374857168699937147616517698969996960105387852137908018940921381084785742319128108072970 _ _ midreplayChain413 rw414 (by decide +kernel)
private theorem smallPrime241 : IsPrimeNat 241 :=
  primeNatOfCompact 241 7 8 [2,2,2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4339 : IsPrimeNat 4339 :=
  primeNatOfCompact 4339 10 13 [2,3,3,241]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime241 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime467 : IsPrimeNat 467 :=
  primeNatOfCompact 467 2 9 [2,233]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime233 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime12157879 : IsPrimeNat 12157879 :=
  primeNatOfCompact 12157879 3 24 [2,3,467,4339]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime467 (PrimeFactors.cons smallPrime4339 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime121578791 : IsPrimeNat 121578791 :=
  primeNatOfCompact 121578791 11 27 [2,5,12157879]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime12157879 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw415 : intervalExcluded (runQ 121578791 1039 3) 14323637153009521100180454137276266131119845996340057988424653661922275508635407644760650041464733983530505936107656472107146445203456836457584261047650629004579732036787893067789844355308586412615477104828223278680223144106407811541876509257631748347783036664718678081652794369625308716312081253407071046805578963914588170 :=
  replay_one_prime 121578791 1039 3 3 3 1069 24 14323637153009521100180454137276266131119845996340057988424653661922275508635407644760650041464733983530505936107656472107146445203456836457584261047650629004579732036787893067789844355308586412615477104828223278680223144106407811541876509257631748347783036664718678081652794369625308716312081253407071046805578963914588170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime121578791.2 (lucasChecks_of_half (121578791) (runP 121578791 1039) 3 1069 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 121578791 1039) (runQ 121578791 1039 3) 3 1069 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain415 : intervalExcluded (runQ 116063459 497 3) 14323637153009521100180454137276266131119845996340057988424653661922275508635407644760650041464733983530505936107656472107146445203456836457584261047650629004579732036787893067789844355308586412615477104828223278680223144106407811541876509257631748347783036664718678081652794369625308716312081253407071046805578963914588170 :=
  intervalExcluded_join _ 5946128488436052358057500222454916520213984916636910707582360145846329252391901869947458083110701432961552634812708631770364631298428760845338195727128148286881373084682100944736958508067786434700831861889561491819360988756072711645127125095230099277627542125643132161570611992219879342868988606107583156894042116860149770 _ _ midreplayChain414 rw415 (by decide +kernel)
private theorem smallPrime7841 : IsPrimeNat 7841 :=
  primeNatOfCompact 7841 12 13 [2,2,2,2,2,5,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime15683 : IsPrimeNat 15683 :=
  primeNatOfCompact 15683 2 14 [2,7841]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7841 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75027473 : IsPrimeNat 75027473 :=
  primeNatOfCompact 75027473 3 27 [2,2,2,2,13,23,15683]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime15683 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw416 : intervalExcluded (runQ 75027473 1041 3) 35357031959931850715203092220656589707111290661035173463600736584203231756851548685371390556053290886944828355717303392309409723429420754940286214590752404539838621087697397940747402794690313172818919308536887545761231252198210169977664218347465424067462108361323996793713693861016100080474376022173314125924720273438801930 :=
  replay_one_prime 75027473 1041 3 3 3 1071 24 35357031959931850715203092220656589707111290661035173463600736584203231756851548685371390556053290886944828355717303392309409723429420754940286214590752404539838621087697397940747402794690313172818919308536887545761231252198210169977664218347465424067462108361323996793713693861016100080474376022173314125924720273438801930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75027473.2 (lucasChecks_of_half (75027473) (runP 75027473 1041) 3 1071 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75027473 1041) (runQ 75027473 1041 3) 3 1071 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain416 : intervalExcluded (runQ 116063459 497 3) 35357031959931850715203092220656589707111290661035173463600736584203231756851548685371390556053290886944828355717303392309409723429420754940286214590752404539838621087697397940747402794690313172818919308536887545761231252198210169977664218347465424067462108361323996793713693861016100080474376022173314125924720273438801930 :=
  intervalExcluded_join _ 14323637153009521100180454137276266131119845996340057988424653661922275508635407644760650041464733983530505936107656472107146445203456836457584261047650629004579732036787893067789844355308586412615477104828223278680223144106407811541876509257631748347783036664718678081652794369625308716312081253407071046805578963914588170 _ _ midreplayChain415 rw416 (by decide +kernel)
private theorem smallPrime1627 : IsPrimeNat 1627 :=
  primeNatOfCompact 1627 3 11 [2,3,271]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime271 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime224527 : IsPrimeNat 224527 :=
  primeNatOfCompact 224527 5 18 [2,3,23,1627]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime1627 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime898109 : IsPrimeNat 898109 :=
  primeNatOfCompact 898109 2 20 [2,2,224527]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime224527 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime91607119 : IsPrimeNat 91607119 :=
  primeNatOfCompact 91607119 19 27 [2,3,17,898109]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime898109 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw417 : intervalExcluded (runQ 91607119 1042 3) 86340528468559251098803361755917394990326254219678644878942273445801885710171229830841044955994985693359829341893717844352608846467640865337011607843292065087068487639897053953780431249607142892036102736621194033661964248926268665030317984778675631283315789901299284645701683314208685690051849159679879549134404010398187530 :=
  replay_one_prime 91607119 1042 3 3 3 1072 24 86340528468559251098803361755917394990326254219678644878942273445801885710171229830841044955994985693359829341893717844352608846467640865337011607843292065087068487639897053953780431249607142892036102736621194033661964248926268665030317984778675631283315789901299284645701683314208685690051849159679879549134404010398187530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91607119.2 (lucasChecks_of_half (91607119) (runP 91607119 1042) 3 1072 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91607119 1042) (runQ 91607119 1042 3) 3 1072 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain417 : intervalExcluded (runQ 116063459 497 3) 86340528468559251098803361755917394990326254219678644878942273445801885710171229830841044955994985693359829341893717844352608846467640865337011607843292065087068487639897053953780431249607142892036102736621194033661964248926268665030317984778675631283315789901299284645701683314208685690051849159679879549134404010398187530 :=
  intervalExcluded_join _ 35357031959931850715203092220656589707111290661035173463600736584203231756851548685371390556053290886944828355717303392309409723429420754940286214590752404539838621087697397940747402794690313172818919308536887545761231252198210169977664218347465424067462108361323996793713693861016100080474376022173314125924720273438801930 _ _ midreplayChain416 rw417 (by decide +kernel)
private theorem smallPrime5923 : IsPrimeNat 5923 :=
  primeNatOfCompact 5923 2 13 [2,3,3,7,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1658441 : IsPrimeNat 1658441 :=
  primeNatOfCompact 1658441 3 21 [2,2,2,5,7,5923]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime5923 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime112773989 : IsPrimeNat 112773989 :=
  primeNatOfCompact 112773989 2 27 [2,2,17,1658441]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime1658441 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw418 : intervalExcluded (runQ 112773989 1045 1) 212580985278392781444522629989593908908928968714347256813364958616630088656278066359880608506329819206258822903154489016254835438561154178497123752047954549731366307182925080827310830769788801825061382786693432267399654516518618694714627256904183027018079474235085083558674747349232844310153769742794727117123031396505354235 :=
  replay_one_prime 112773989 1045 1 3 2 1073 6 212580985278392781444522629989593908908928968714347256813364958616630088656278066359880608506329819206258822903154489016254835438561154178497123752047954549731366307182925080827310830769788801825061382786693432267399654516518618694714627256904183027018079474235085083558674747349232844310153769742794727117123031396505354235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime112773989.2 (lucasChecks_of_half (112773989) (runP 112773989 1045) 3 1073 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 112773989 1045) (runQ 112773989 1045 1) 2 1073 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain418 : intervalExcluded (runQ 116063459 497 3) 212580985278392781444522629989593908908928968714347256813364958616630088656278066359880608506329819206258822903154489016254835438561154178497123752047954549731366307182925080827310830769788801825061382786693432267399654516518618694714627256904183027018079474235085083558674747349232844310153769742794727117123031396505354235 :=
  intervalExcluded_join _ 86340528468559251098803361755917394990326254219678644878942273445801885710171229830841044955994985693359829341893717844352608846467640865337011607843292065087068487639897053953780431249607142892036102736621194033661964248926268665030317984778675631283315789901299284645701683314208685690051849159679879549134404010398187530 _ _ midreplayChain417 rw418 (by decide +kernel)
private theorem smallPrime13009 : IsPrimeNat 13009 :=
  primeNatOfCompact 13009 7 14 [2,2,2,2,3,271]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime271 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime17484097 : IsPrimeNat 17484097 :=
  primeNatOfCompact 17484097 5 25 [2,2,2,2,2,2,3,7,13009]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13009 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime69936389 : IsPrimeNat 69936389 :=
  primeNatOfCompact 69936389 2 27 [2,2,17484097]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17484097 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw419 : intervalExcluded (runQ 69936389 1047 1) 527325373954199699645141277045908363336706017533011788155596487583020362944506650061386911836749561046690944779371834437355071101092237817936910331490191272540077643636017614331093744839658694427538705417189628817617305591020746558011153292763418341253634865856182061693569479220697497939931900096165685256090919497587752955 :=
  replay_one_prime 69936389 1047 1 3 2 1075 6 527325373954199699645141277045908363336706017533011788155596487583020362944506650061386911836749561046690944779371834437355071101092237817936910331490191272540077643636017614331093744839658694427538705417189628817617305591020746558011153292763418341253634865856182061693569479220697497939931900096165685256090919497587752955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime69936389.2 (lucasChecks_of_half (69936389) (runP 69936389 1047) 3 1075 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69936389 1047) (runQ 69936389 1047 1) 2 1075 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain419 : intervalExcluded (runQ 116063459 497 3) 527325373954199699645141277045908363336706017533011788155596487583020362944506650061386911836749561046690944779371834437355071101092237817936910331490191272540077643636017614331093744839658694427538705417189628817617305591020746558011153292763418341253634865856182061693569479220697497939931900096165685256090919497587752955 :=
  intervalExcluded_join _ 212580985278392781444522629989593908908928968714347256813364958616630088656278066359880608506329819206258822903154489016254835438561154178497123752047954549731366307182925080827310830769788801825061382786693432267399654516518618694714627256904183027018079474235085083558674747349232844310153769742794727117123031396505354235 _ _ midreplayChain418 rw419 (by decide +kernel)
private theorem smallPrime229 : IsPrimeNat 229 :=
  primeNatOfCompact 229 6 8 [2,2,3,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime295411 : IsPrimeNat 295411 :=
  primeNatOfCompact 295411 3 19 [2,3,5,43,229]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime229 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1772467 : IsPrimeNat 1772467 :=
  primeNatOfCompact 1772467 2 21 [2,3,295411]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime295411 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85078417 : IsPrimeNat 85078417 :=
  primeNatOfCompact 85078417 5 27 [2,2,2,2,3,1772467]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1772467 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw420 : intervalExcluded (runQ 85078417 1048 1) 1282994695649966741854060597621770831769646727573620885076508564213217487053387461374242564442073641500058822598443563573642760314759018071053297786768222319711856297803494052614182573525781565364540461564974943405226771759385361783943051177339144232414546020757557827948058066641425732191868446281489433814160895236647157755 :=
  replay_one_prime 85078417 1048 1 3 2 1076 6 1282994695649966741854060597621770831769646727573620885076508564213217487053387461374242564442073641500058822598443563573642760314759018071053297786768222319711856297803494052614182573525781565364540461564974943405226771759385361783943051177339144232414546020757557827948058066641425732191868446281489433814160895236647157755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime85078417.2 (lucasChecks_of_half (85078417) (runP 85078417 1048) 3 1076 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 85078417 1048) (runQ 85078417 1048 1) 2 1076 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain420 : intervalExcluded (runQ 116063459 497 3) 1282994695649966741854060597621770831769646727573620885076508564213217487053387461374242564442073641500058822598443563573642760314759018071053297786768222319711856297803494052614182573525781565364540461564974943405226771759385361783943051177339144232414546020757557827948058066641425732191868446281489433814160895236647157755 :=
  intervalExcluded_join _ 527325373954199699645141277045908363336706017533011788155596487583020362944506650061386911836749561046690944779371834437355071101092237817936910331490191272540077643636017614331093744839658694427538705417189628817617305591020746558011153292763418341253634865856182061693569479220697497939931900096165685256090919497587752955 _ _ midreplayChain419 rw420 (by decide +kernel)
private theorem smallPrime937 : IsPrimeNat 937 :=
  primeNatOfCompact 937 5 10 [2,2,2,3,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime101008601 : IsPrimeNat 101008601 :=
  primeNatOfCompact 101008601 3 27 [2,2,2,5,5,7,7,11,937]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime937 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw421 : intervalExcluded (runQ 101008601 1047 3) 3046448297175626252923977349860635015333168933231081864298436771236487958538257235894593075678552036690962011866675167076233110758798628505060506846944612233936353746548206395668574193391934721800531080181531577707096555479207470766056962792206861616934225412464782375479131116842834108070000769641421511306457101023901122570 :=
  replay_one_prime 101008601 1047 3 3 3 1077 24 3046448297175626252923977349860635015333168933231081864298436771236487958538257235894593075678552036690962011866675167076233110758798628505060506846944612233936353746548206395668574193391934721800531080181531577707096555479207470766056962792206861616934225412464782375479131116842834108070000769641421511306457101023901122570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime101008601.2 (lucasChecks_of_half (101008601) (runP 101008601 1047) 3 1077 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 101008601 1047) (runQ 101008601 1047 3) 3 1077 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain421 : intervalExcluded (runQ 116063459 497 3) 3046448297175626252923977349860635015333168933231081864298436771236487958538257235894593075678552036690962011866675167076233110758798628505060506846944612233936353746548206395668574193391934721800531080181531577707096555479207470766056962792206861616934225412464782375479131116842834108070000769641421511306457101023901122570 :=
  intervalExcluded_join _ 1282994695649966741854060597621770831769646727573620885076508564213217487053387461374242564442073641500058822598443563573642760314759018071053297786768222319711856297803494052614182573525781565364540461564974943405226771759385361783943051177339144232414546020757557827948058066641425732191868446281489433814160895236647157755 _ _ midreplayChain420 rw421 (by decide +kernel)
private theorem smallPrime2621 : IsPrimeNat 2621 :=
  primeNatOfCompact 2621 2 12 [2,2,5,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime131 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime204439 : IsPrimeNat 204439 :=
  primeNatOfCompact 204439 6 18 [2,3,13,2621]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime2621 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6950927 : IsPrimeNat 6950927 :=
  primeNatOfCompact 6950927 5 23 [2,17,204439]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime204439 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime125116687 : IsPrimeNat 125116687 :=
  primeNatOfCompact 125116687 5 27 [2,3,3,6950927]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime6950927 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw422 : intervalExcluded (runQ 125116687 1050 1) 7547110132916419937665944088812844063342294942530630006187373847422879698882278512280532760611954377783642598269687600360879431600977039543334202821609735099880960624890731236209541266508505843219215036803540910117049881933720399273689559126617186672613619913789362848336824761645501917055923987799511003329250232616028733435 :=
  replay_one_prime 125116687 1050 1 3 2 1078 6 7547110132916419937665944088812844063342294942530630006187373847422879698882278512280532760611954377783642598269687600360879431600977039543334202821609735099880960624890731236209541266508505843219215036803540910117049881933720399273689559126617186672613619913789362848336824761645501917055923987799511003329250232616028733435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime125116687.2 (lucasChecks_of_half (125116687) (runP 125116687 1050) 3 1078 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 125116687 1050) (runQ 125116687 1050 1) 2 1078 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain422 : intervalExcluded (runQ 116063459 497 3) 7547110132916419937665944088812844063342294942530630006187373847422879698882278512280532760611954377783642598269687600360879431600977039543334202821609735099880960624890731236209541266508505843219215036803540910117049881933720399273689559126617186672613619913789362848336824761645501917055923987799511003329250232616028733435 :=
  intervalExcluded_join _ 3046448297175626252923977349860635015333168933231081864298436771236487958538257235894593075678552036690962011866675167076233110758798628505060506846944612233936353746548206395668574193391934721800531080181531577707096555479207470766056962792206861616934225412464782375479131116842834108070000769641421511306457101023901122570 _ _ midreplayChain421 rw422 (by decide +kernel)
private theorem smallPrime463 : IsPrimeNat 463 :=
  primeNatOfCompact 463 3 9 [2,3,7,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75086563 : IsPrimeNat 75086563 :=
  primeNatOfCompact 75086563 2 27 [2,3,151,179,463]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime151 (PrimeFactors.cons smallPrime179 (PrimeFactors.cons smallPrime463 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw423 : intervalExcluded (runQ 75086563 1052 1) 18117057733894988424174306462546381554087256794672241581629431610479597950081438300740763597848572539027580879741823374681140531680189177043156676622026513089833430210995828528730643307676160384034072534912833590952778451813029818618808067505910426287932734226404174600355344693078548774605593929548956625447569830044751626235 :=
  replay_one_prime 75086563 1052 1 3 2 1080 6 18117057733894988424174306462546381554087256794672241581629431610479597950081438300740763597848572539027580879741823374681140531680189177043156676622026513089833430210995828528730643307676160384034072534912833590952778451813029818618808067505910426287932734226404174600355344693078548774605593929548956625447569830044751626235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75086563.2 (lucasChecks_of_half (75086563) (runP 75086563 1052) 3 1080 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75086563 1052) (runQ 75086563 1052 1) 2 1080 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain423 : intervalExcluded (runQ 116063459 497 3) 18117057733894988424174306462546381554087256794672241581629431610479597950081438300740763597848572539027580879741823374681140531680189177043156676622026513089833430210995828528730643307676160384034072534912833590952778451813029818618808067505910426287932734226404174600355344693078548774605593929548956625447569830044751626235 :=
  intervalExcluded_join _ 7547110132916419937665944088812844063342294942530630006187373847422879698882278512280532760611954377783642598269687600360879431600977039543334202821609735099880960624890731236209541266508505843219215036803540910117049881933720399273689559126617186672613619913789362848336824761645501917055923987799511003329250232616028733435 _ _ midreplayChain422 rw423 (by decide +kernel)
private theorem smallPrime8263 : IsPrimeNat 8263 :=
  primeNatOfCompact 8263 3 14 [2,3,3,3,3,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1129 : IsPrimeNat 1129 :=
  primeNatOfCompact 1129 11 11 [2,2,2,3,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93289271 : IsPrimeNat 93289271 :=
  primeNatOfCompact 93289271 11 27 [2,5,1129,8263]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime1129 (PrimeFactors.cons smallPrime8263 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw424 : intervalExcluded (runQ 93289271 1051 3) 45018097543230883018168239417791455945816757034538126377847303174230991319610454661710500613182427874785054928260689488071612963533761785539338693684823367100249833403965421282800872628412561813639510066352092697179304829657636082775844501140508238729757303527609710936532451148976323791006366084692077926076436290377781084170 :=
  replay_one_prime 93289271 1051 3 3 3 1081 24 45018097543230883018168239417791455945816757034538126377847303174230991319610454661710500613182427874785054928260689488071612963533761785539338693684823367100249833403965421282800872628412561813639510066352092697179304829657636082775844501140508238729757303527609710936532451148976323791006366084692077926076436290377781084170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93289271.2 (lucasChecks_of_half (93289271) (runP 93289271 1051) 3 1081 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93289271 1051) (runQ 93289271 1051 3) 3 1081 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain424 : intervalExcluded (runQ 116063459 497 3) 45018097543230883018168239417791455945816757034538126377847303174230991319610454661710500613182427874785054928260689488071612963533761785539338693684823367100249833403965421282800872628412561813639510066352092697179304829657636082775844501140508238729757303527609710936532451148976323791006366084692077926076436290377781084170 :=
  intervalExcluded_join _ 18117057733894988424174306462546381554087256794672241581629431610479597950081438300740763597848572539027580879741823374681140531680189177043156676622026513089833430210995828528730643307676160384034072534912833590952778451813029818618808067505910426287932734226404174600355344693078548774605593929548956625447569830044751626235 _ _ midreplayChain423 rw424 (by decide +kernel)
private theorem smallPrime79423 : IsPrimeNat 79423 :=
  primeNatOfCompact 79423 3 17 [2,3,7,31,61]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime61 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime116275273 : IsPrimeNat 116275273 :=
  primeNatOfCompact 116275273 5 27 [2,2,2,3,61,79423]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime79423 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw425 : intervalExcluded (runQ 116275273 1054 1) 112220655723203158591915162424906559665737266446547557939276775544692059620625310051881766891810188975395510982254477803642758466517059530469566191543424387277305827531884103633260928140533935172680450178484891204387908637825246422161706401921854589624817706881141394632538106781998236846242697324443932717446392062186524508155 :=
  replay_one_prime 116275273 1054 1 3 2 1082 6 112220655723203158591915162424906559665737266446547557939276775544692059620625310051881766891810188975395510982254477803642758466517059530469566191543424387277305827531884103633260928140533935172680450178484891204387908637825246422161706401921854589624817706881141394632538106781998236846242697324443932717446392062186524508155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime116275273.2 (lucasChecks_of_half (116275273) (runP 116275273 1054) 3 1082 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 116275273 1054) (runQ 116275273 1054 1) 2 1082 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain425 : intervalExcluded (runQ 116063459 497 3) 112220655723203158591915162424906559665737266446547557939276775544692059620625310051881766891810188975395510982254477803642758466517059530469566191543424387277305827531884103633260928140533935172680450178484891204387908637825246422161706401921854589624817706881141394632538106781998236846242697324443932717446392062186524508155 :=
  intervalExcluded_join _ 45018097543230883018168239417791455945816757034538126377847303174230991319610454661710500613182427874785054928260689488071612963533761785539338693684823367100249833403965421282800872628412561813639510066352092697179304829657636082775844501140508238729757303527609710936532451148976323791006366084692077926076436290377781084170 _ _ midreplayChain424 rw425 (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime167 : IsPrimeNat 167 :=
  primeNatOfCompact 167 5 8 [2,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime83 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime72330373 : IsPrimeNat 72330373 :=
  primeNatOfCompact 72330373 5 27 [2,2,3,3,53,167,227]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime167 (PrimeFactors.cons smallPrime227 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw426 : intervalExcluded (runQ 72330373 1056 1) 279232606463589871450359991244194316388129462472357968249603697783099759911914106425473885619126660361944542822000091471131664550281018964438590061449275862085105057218996049437421424544185450338965753147454790518627177713487612539318542485554797512944131975358772066336466196050324892599687224849710967216212896627202604400635 :=
  replay_one_prime 72330373 1056 1 3 2 1084 6 279232606463589871450359991244194316388129462472357968249603697783099759911914106425473885619126660361944542822000091471131664550281018964438590061449275862085105057218996049437421424544185450338965753147454790518627177713487612539318542485554797512944131975358772066336466196050324892599687224849710967216212896627202604400635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72330373.2 (lucasChecks_of_half (72330373) (runP 72330373 1056) 3 1084 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72330373 1056) (runQ 72330373 1056 1) 2 1084 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain426 : intervalExcluded (runQ 116063459 497 3) 279232606463589871450359991244194316388129462472357968249603697783099759911914106425473885619126660361944542822000091471131664550281018964438590061449275862085105057218996049437421424544185450338965753147454790518627177713487612539318542485554797512944131975358772066336466196050324892599687224849710967216212896627202604400635 :=
  intervalExcluded_join _ 112220655723203158591915162424906559665737266446547557939276775544692059620625310051881766891810188975395510982254477803642758466517059530469566191543424387277305827531884103633260928140533935172680450178484891204387908637825246422161706401921854589624817706881141394632538106781998236846242697324443932717446392062186524508155 _ _ midreplayChain425 rw426 (by decide +kernel)
private theorem smallPrime55333 : IsPrimeNat 55333 :=
  primeNatOfCompact 55333 6 16 [2,2,3,3,29,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime53 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime88864799 : IsPrimeNat 88864799 :=
  primeNatOfCompact 88864799 7 27 [2,11,73,55333]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime73 (PrimeFactors.cons smallPrime55333 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw427 : intervalExcluded (runQ 88864799 1057 1) 686128065387773259371193318733669127982335461441188307007608392484078735817400105838368767303126757789717717811960707200106092990731518660633022137300122817830473010381118397247875881143671322228538031217734417629089508592644926006296742723884127750135622450605369685064522890883107030723256264671478199338591786329765985648635 :=
  replay_one_prime 88864799 1057 1 3 2 1085 6 686128065387773259371193318733669127982335461441188307007608392484078735817400105838368767303126757789717717811960707200106092990731518660633022137300122817830473010381118397247875881143671322228538031217734417629089508592644926006296742723884127750135622450605369685064522890883107030723256264671478199338591786329765985648635
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime88864799.2 (lucasChecks_of_half (88864799) (runP 88864799 1057) 3 1085 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 88864799 1057) (runQ 88864799 1057 1) 2 1085 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain427 : intervalExcluded (runQ 116063459 497 3) 686128065387773259371193318733669127982335461441188307007608392484078735817400105838368767303126757789717717811960707200106092990731518660633022137300122817830473010381118397247875881143671322228538031217734417629089508592644926006296742723884127750135622450605369685064522890883107030723256264671478199338591786329765985648635 :=
  intervalExcluded_join _ 279232606463589871450359991244194316388129462472357968249603697783099759911914106425473885619126660361944542822000091471131664550281018964438590061449275862085105057218996049437421424544185450338965753147454790518627177713487612539318542485554797512944131975358772066336466196050324892599687224849710967216212896627202604400635 _ _ midreplayChain426 rw427 (by decide +kernel)
private theorem smallPrime4177 : IsPrimeNat 4177 :=
  primeNatOfCompact 4177 5 13 [2,2,2,2,3,3,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime125311 : IsPrimeNat 125311 :=
  primeNatOfCompact 125311 3 17 [2,3,5,4177]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime4177 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime110524303 : IsPrimeNat 110524303 :=
  primeNatOfCompact 110524303 3 27 [2,3,3,7,7,125311]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime125311 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw428 : intervalExcluded (runQ 110524303 1058 1) 1706723630708309242088970680759557516196383298812631380030824877604308560318451448248072640397178518917448321194484268775059232483129491129506933572396115502497428743020841699451739039974987525722025717052088032012901541853813035087887186932760961341885167080033803092247716726223630102288027108308626275328500280198063886172155 :=
  replay_one_prime 110524303 1058 1 3 2 1086 6 1706723630708309242088970680759557516196383298812631380030824877604308560318451448248072640397178518917448321194484268775059232483129491129506933572396115502497428743020841699451739039974987525722025717052088032012901541853813035087887186932760961341885167080033803092247716726223630102288027108308626275328500280198063886172155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime110524303.2 (lucasChecks_of_half (110524303) (runP 110524303 1058) 3 1086 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 110524303 1058) (runQ 110524303 1058 1) 2 1086 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain428 : intervalExcluded (runQ 116063459 497 3) 1706723630708309242088970680759557516196383298812631380030824877604308560318451448248072640397178518917448321194484268775059232483129491129506933572396115502497428743020841699451739039974987525722025717052088032012901541853813035087887186932760961341885167080033803092247716726223630102288027108308626275328500280198063886172155 :=
  intervalExcluded_join _ 686128065387773259371193318733669127982335461441188307007608392484078735817400105838368767303126757789717717811960707200106092990731518660633022137300122817830473010381118397247875881143671322228538031217734417629089508592644926006296742723884127750135622450605369685064522890883107030723256264671478199338591786329765985648635 _ _ midreplayChain427 rw428 (by decide +kernel)
private theorem smallPrime487 : IsPrimeNat 487 :=
  primeNatOfCompact 487 3 9 [2,3,3,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime257 : IsPrimeNat 257 :=
  primeNatOfCompact 257 3 9 [2,2,2,2,2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime65332999 : IsPrimeNat 65332999 :=
  primeNatOfCompact 65332999 3 26 [2,3,3,29,257,487]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime257 (PrimeFactors.cons smallPrime487 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw429 : intervalExcluded (runQ 65332999 1058 3) 4035506046424643347629687541104637970749321761927504655294591695283431502552948129424164079713625474001139179358621950772100360977117098339342989987583883400867916247175136050554917944045186877785950134429288383511845875962090443314857131322181147963029353967685509942261910835181713808198494507731946416795250307171982896005130 :=
  replay_one_prime 65332999 1058 3 3 3 1087 24 4035506046424643347629687541104637970749321761927504655294591695283431502552948129424164079713625474001139179358621950772100360977117098339342989987583883400867916247175136050554917944045186877785950134429288383511845875962090443314857131322181147963029353967685509942261910835181713808198494507731946416795250307171982896005130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime65332999.2 (lucasChecks_of_half (65332999) (runP 65332999 1058) 3 1087 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 65332999 1058) (runQ 65332999 1058 3) 3 1087 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain429 : intervalExcluded (runQ 116063459 497 3) 4035506046424643347629687541104637970749321761927504655294591695283431502552948129424164079713625474001139179358621950772100360977117098339342989987583883400867916247175136050554917944045186877785950134429288383511845875962090443314857131322181147963029353967685509942261910835181713808198494507731946416795250307171982896005130 :=
  intervalExcluded_join _ 1706723630708309242088970680759557516196383298812631380030824877604308560318451448248072640397178518917448321194484268775059232483129491129506933572396115502497428743020841699451739039974987525722025717052088032012901541853813035087887186932760961341885167080033803092247716726223630102288027108308626275328500280198063886172155 _ _ midreplayChain428 rw429 (by decide +kernel)
private theorem smallPrime17377 : IsPrimeNat 17377 :=
  primeNatOfCompact 17377 7 15 [2,2,2,2,2,3,181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime181 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80455511 : IsPrimeNat 80455511 :=
  primeNatOfCompact 80455511 11 27 [2,5,463,17377]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime463 (PrimeFactors.cons smallPrime17377 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw430 : intervalExcluded (runQ 80455511 1061 1) 9939194773798288473679193875361734195200184680311330327775255820734167472440542529183919959994626028827449578961424419080660267430809825635865626303759452229683993082015961870720728945910623736796872486628911379433524381875462451834282531329081951187703346710596131970009903634792015664070950272779218354506605332365925794447355 :=
  replay_one_prime 80455511 1061 1 3 2 1089 6 9939194773798288473679193875361734195200184680311330327775255820734167472440542529183919959994626028827449578961424419080660267430809825635865626303759452229683993082015961870720728945910623736796872486628911379433524381875462451834282531329081951187703346710596131970009903634792015664070950272779218354506605332365925794447355
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80455511.2 (lucasChecks_of_half (80455511) (runP 80455511 1061) 3 1089 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80455511 1061) (runQ 80455511 1061 1) 2 1089 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain430 : intervalExcluded (runQ 116063459 497 3) 9939194773798288473679193875361734195200184680311330327775255820734167472440542529183919959994626028827449578961424419080660267430809825635865626303759452229683993082015961870720728945910623736796872486628911379433524381875462451834282531329081951187703346710596131970009903634792015664070950272779218354506605332365925794447355 :=
  intervalExcluded_join _ 4035506046424643347629687541104637970749321761927504655294591695283431502552948129424164079713625474001139179358621950772100360977117098339342989987583883400867916247175136050554917944045186877785950134429288383511845875962090443314857131322181147963029353967685509942261910835181713808198494507731946416795250307171982896005130 _ _ midreplayChain429 rw430 (by decide +kernel)
private theorem smallPrime474437 : IsPrimeNat 474437 :=
  primeNatOfCompact 474437 2 19 [2,2,17,6977]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime6977 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime99631771 : IsPrimeNat 99631771 :=
  primeNatOfCompact 99631771 2 27 [2,3,5,7,474437]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime474437 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw431 : intervalExcluded (runQ 99631771 1060 3) 24616326844968217960893815506426721806516252173862562924303823696994569470569764807867869494645649363529015556563454194098708149239526995044565523091829922841042299790078979958212664171433542957963694323040525105483824742295965916374622668437949977123790509649580551266943182715567258960573374403896996357532274463129338820689930 :=
  replay_one_prime 99631771 1060 3 3 3 1090 24 24616326844968217960893815506426721806516252173862562924303823696994569470569764807867869494645649363529015556563454194098708149239526995044565523091829922841042299790078979958212664171433542957963694323040525105483824742295965916374622668437949977123790509649580551266943182715567258960573374403896996357532274463129338820689930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime99631771.2 (lucasChecks_of_half (99631771) (runP 99631771 1060) 3 1090 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 99631771 1060) (runQ 99631771 1060 3) 3 1090 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain431 : intervalExcluded (runQ 116063459 497 3) 24616326844968217960893815506426721806516252173862562924303823696994569470569764807867869494645649363529015556563454194098708149239526995044565523091829922841042299790078979958212664171433542957963694323040525105483824742295965916374622668437949977123790509649580551266943182715567258960573374403896996357532274463129338820689930 :=
  intervalExcluded_join _ 9939194773798288473679193875361734195200184680311330327775255820734167472440542529183919959994626028827449578961424419080660267430809825635865626303759452229683993082015961870720728945910623736796872486628911379433524381875462451834282531329081951187703346710596131970009903634792015664070950272779218354506605332365925794447355 _ _ midreplayChain430 rw431 (by decide +kernel)
#print axioms midreplayChain431
end Erdos287
