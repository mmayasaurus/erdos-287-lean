module

public import CompactPrime

@[expose] public section

namespace Erdos287
private theorem smallPrime5 : IsPrimeNat 5 :=
  primeNatOfCompact 5 2 3 [2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime11 : IsPrimeNat 11 :=
  primeNatOfCompact 11 2 4 [2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23 : IsPrimeNat 23 :=
  primeNatOfCompact 23 5 5 [2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47 : IsPrimeNat 47 :=
  primeNatOfCompact 47 5 6 [2,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3 : IsPrimeNat 3 :=
  primeNatOfCompact 3 2 2 [2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo PrimeFactors.nil) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1129 : IsPrimeNat 1129 :=
  primeNatOfCompact 1129 11 11 [2,2,2,3,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime13 : IsPrimeNat 13 :=
  primeNatOfCompact 13 2 4 [2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime131 : IsPrimeNat 131 :=
  primeNatOfCompact 131 2 8 [2,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1049 : IsPrimeNat 1049 :=
  primeNatOfCompact 1049 3 11 [2,2,2,131]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime131 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime7 : IsPrimeNat 7 :=
  primeNatOfCompact 7 3 3 [2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime116063459 : IsPrimeNat 116063459 :=
  primeNatOfCompact 116063459 2 27 [2,7,7,1049,1129]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1049 (PrimeFactors.cons smallPrime1129 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw0 : intervalExcluded (runQ 116063459 497 3) 949802591526347345471147929592431210679327483071488406071344047215198832343820731522594170366484479453528733692212547679038439193014627338359700938499775528970 :=
  replay_one_prime 116063459 497 3 3 3 527 24 949802591526347345471147929592431210679327483071488406071344047215198832343820731522594170366484479453528733692212547679038439193014627338359700938499775528970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime116063459.2 (lucasChecks_of_half (116063459) (runP 116063459 497) 3 527 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 116063459 497) (runQ 116063459 497 3) 3 527 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain0 : intervalExcluded (runQ 116063459 497 3) 949802591526347345471147929592431210679327483071488406071344047215198832343820731522594170366484479453528733692212547679038439193014627338359700938499775528970 :=
  rw0
private theorem smallPrime53 : IsPrimeNat 53 :=
  primeNatOfCompact 53 2 6 [2,2,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107 : IsPrimeNat 107 :=
  primeNatOfCompact 107 2 7 [2,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime9631 : IsPrimeNat 9631 :=
  primeNatOfCompact 9631 3 14 [2,3,3,5,107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime107 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime941 : IsPrimeNat 941 :=
  primeNatOfCompact 941 2 10 [2,2,5,47]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime47 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime72502169 : IsPrimeNat 72502169 :=
  primeNatOfCompact 72502169 3 27 [2,2,2,941,9631]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime941 (PrimeFactors.cons smallPrime9631 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw1 : intervalExcluded (runQ 72502169 501 1) 2373279190566988123076723116284533575982677062347200646450670134459471007535433069681466235064583062795561448724659778259622700918061390217838509198061013565435 :=
  replay_one_prime 72502169 501 1 3 2 529 6 2373279190566988123076723116284533575982677062347200646450670134459471007535433069681466235064583062795561448724659778259622700918061390217838509198061013565435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72502169.2 (lucasChecks_of_half (72502169) (runP 72502169 501) 3 529 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72502169 501) (runQ 72502169 501 1) 2 529 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain1 : intervalExcluded (runQ 116063459 497 3) 2373279190566988123076723116284533575982677062347200646450670134459471007535433069681466235064583062795561448724659778259622700918061390217838509198061013565435 :=
  intervalExcluded_join _ 949802591526347345471147929592431210679327483071488406071344047215198832343820731522594170366484479453528733692212547679038439193014627338359700938499775528970 _ _ midreplayChain0 rw1 (by decide +kernel)
private theorem smallPrime37 : IsPrimeNat 37 :=
  primeNatOfCompact 37 2 6 [2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6661 : IsPrimeNat 6661 :=
  primeNatOfCompact 6661 6 13 [2,2,3,3,5,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime37 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime599491 : IsPrimeNat 599491 :=
  primeNatOfCompact 599491 3 20 [2,3,3,5,6661]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime6661 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime89923651 : IsPrimeNat 89923651 :=
  primeNatOfCompact 89923651 2 27 [2,3,5,5,599491]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime599491 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw2 : intervalExcluded (runQ 89923651 500 3) 5887104692222610115311068713886416666636503914806049781997679266319785399143980188838070510421047673741709770480679026139361407216193271418506778065818374635530 :=
  replay_one_prime 89923651 500 3 3 3 530 24 5887104692222610115311068713886416666636503914806049781997679266319785399143980188838070510421047673741709770480679026139361407216193271418506778065818374635530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime89923651.2 (lucasChecks_of_half (89923651) (runP 89923651 500) 3 530 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 89923651 500) (runQ 89923651 500 3) 3 530 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain2 : intervalExcluded (runQ 116063459 497 3) 5887104692222610115311068713886416666636503914806049781997679266319785399143980188838070510421047673741709770480679026139361407216193271418506778065818374635530 :=
  intervalExcluded_join _ 2373279190566988123076723116284533575982677062347200646450670134459471007535433069681466235064583062795561448724659778259622700918061390217838509198061013565435 _ _ midreplayChain1 rw2 (by decide +kernel)
private theorem smallPrime43 : IsPrimeNat 43 :=
  primeNatOfCompact 43 3 6 [2,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime431 : IsPrimeNat 431 :=
  primeNatOfCompact 431 7 9 [2,5,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime863 : IsPrimeNat 863 :=
  primeNatOfCompact 863 5 10 [2,431]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime431 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime43151 : IsPrimeNat 43151 :=
  primeNatOfCompact 43151 11 16 [2,5,5,863]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime863 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6990463 : IsPrimeNat 6990463 :=
  primeNatOfCompact 6990463 3 23 [2,3,3,3,3,43151]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43151 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime111847409 : IsPrimeNat 111847409 :=
  primeNatOfCompact 111847409 3 27 [2,2,2,2,6990463]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime6990463 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw3 : intervalExcluded (runQ 111847409 501 3) 14644810325524736370295602536626499394641120781215019964913463532544713121807854578076882290953726542386219906890760777369478610509822832958455785466268861071370 :=
  replay_one_prime 111847409 501 3 3 3 531 24 14644810325524736370295602536626499394641120781215019964913463532544713121807854578076882290953726542386219906890760777369478610509822832958455785466268861071370
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime111847409.2 (lucasChecks_of_half (111847409) (runP 111847409 501) 3 531 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 111847409 501) (runQ 111847409 501 3) 3 531 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain3 : intervalExcluded (runQ 116063459 497 3) 14644810325524736370295602536626499394641120781215019964913463532544713121807854578076882290953726542386219906890760777369478610509822832958455785466268861071370 :=
  intervalExcluded_join _ 5887104692222610115311068713886416666636503914806049781997679266319785399143980188838070510421047673741709770480679026139361407216193271418506778065818374635530 _ _ midreplayChain2 rw3 (by decide +kernel)
private theorem smallPrime97 : IsPrimeNat 97 :=
  primeNatOfCompact 97 5 7 [2,2,2,2,2,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime232801 : IsPrimeNat 232801 :=
  primeNatOfCompact 232801 22 18 [2,2,2,2,2,3,5,5,97]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime97 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6984031 : IsPrimeNat 6984031 :=
  primeNatOfCompact 6984031 3 23 [2,3,5,232801]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime232801 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime69840311 : IsPrimeNat 69840311 :=
  primeNatOfCompact 69840311 13 27 [2,5,6984031]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime6984031 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw4 : intervalExcluded (runQ 69840311 505 1) 36578338892791296624294838804549638107863459179411834286506015752231913958162104442693464311206377550657727991236409444874530730197027459392272632322256021749755 :=
  replay_one_prime 69840311 505 1 3 2 533 6 36578338892791296624294838804549638107863459179411834286506015752231913958162104442693464311206377550657727991236409444874530730197027459392272632322256021749755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime69840311.2 (lucasChecks_of_half (69840311) (runP 69840311 505) 3 533 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69840311 505) (runQ 69840311 505 1) 2 533 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain4 : intervalExcluded (runQ 116063459 497 3) 36578338892791296624294838804549638107863459179411834286506015752231913958162104442693464311206377550657727991236409444874530730197027459392272632322256021749755 :=
  intervalExcluded_join _ 14644810325524736370295602536626499394641120781215019964913463532544713121807854578076882290953726542386219906890760777369478610509822832958455785466268861071370 _ _ midreplayChain3 rw4 (by decide +kernel)
private theorem smallPrime31 : IsPrimeNat 31 :=
  primeNatOfCompact 31 3 5 [2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1117 : IsPrimeNat 1117 :=
  primeNatOfCompact 1117 2 11 [2,2,3,3,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime31 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6703 : IsPrimeNat 6703 :=
  primeNatOfCompact 6703 5 13 [2,3,1117]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1117 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime26813 : IsPrimeNat 26813 :=
  primeNatOfCompact 26813 2 15 [2,2,6703]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime6703 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime321757 : IsPrimeNat 321757 :=
  primeNatOfCompact 321757 2 19 [2,2,3,26813]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime26813 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime86874391 : IsPrimeNat 86874391 :=
  primeNatOfCompact 86874391 7 27 [2,3,3,3,5,321757]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime321757 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw5 : intervalExcluded (runQ 86874391 504 3) 90999620981151077186239045401399138669099864900795268275169325529250704965495709282777652914984543096592504253949167195149601455716658264737134834321196182405130 :=
  replay_one_prime 86874391 504 3 3 3 534 24 90999620981151077186239045401399138669099864900795268275169325529250704965495709282777652914984543096592504253949167195149601455716658264737134834321196182405130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime86874391.2 (lucasChecks_of_half (86874391) (runP 86874391 504) 3 534 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 86874391 504) (runQ 86874391 504 3) 3 534 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain5 : intervalExcluded (runQ 116063459 497 3) 90999620981151077186239045401399138669099864900795268275169325529250704965495709282777652914984543096592504253949167195149601455716658264737134834321196182405130 :=
  intervalExcluded_join _ 36578338892791296624294838804549638107863459179411834286506015752231913958162104442693464311206377550657727991236409444874530730197027459392272632322256021749755 _ _ midreplayChain4 rw5 (by decide +kernel)
private theorem smallPrime17 : IsPrimeNat 17 :=
  primeNatOfCompact 17 3 5 [2,2,2,2]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime307 : IsPrimeNat 307 :=
  primeNatOfCompact 307 5 9 [2,3,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime223 : IsPrimeNat 223 :=
  primeNatOfCompact 223 3 8 [2,3,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime113 : IsPrimeNat 113 :=
  primeNatOfCompact 113 3 7 [2,2,2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime108305303 : IsPrimeNat 108305303 :=
  primeNatOfCompact 108305303 5 27 [2,7,113,223,307]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime113 (PrimeFactors.cons smallPrime223 (PrimeFactors.cons smallPrime307 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw6 : intervalExcluded (runQ 108305303 505 3) 226896359440349336168169679431290409563754584601109813167116214437719234526815096501134526067324815673079295387584437850467066088339744574665498457031185446993930 :=
  replay_one_prime 108305303 505 3 3 3 535 24 226896359440349336168169679431290409563754584601109813167116214437719234526815096501134526067324815673079295387584437850467066088339744574665498457031185446993930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime108305303.2 (lucasChecks_of_half (108305303) (runP 108305303 505) 3 535 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 108305303 505) (runQ 108305303 505 3) 3 535 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain6 : intervalExcluded (runQ 116063459 497 3) 226896359440349336168169679431290409563754584601109813167116214437719234526815096501134526067324815673079295387584437850467066088339744574665498457031185446993930 :=
  intervalExcluded_join _ 90999620981151077186239045401399138669099864900795268275169325529250704965495709282777652914984543096592504253949167195149601455716658264737134834321196182405130 _ _ midreplayChain5 rw6 (by decide +kernel)
private theorem smallPrime29 : IsPrimeNat 29 :=
  primeNatOfCompact 29 2 5 [2,2,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime19 : IsPrimeNat 19 :=
  primeNatOfCompact 19 2 5 [2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4205233 : IsPrimeNat 4205233 :=
  primeNatOfCompact 4205233 5 23 [2,2,2,2,3,3,19,29,53]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime53 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67283729 : IsPrimeNat 67283729 :=
  primeNatOfCompact 67283729 3 27 [2,2,2,2,4205233]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime4205233 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw7 : intervalExcluded (runQ 67283729 509 1) 563829572026442930502452945886567273160638189352875759680091715683889951500885240534941623106204454373666999717241224317452621802385481859222116347629051041546235 :=
  replay_one_prime 67283729 509 1 3 2 537 6 563829572026442930502452945886567273160638189352875759680091715683889951500885240534941623106204454373666999717241224317452621802385481859222116347629051041546235
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67283729.2 (lucasChecks_of_half (67283729) (runP 67283729 509) 3 537 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67283729 509) (runQ 67283729 509 1) 2 537 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain7 : intervalExcluded (runQ 116063459 497 3) 563829572026442930502452945886567273160638189352875759680091715683889951500885240534941623106204454373666999717241224317452621802385481859222116347629051041546235 :=
  intervalExcluded_join _ 226896359440349336168169679431290409563754584601109813167116214437719234526815096501134526067324815673079295387584437850467066088339744574665498457031185446993930 _ _ midreplayChain6 rw7 (by decide +kernel)
private theorem smallPrime1303 : IsPrimeNat 1303 :=
  primeNatOfCompact 1303 6 11 [2,3,7,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime31 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime84059137 : IsPrimeNat 84059137 :=
  primeNatOfCompact 84059137 5 27 [2,2,2,2,2,2,2,2,2,2,3,3,7,1303]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1303 PrimeFactors.nil)))))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw8 : intervalExcluded (runQ 84059137 510 1) 1408810954565913964661119511207012467288384345232866770119946999407156940607030506748655716857988230117457476877078003121630830749464202449759185954015421073981435 :=
  replay_one_prime 84059137 510 1 3 2 538 6 1408810954565913964661119511207012467288384345232866770119946999407156940607030506748655716857988230117457476877078003121630830749464202449759185954015421073981435
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime84059137.2 (lucasChecks_of_half (84059137) (runP 84059137 510) 3 538 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 84059137 510) (runQ 84059137 510 1) 2 538 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain8 : intervalExcluded (runQ 116063459 497 3) 1408810954565913964661119511207012467288384345232866770119946999407156940607030506748655716857988230117457476877078003121630830749464202449759185954015421073981435 :=
  intervalExcluded_join _ 563829572026442930502452945886567273160638189352875759680091715683889951500885240534941623106204454373666999717241224317452621802385481859222116347629051041546235 _ _ midreplayChain7 rw8 (by decide +kernel)
private theorem smallPrime89 : IsPrimeNat 89 :=
  primeNatOfCompact 89 3 7 [2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6053 : IsPrimeNat 6053 :=
  primeNatOfCompact 6053 2 13 [2,2,17,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime89 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime217909 : IsPrimeNat 217909 :=
  primeNatOfCompact 217909 2 18 [2,2,3,3,6053]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime6053 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime239 : IsPrimeNat 239 :=
  primeNatOfCompact 239 7 8 [2,7,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime104160503 : IsPrimeNat 104160503 :=
  primeNatOfCompact 104160503 5 27 [2,239,217909]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime239 (PrimeFactors.cons smallPrime217909 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw9 : intervalExcluded (runQ 104160503 509 3) 3491410045275524187544928823869237575447132164984778630493887887323662833549419450244531395599591597451544616086822637148526459679738522836863029841497923749150730 :=
  replay_one_prime 104160503 509 3 3 3 539 24 3491410045275524187544928823869237575447132164984778630493887887323662833549419450244531395599591597451544616086822637148526459679738522836863029841497923749150730
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime104160503.2 (lucasChecks_of_half (104160503) (runP 104160503 509) 3 539 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 104160503 509) (runQ 104160503 509 3) 3 539 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain9 : intervalExcluded (runQ 116063459 497 3) 3491410045275524187544928823869237575447132164984778630493887887323662833549419450244531395599591597451544616086822637148526459679738522836863029841497923749150730 :=
  intervalExcluded_join _ 1408810954565913964661119511207012467288384345232866770119946999407156940607030506748655716857988230117457476877078003121630830749464202449759185954015421073981435 _ _ midreplayChain8 rw9 (by decide +kernel)
private theorem smallPrime1321 : IsPrimeNat 1321 :=
  primeNatOfCompact 1321 13 11 [2,2,2,3,5,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime602377 : IsPrimeNat 602377 :=
  primeNatOfCompact 602377 7 20 [2,2,2,3,19,1321]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime1321 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime130113433 : IsPrimeNat 130113433 :=
  primeNatOfCompact 130113433 5 27 [2,2,2,3,3,3,602377]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime602377 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw10 : intervalExcluded (runQ 130113433 512 1) 8722679593847274007807096150721907401580479617900691980310391522145375073843922198192316128844807059781086524740064271415972493148710308141525540894493198086307835 :=
  replay_one_prime 130113433 512 1 3 2 540 6 8722679593847274007807096150721907401580479617900691980310391522145375073843922198192316128844807059781086524740064271415972493148710308141525540894493198086307835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime130113433.2 (lucasChecks_of_half (130113433) (runP 130113433 512) 3 540 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 130113433 512) (runQ 130113433 512 1) 2 540 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain10 : intervalExcluded (runQ 116063459 497 3) 8722679593847274007807096150721907401580479617900691980310391522145375073843922198192316128844807059781086524740064271415972493148710308141525540894493198086307835 :=
  intervalExcluded_join _ 3491410045275524187544928823869237575447132164984778630493887887323662833549419450244531395599591597451544616086822637148526459679738522836863029841497923749150730 _ _ midreplayChain9 rw10 (by decide +kernel)
private theorem smallPrime241 : IsPrimeNat 241 :=
  primeNatOfCompact 241 7 8 [2,2,2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4494169 : IsPrimeNat 4494169 :=
  primeNatOfCompact 4494169 23 23 [2,2,2,3,3,7,37,241]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime241 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80895043 : IsPrimeNat 80895043 :=
  primeNatOfCompact 80895043 3 27 [2,3,3,4494169]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime4494169 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw11 : intervalExcluded (runQ 80895043 514 1) 21692503980568947598034320678258736906676535593391038955277254902060283624973057517018152476616129479196650356787313822054292141229787573790385154659881604150722555 :=
  replay_one_prime 80895043 514 1 3 2 542 6 21692503980568947598034320678258736906676535593391038955277254902060283624973057517018152476616129479196650356787313822054292141229787573790385154659881604150722555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80895043.2 (lucasChecks_of_half (80895043) (runP 80895043 514) 3 542 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80895043 514) (runQ 80895043 514 1) 2 542 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain11 : intervalExcluded (runQ 116063459 497 3) 21692503980568947598034320678258736906676535593391038955277254902060283624973057517018152476616129479196650356787313822054292141229787573790385154659881604150722555 :=
  intervalExcluded_join _ 8722679593847274007807096150721907401580479617900691980310391522145375073843922198192316128844807059781086524740064271415972493148710308141525540894493198086307835 _ _ midreplayChain10 rw11 (by decide +kernel)
private theorem smallPrime7681 : IsPrimeNat 7681 :=
  primeNatOfCompact 7681 17 13 [2,2,2,2,2,2,2,2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67 : IsPrimeNat 67 :=
  primeNatOfCompact 67 2 7 [2,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime100866893 : IsPrimeNat 100866893 :=
  primeNatOfCompact 100866893 3 27 [2,2,7,7,67,7681]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime7681 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw12 : intervalExcluded (runQ 100866893 513 3) 54096157113362857511393741002934170932597022077342005577790042228912347767707089801581925481306045767285747224251498501498326061837086151700157544235849634409349130 :=
  replay_one_prime 100866893 513 3 3 3 543 24 54096157113362857511393741002934170932597022077342005577790042228912347767707089801581925481306045767285747224251498501498326061837086151700157544235849634409349130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime100866893.2 (lucasChecks_of_half (100866893) (runP 100866893 513) 3 543 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100866893 513) (runQ 100866893 513 3) 3 543 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain12 : intervalExcluded (runQ 116063459 497 3) 54096157113362857511393741002934170932597022077342005577790042228912347767707089801581925481306045767285747224251498501498326061837086151700157544235849634409349130 :=
  intervalExcluded_join _ 21692503980568947598034320678258736906676535593391038955277254902060283624973057517018152476616129479196650356787313822054292141229787573790385154659881604150722555 _ _ midreplayChain11 rw12 (by decide +kernel)
private theorem smallPrime101 : IsPrimeNat 101 :=
  primeNatOfCompact 101 2 7 [2,2,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79 : IsPrimeNat 79 :=
  primeNatOfCompact 79 3 7 [2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime126004369 : IsPrimeNat 126004369 :=
  primeNatOfCompact 126004369 17 27 [2,2,2,2,3,7,47,79,101]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime79 (PrimeFactors.cons smallPrime101 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw13 : intervalExcluded (runQ 126004369 514 3) 135155390230849052300244415095132301872330484059512938700786881291911191054105144832302224716627081847201567350454852733210333542801541856625178859470328294193233930 :=
  replay_one_prime 126004369 514 3 3 3 544 24 135155390230849052300244415095132301872330484059512938700786881291911191054105144832302224716627081847201567350454852733210333542801541856625178859470328294193233930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime126004369.2 (lucasChecks_of_half (126004369) (runP 126004369 514) 3 544 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 126004369 514) (runQ 126004369 514 3) 3 544 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain13 : intervalExcluded (runQ 116063459 497 3) 135155390230849052300244415095132301872330484059512938700786881291911191054105144832302224716627081847201567350454852733210333542801541856625178859470328294193233930 :=
  intervalExcluded_join _ 54096157113362857511393741002934170932597022077342005577790042228912347767707089801581925481306045767285747224251498501498326061837086151700157544235849634409349130 _ _ midreplayChain12 rw13 (by decide +kernel)
private theorem smallPrime281 : IsPrimeNat 281 :=
  primeNatOfCompact 281 3 9 [2,2,2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5059 : IsPrimeNat 5059 :=
  primeNatOfCompact 5059 2 13 [2,3,3,281]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime281 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime41 : IsPrimeNat 41 :=
  primeNatOfCompact 41 6 6 [2,2,2,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime78404383 : IsPrimeNat 78404383 :=
  primeNatOfCompact 78404383 3 27 [2,3,3,3,7,41,5059]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime41 (PrimeFactors.cons smallPrime5059 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw14 : intervalExcluded (runQ 78404383 516 3) 336393890601490096323101117699489751237746887166347295127584569458430122383843166508053205629226910165959060189265580081694462853031992270597271456243387773757685770 :=
  replay_one_prime 78404383 516 3 3 3 546 24 336393890601490096323101117699489751237746887166347295127584569458430122383843166508053205629226910165959060189265580081694462853031992270597271456243387773757685770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime78404383.2 (lucasChecks_of_half (78404383) (runP 78404383 516) 3 546 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78404383 516) (runQ 78404383 516 3) 3 546 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain14 : intervalExcluded (runQ 116063459 497 3) 336393890601490096323101117699489751237746887166347295127584569458430122383843166508053205629226910165959060189265580081694462853031992270597271456243387773757685770 :=
  intervalExcluded_join _ 135155390230849052300244415095132301872330484059512938700786881291911191054105144832302224716627081847201567350454852733210333542801541856625178859470328294193233930 _ _ midreplayChain13 rw14 (by decide +kernel)
private theorem smallPrime181 : IsPrimeNat 181 :=
  primeNatOfCompact 181 2 8 [2,2,3,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime124529 : IsPrimeNat 124529 :=
  primeNatOfCompact 124529 3 17 [2,2,2,2,43,181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime181 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime97381679 : IsPrimeNat 97381679 :=
  primeNatOfCompact 97381679 23 27 [2,17,23,124529]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime124529 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw15 : intervalExcluded (runQ 97381679 519 1) 835631902673487666673311193032484661446136756137280026720769031199545209657835838775257964481561393932358652104761540315019479399037822873391775233477856309553397755 :=
  replay_one_prime 97381679 519 1 3 2 547 6 835631902673487666673311193032484661446136756137280026720769031199545209657835838775257964481561393932358652104761540315019479399037822873391775233477856309553397755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime97381679.2 (lucasChecks_of_half (97381679) (runP 97381679 519) 3 547 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 97381679 519) (runQ 97381679 519 1) 2 547 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain15 : intervalExcluded (runQ 116063459 497 3) 835631902673487666673311193032484661446136756137280026720769031199545209657835838775257964481561393932358652104761540315019479399037822873391775233477856309553397755 :=
  intervalExcluded_join _ 336393890601490096323101117699489751237746887166347295127584569458430122383843166508053205629226910165959060189265580081694462853031992270597271456243387773757685770 _ _ midreplayChain14 rw15 (by decide +kernel)
private theorem smallPrime491 : IsPrimeNat 491 :=
  primeNatOfCompact 491 2 9 [2,5,7,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8839 : IsPrimeNat 8839 :=
  primeNatOfCompact 8839 3 14 [2,3,3,491]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime491 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime127 : IsPrimeNat 127 :=
  primeNatOfCompact 127 3 7 [2,3,3,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime6735319 : IsPrimeNat 6735319 :=
  primeNatOfCompact 6735319 3 23 [2,3,127,8839]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime127 (PrimeFactors.cons smallPrime8839 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime121235743 : IsPrimeNat 121235743 :=
  primeNatOfCompact 121235743 5 27 [2,3,3,6735319]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime6735319 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw16 : intervalExcluded (runQ 121235743 520 1) 2080647112176489864597122437322316060427051049508254094459642393901773756744500239843813112743511136083517166106763864236020014491956827755209412655940885630775459835 :=
  replay_one_prime 121235743 520 1 3 2 548 6 2080647112176489864597122437322316060427051049508254094459642393901773756744500239843813112743511136083517166106763864236020014491956827755209412655940885630775459835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime121235743.2 (lucasChecks_of_half (121235743) (runP 121235743 520) 3 548 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 121235743 520) (runQ 121235743 520 1) 2 548 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain16 : intervalExcluded (runQ 116063459 497 3) 2080647112176489864597122437322316060427051049508254094459642393901773756744500239843813112743511136083517166106763864236020014491956827755209412655940885630775459835 :=
  intervalExcluded_join _ 835631902673487666673311193032484661446136756137280026720769031199545209657835838775257964481561393932358652104761540315019479399037822873391775233477856309553397755 _ _ midreplayChain15 rw16 (by decide +kernel)
private theorem smallPrime22963 : IsPrimeNat 22963 :=
  primeNatOfCompact 22963 3 15 [2,3,43,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime43 (PrimeFactors.cons smallPrime89 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime547 : IsPrimeNat 547 :=
  primeNatOfCompact 547 2 10 [2,3,7,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime75364567 : IsPrimeNat 75364567 :=
  primeNatOfCompact 75364567 5 27 [2,3,547,22963]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime547 (PrimeFactors.cons smallPrime22963 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw17 : intervalExcluded (runQ 75364567 522 1) 5173625031983565646156043665597231975762479137298152501277714707988406346765659371831461382501261161260416313387161223547561685517778409836278707976056362294407331835 :=
  replay_one_prime 75364567 522 1 3 2 550 6 5173625031983565646156043665597231975762479137298152501277714707988406346765659371831461382501261161260416313387161223547561685517778409836278707976056362294407331835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime75364567.2 (lucasChecks_of_half (75364567) (runP 75364567 522) 3 550 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 75364567 522) (runQ 75364567 522 1) 2 550 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain17 : intervalExcluded (runQ 116063459 497 3) 5173625031983565646156043665597231975762479137298152501277714707988406346765659371831461382501261161260416313387161223547561685517778409836278707976056362294407331835 :=
  intervalExcluded_join _ 2080647112176489864597122437322316060427051049508254094459642393901773756744500239843813112743511136083517166106763864236020014491956827755209412655940885630775459835 _ _ midreplayChain16 rw17 (by decide +kernel)
private theorem smallPrime191 : IsPrimeNat 191 :=
  primeNatOfCompact 191 19 8 [2,5,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime19 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4967 : IsPrimeNat 4967 :=
  primeNatOfCompact 4967 5 13 [2,13,191]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime191 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime857 : IsPrimeNat 857 :=
  primeNatOfCompact 857 3 10 [2,2,2,107]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime107 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime93647819 : IsPrimeNat 93647819 :=
  primeNatOfCompact 93647819 2 27 [2,11,857,4967]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime857 (PrimeFactors.cons smallPrime4967 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw18 : intervalExcluded (runQ 93647819 523 1) 12857466574950697098965332686166593565573515024400618780813872272558432709110149979868560620907378728824787881571140750708501904262352726220948050510144443606903029755 :=
  replay_one_prime 93647819 523 1 3 2 551 6 12857466574950697098965332686166593565573515024400618780813872272558432709110149979868560620907378728824787881571140750708501904262352726220948050510144443606903029755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime93647819.2 (lucasChecks_of_half (93647819) (runP 93647819 523) 3 551 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93647819 523) (runQ 93647819 523 1) 2 551 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain18 : intervalExcluded (runQ 116063459 497 3) 12857466574950697098965332686166593565573515024400618780813872272558432709110149979868560620907378728824787881571140750708501904262352726220948050510144443606903029755 :=
  intervalExcluded_join _ 5173625031983565646156043665597231975762479137298152501277714707988406346765659371831461382501261161260416313387161223547561685517778409836278707976056362294407331835 _ _ midreplayChain17 rw18 (by decide +kernel)
private theorem smallPrime11071 : IsPrimeNat 11071 :=
  primeNatOfCompact 11071 3 14 [2,3,3,3,5,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime41 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73 : IsPrimeNat 73 :=
  primeNatOfCompact 73 5 7 [2,2,2,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime293 : IsPrimeNat 293 :=
  primeNatOfCompact 293 2 9 [2,2,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime73 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime587 : IsPrimeNat 587 :=
  primeNatOfCompact 587 2 10 [2,293]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime293 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime116976187 : IsPrimeNat 116976187 :=
  primeNatOfCompact 116976187 3 27 [2,3,3,587,11071]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime587 (PrimeFactors.cons smallPrime11071 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw19 : intervalExcluded (runQ 116976187 524 1) 32120714192344025857749581179551779248153643722158576814697532574654198684707980388590811337786684468601039763029603802266833384402664402945282099388990614557121576955 :=
  replay_one_prime 116976187 524 1 3 2 552 6 32120714192344025857749581179551779248153643722158576814697532574654198684707980388590811337786684468601039763029603802266833384402664402945282099388990614557121576955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime116976187.2 (lucasChecks_of_half (116976187) (runP 116976187 524) 3 552 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 116976187 524) (runQ 116976187 524 1) 2 552 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain19 : intervalExcluded (runQ 116063459 497 3) 32120714192344025857749581179551779248153643722158576814697532574654198684707980388590811337786684468601039763029603802266833384402664402945282099388990614557121576955 :=
  intervalExcluded_join _ 12857466574950697098965332686166593565573515024400618780813872272558432709110149979868560620907378728824787881571140750708501904262352726220948050510144443606903029755 _ _ midreplayChain18 rw19 (by decide +kernel)
private theorem smallPrime353 : IsPrimeNat 353 :=
  primeNatOfCompact 353 3 9 [2,2,2,2,2,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime151 : IsPrimeNat 151 :=
  primeNatOfCompact 151 6 8 [2,3,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime319819 : IsPrimeNat 319819 :=
  primeNatOfCompact 319819 3 19 [2,3,151,353]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime151 (PrimeFactors.cons smallPrime353 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime72918733 : IsPrimeNat 72918733 :=
  primeNatOfCompact 72918733 5 27 [2,2,3,19,319819]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime319819 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw20 : intervalExcluded (runQ 72918733 526 1) 80091575628494187989435411872112441164492950673907927821614491625377123336022994318489441554234967693763726526758440185891168373020886724132030017871082419959428546555 :=
  replay_one_prime 72918733 526 1 3 2 554 6 80091575628494187989435411872112441164492950673907927821614491625377123336022994318489441554234967693763726526758440185891168373020886724132030017871082419959428546555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime72918733.2 (lucasChecks_of_half (72918733) (runP 72918733 526) 3 554 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72918733 526) (runQ 72918733 526 1) 2 554 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain20 : intervalExcluded (runQ 116063459 497 3) 80091575628494187989435411872112441164492950673907927821614491625377123336022994318489441554234967693763726526758440185891168373020886724132030017871082419959428546555 :=
  intervalExcluded_join _ 32120714192344025857749581179551779248153643722158576814697532574654198684707980388590811337786684468601039763029603802266833384402664402945282099388990614557121576955 _ _ midreplayChain19 rw20 (by decide +kernel)
private theorem smallPrime277 : IsPrimeNat 277 :=
  primeNatOfCompact 277 5 9 [2,2,3,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1109 : IsPrimeNat 1109 :=
  primeNatOfCompact 1109 2 11 [2,2,277]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime277 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime59887 : IsPrimeNat 59887 :=
  primeNatOfCompact 59887 3 16 [2,3,3,3,1109]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1109 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime4551413 : IsPrimeNat 4551413 :=
  primeNatOfCompact 4551413 2 23 [2,2,19,59887]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime59887 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime91028261 : IsPrimeNat 91028261 :=
  primeNatOfCompact 91028261 2 27 [2,2,5,4551413]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime4551413 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw21 : intervalExcluded (runQ 91028261 527 1) 199964989797938699271842584388764679048074196423698605506902742949665431144029664608269428146623071318435896866457917671010268163992663865284807593313601729107895255035 :=
  replay_one_prime 91028261 527 1 3 2 555 6 199964989797938699271842584388764679048074196423698605506902742949665431144029664608269428146623071318435896866457917671010268163992663865284807593313601729107895255035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime91028261.2 (lucasChecks_of_half (91028261) (runP 91028261 527) 3 555 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 91028261 527) (runQ 91028261 527 1) 2 555 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain21 : intervalExcluded (runQ 116063459 497 3) 199964989797938699271842584388764679048074196423698605506902742949665431144029664608269428146623071318435896866457917671010268163992663865284807593313601729107895255035 :=
  intervalExcluded_join _ 80091575628494187989435411872112441164492950673907927821614491625377123336022994318489441554234967693763726526758440185891168373020886724132030017871082419959428546555 _ _ midreplayChain20 rw21 (by decide +kernel)
private theorem smallPrime109 : IsPrimeNat 109 :=
  primeNatOfCompact 109 6 7 [2,2,3,3,3]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime9157 : IsPrimeNat 9157 :=
  primeNatOfCompact 9157 6 14 [2,2,3,7,109]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime109 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime36629 : IsPrimeNat 36629 :=
  primeNatOfCompact 36629 2 16 [2,2,9157]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime9157 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73259 : IsPrimeNat 73259 :=
  primeNatOfCompact 73259 2 17 [2,36629]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime36629 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime146519 : IsPrimeNat 146519 :=
  primeNatOfCompact 146519 7 18 [2,73259]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime73259 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime112526593 : IsPrimeNat 112526593 :=
  primeNatOfCompact 112526593 5 27 [2,2,2,2,2,2,2,2,3,146519]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime146519 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw22 : intervalExcluded (runQ 112526593 528 1) 494382267090476445593353186294148293396888523109797484465682666320091986740551935827956515073880158397392861614304275314965763094396799291919031016886265313481499607035 :=
  replay_one_prime 112526593 528 1 3 2 556 6 494382267090476445593353186294148293396888523109797484465682666320091986740551935827956515073880158397392861614304275314965763094396799291919031016886265313481499607035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime112526593.2 (lucasChecks_of_half (112526593) (runP 112526593 528) 3 556 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 112526593 528) (runQ 112526593 528 1) 2 556 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain22 : intervalExcluded (runQ 116063459 497 3) 494382267090476445593353186294148293396888523109797484465682666320091986740551935827956515073880158397392861614304275314965763094396799291919031016886265313481499607035 :=
  intervalExcluded_join _ 199964989797938699271842584388764679048074196423698605506902742949665431144029664608269428146623071318435896866457917671010268163992663865284807593313601729107895255035 _ _ midreplayChain21 rw22 (by decide +kernel)
private theorem smallPrime1483 : IsPrimeNat 1483 :=
  primeNatOfCompact 1483 2 11 [2,3,13,19]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime19 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1296143 : IsPrimeNat 1296143 :=
  primeNatOfCompact 1296143 7 21 [2,19,23,1483]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime1483 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime69991723 : IsPrimeNat 69991723 :=
  primeNatOfCompact 69991723 2 27 [2,3,3,3,1296143]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1296143 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw23 : intervalExcluded (runQ 69991723 528 3) 1230026281674009034219832705901525833004034897648773356847971543472477040888081769598555536435599523811991538472535738305373608707290858015281523981173474409758599413770 :=
  replay_one_prime 69991723 528 3 3 3 558 24 1230026281674009034219832705901525833004034897648773356847971543472477040888081769598555536435599523811991538472535738305373608707290858015281523981173474409758599413770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime69991723.2 (lucasChecks_of_half (69991723) (runP 69991723 528) 3 558 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69991723 528) (runQ 69991723 528 3) 3 558 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain23 : intervalExcluded (runQ 116063459 497 3) 1230026281674009034219832705901525833004034897648773356847971543472477040888081769598555536435599523811991538472535738305373608707290858015281523981173474409758599413770 :=
  intervalExcluded_join _ 494382267090476445593353186294148293396888523109797484465682666320091986740551935827956515073880158397392861614304275314965763094396799291919031016886265313481499607035 _ _ midreplayChain22 rw23 (by decide +kernel)
private theorem smallPrime42667 : IsPrimeNat 42667 :=
  primeNatOfCompact 42667 7 16 [2,3,13,547]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime547 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime170669 : IsPrimeNat 170669 :=
  primeNatOfCompact 170669 2 18 [2,2,42667]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime42667 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime341339 : IsPrimeNat 341339 :=
  primeNatOfCompact 341339 2 19 [2,170669]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime170669 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime682679 : IsPrimeNat 682679 :=
  primeNatOfCompact 682679 7 20 [2,341339]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime341339 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime87382913 : IsPrimeNat 87382913 :=
  primeNatOfCompact 87382913 3 27 [2,2,2,2,2,2,2,682679]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime682679 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw24 : intervalExcluded (runQ 87382913 529 3) 3071314005492718783289437358595890500728039231444742881902314409654729578765211766817531363416223466654898178834138525486198689012563371575941860455536874045968608133130 :=
  replay_one_prime 87382913 529 3 3 3 559 24 3071314005492718783289437358595890500728039231444742881902314409654729578765211766817531363416223466654898178834138525486198689012563371575941860455536874045968608133130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime87382913.2 (lucasChecks_of_half (87382913) (runP 87382913 529) 3 559 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 87382913 529) (runQ 87382913 529 3) 3 559 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain24 : intervalExcluded (runQ 116063459 497 3) 3071314005492718783289437358595890500728039231444742881902314409654729578765211766817531363416223466654898178834138525486198689012563371575941860455536874045968608133130 :=
  intervalExcluded_join _ 1230026281674009034219832705901525833004034897648773356847971543472477040888081769598555536435599523811991538472535738305373608707290858015281523981173474409758599413770 _ _ midreplayChain23 rw24 (by decide +kernel)
private theorem smallPrime59 : IsPrimeNat 59 :=
  primeNatOfCompact 59 2 6 [2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime62423 : IsPrimeNat 62423 :=
  primeNatOfCompact 62423 5 16 [2,23,23,59]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime59 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1498153 : IsPrimeNat 1498153 :=
  primeNatOfCompact 1498153 5 21 [2,2,2,3,62423]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime62423 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime107867017 : IsPrimeNat 107867017 :=
  primeNatOfCompact 107867017 5 27 [2,2,2,3,3,1498153]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime1498153 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw25 : intervalExcluded (runQ 107867017 530 3) 7582568918086335491546294765433100559881081560073810196800968188496340917430160211296839954869688419598985787749398111939223798892945727624334003439986573504212537180170 :=
  replay_one_prime 107867017 530 3 3 3 560 24 7582568918086335491546294765433100559881081560073810196800968188496340917430160211296839954869688419598985787749398111939223798892945727624334003439986573504212537180170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime107867017.2 (lucasChecks_of_half (107867017) (runP 107867017 530) 3 560 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 107867017 530) (runQ 107867017 530 3) 3 560 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain25 : intervalExcluded (runQ 116063459 497 3) 7582568918086335491546294765433100559881081560073810196800968188496340917430160211296839954869688419598985787749398111939223798892945727624334003439986573504212537180170 :=
  intervalExcluded_join _ 3071314005492718783289437358595890500728039231444742881902314409654729578765211766817531363416223466654898178834138525486198689012563371575941860455536874045968608133130 _ _ midreplayChain24 rw25 (by decide +kernel)
private theorem smallPrime83 : IsPrimeNat 83 :=
  primeNatOfCompact 83 2 7 [2,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime41 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime66356011 : IsPrimeNat 66356011 :=
  primeNatOfCompact 66356011 2 26 [2,3,3,3,3,3,5,7,47,83]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime83 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw26 : intervalExcluded (runQ 66356011 532 3) 18658123327422504947058519008245912298309879346794392589194793805283899577078164781828552329784833053739973787195495592845340878604331647537571600777197237643007617925130 :=
  replay_one_prime 66356011 532 3 3 3 561 24 18658123327422504947058519008245912298309879346794392589194793805283899577078164781828552329784833053739973787195495592845340878604331647537571600777197237643007617925130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime66356011.2 (lucasChecks_of_half (66356011) (runP 66356011 532) 3 561 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 66356011 532) (runQ 66356011 532 3) 3 561 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain26 : intervalExcluded (runQ 116063459 497 3) 18658123327422504947058519008245912298309879346794392589194793805283899577078164781828552329784833053739973787195495592845340878604331647537571600777197237643007617925130 :=
  intervalExcluded_join _ 7582568918086335491546294765433100559881081560073810196800968188496340917430160211296839954869688419598985787749398111939223798892945727624334003439986573504212537180170 _ _ midreplayChain25 rw26 (by decide +kernel)
private theorem smallPrime157 : IsPrimeNat 157 :=
  primeNatOfCompact 157 5 8 [2,2,3,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime25121 : IsPrimeNat 25121 :=
  primeNatOfCompact 25121 3 15 [2,2,2,2,2,5,157]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime157 PrimeFactors.nil))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime409 : IsPrimeNat 409 :=
  primeNatOfCompact 409 21 9 [2,2,2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime82195913 : IsPrimeNat 82195913 :=
  primeNatOfCompact 82195913 3 27 [2,2,2,409,25121]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime409 (PrimeFactors.cons smallPrime25121 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw27 : intervalExcluded (runQ 82195913 533 3) 46224040856346555577926214832613349523903987834036880913450328160083473068875512321162393809806965231973790890914207297403668864697282828654208871258196534120924756049930 :=
  replay_one_prime 82195913 533 3 3 3 563 24 46224040856346555577926214832613349523903987834036880913450328160083473068875512321162393809806965231973790890914207297403668864697282828654208871258196534120924756049930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime82195913.2 (lucasChecks_of_half (82195913) (runP 82195913 533) 3 563 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 82195913 533) (runQ 82195913 533 3) 3 563 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain27 : intervalExcluded (runQ 116063459 497 3) 46224040856346555577926214832613349523903987834036880913450328160083473068875512321162393809806965231973790890914207297403668864697282828654208871258196534120924756049930 :=
  intervalExcluded_join _ 18658123327422504947058519008245912298309879346794392589194793805283899577078164781828552329784833053739973787195495592845340878604331647537571600777197237643007617925130 _ _ midreplayChain26 rw27 (by decide +kernel)
private theorem smallPrime102718639 : IsPrimeNat 102718639 :=
  primeNatOfCompact 102718639 6 27 [2,3,3,3,11,29,67,89]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime29 (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime89 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw28 : intervalExcluded (runQ 102718639 534 3) 115530575488450689788005377591648773980446341583548716910892990572588407893906985036045088765554470362745823724478973531279422600692568234078269484697327118427857900011530 :=
  replay_one_prime 102718639 534 3 3 3 564 24 115530575488450689788005377591648773980446341583548716910892990572588407893906985036045088765554470362745823724478973531279422600692568234078269484697327118427857900011530
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime102718639.2 (lucasChecks_of_half (102718639) (runP 102718639 534) 3 564 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 102718639 534) (runQ 102718639 534 3) 3 564 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain28 : intervalExcluded (runQ 116063459 497 3) 115530575488450689788005377591648773980446341583548716910892990572588407893906985036045088765554470362745823724478973531279422600692568234078269484697327118427857900011530 :=
  intervalExcluded_join _ 46224040856346555577926214832613349523903987834036880913450328160083473068875512321162393809806965231973790890914207297403668864697282828654208871258196534120924756049930 _ _ midreplayChain27 rw28 (by decide +kernel)
private theorem smallPrime251 : IsPrimeNat 251 :=
  primeNatOfCompact 251 6 8 [2,5,5,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime503 : IsPrimeNat 503 :=
  primeNatOfCompact 503 5 9 [2,251]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime251 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime12796321 : IsPrimeNat 12796321 :=
  primeNatOfCompact 12796321 13 24 [2,2,2,2,2,3,5,53,503]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime503 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime127963211 : IsPrimeNat 127963211 :=
  primeNatOfCompact 127963211 2 27 [2,5,12796321]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime12796321 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw29 : intervalExcluded (runQ 127963211 535 3) 287847727580970843674010856041323209174357636927680059912940784798777196716597562016788020316748476837223094060354688987779985173101677390200915504442876062472088804392970 :=
  replay_one_prime 127963211 535 3 3 3 565 24 287847727580970843674010856041323209174357636927680059912940784798777196716597562016788020316748476837223094060354688987779985173101677390200915504442876062472088804392970
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime127963211.2 (lucasChecks_of_half (127963211) (runP 127963211 535) 3 565 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 127963211 535) (runQ 127963211 535 3) 3 565 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain29 : intervalExcluded (runQ 116063459 497 3) 287847727580970843674010856041323209174357636927680059912940784798777196716597562016788020316748476837223094060354688987779985173101677390200915504442876062472088804392970 :=
  intervalExcluded_join _ 115530575488450689788005377591648773980446341583548716910892990572588407893906985036045088765554470362745823724478973531279422600692568234078269484697327118427857900011530 _ _ midreplayChain28 rw29 (by decide +kernel)
private theorem smallPrime13033 : IsPrimeNat 13033 :=
  primeNatOfCompact 13033 5 14 [2,2,2,3,3,181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime181 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1531 : IsPrimeNat 1531 :=
  primeNatOfCompact 1531 2 11 [2,3,3,5,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime79814093 : IsPrimeNat 79814093 :=
  primeNatOfCompact 79814093 2 27 [2,2,1531,13033]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1531 (PrimeFactors.cons smallPrime13033 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw30 : intervalExcluded (runQ 79814093 537 3) 718153447993307137229807843665060341760277761363962352465101167285418915129218270660031705982959505068827005007897051281613982010643930392696793416874968016787922139217930 :=
  replay_one_prime 79814093 537 3 3 3 567 24 718153447993307137229807843665060341760277761363962352465101167285418915129218270660031705982959505068827005007897051281613982010643930392696793416874968016787922139217930
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime79814093.2 (lucasChecks_of_half (79814093) (runP 79814093 537) 3 567 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 79814093 537) (runQ 79814093 537 3) 3 567 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain30 : intervalExcluded (runQ 116063459 497 3) 718153447993307137229807843665060341760277761363962352465101167285418915129218270660031705982959505068827005007897051281613982010643930392696793416874968016787922139217930 :=
  intervalExcluded_join _ 287847727580970843674010856041323209174357636927680059912940784798777196716597562016788020316748476837223094060354688987779985173101677390200915504442876062472088804392970 _ _ midreplayChain29 rw30 (by decide +kernel)
private theorem smallPrime37201 : IsPrimeNat 37201 :=
  primeNatOfCompact 37201 7 16 [2,2,2,2,3,5,5,31]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime31 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5505749 : IsPrimeNat 5505749 :=
  primeNatOfCompact 5505749 2 23 [2,2,37,37201]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime37201 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime99103483 : IsPrimeNat 99103483 :=
  primeNatOfCompact 99103483 2 27 [2,3,3,5505749]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5505749 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw31 : intervalExcluded (runQ 99103483 540 1) 1783432107023908621958102780869212289955205710315131935663671868709970045099351706963477012846421135181650461673254629039950613201960625543306242684328450765638232744919035 :=
  replay_one_prime 99103483 540 1 3 2 568 6 1783432107023908621958102780869212289955205710315131935663671868709970045099351706963477012846421135181650461673254629039950613201960625543306242684328450765638232744919035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime99103483.2 (lucasChecks_of_half (99103483) (runP 99103483 540) 3 568 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 99103483 540) (runQ 99103483 540 1) 2 568 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain31 : intervalExcluded (runQ 116063459 497 3) 1783432107023908621958102780869212289955205710315131935663671868709970045099351706963477012846421135181650461673254629039950613201960625543306242684328450765638232744919035 :=
  intervalExcluded_join _ 718153447993307137229807843665060341760277761363962352465101167285418915129218270660031705982959505068827005007897051281613982010643930392696793416874968016787922139217930 _ _ midreplayChain30 rw31 (by decide +kernel)
private theorem smallPrime397 : IsPrimeNat 397 :=
  primeNatOfCompact 397 5 9 [2,2,3,3,11]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2383 : IsPrimeNat 2383 :=
  primeNatOfCompact 2383 5 12 [2,3,397]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime397 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime109619 : IsPrimeNat 109619 :=
  primeNatOfCompact 109619 2 17 [2,23,2383]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime2383 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime30912559 : IsPrimeNat 30912559 :=
  primeNatOfCompact 30912559 3 25 [2,3,47,109619]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime109619 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime123650237 : IsPrimeNat 123650237 :=
  primeNatOfCompact 123650237 2 27 [2,2,30912559]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime30912559 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw32 : intervalExcluded (runQ 123650237 539 3) 4450334055502684315776526500583983827415508806369992233897203771460195406844288754460597171595109688869766921048725430611494770384967402469559433577056603005849934359429130 :=
  replay_one_prime 123650237 539 3 3 3 569 24 4450334055502684315776526500583983827415508806369992233897203771460195406844288754460597171595109688869766921048725430611494770384967402469559433577056603005849934359429130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime123650237.2 (lucasChecks_of_half (123650237) (runP 123650237 539) 3 569 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 123650237 539) (runQ 123650237 539 3) 3 569 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain32 : intervalExcluded (runQ 116063459 497 3) 4450334055502684315776526500583983827415508806369992233897203771460195406844288754460597171595109688869766921048725430611494770384967402469559433577056603005849934359429130 :=
  intervalExcluded_join _ 1783432107023908621958102780869212289955205710315131935663671868709970045099351706963477012846421135181650461673254629039950613201960625543306242684328450765638232744919035 _ _ midreplayChain31 rw32 (by decide +kernel)
private theorem smallPrime11939 : IsPrimeNat 11939 :=
  primeNatOfCompact 11939 2 14 [2,47,127]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime47 (PrimeFactors.cons smallPrime127 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime23879 : IsPrimeNat 23879 :=
  primeNatOfCompact 23879 7 15 [2,11939]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11939 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime191033 : IsPrimeNat 191033 :=
  primeNatOfCompact 191033 3 18 [2,2,2,23879]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime23879 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime77177333 : IsPrimeNat 77177333 :=
  primeNatOfCompact 77177333 2 27 [2,2,101,191033]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime101 (PrimeFactors.cons smallPrime191033 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw33 : intervalExcluded (runQ 77177333 541 3) 11110853377912123203858061002144130603326259779466477264993786732130222998572729055138349416703630632893276065396047458732221452086959361494413011710373951326313473449656330 :=
  replay_one_prime 77177333 541 3 3 3 571 24 11110853377912123203858061002144130603326259779466477264993786732130222998572729055138349416703630632893276065396047458732221452086959361494413011710373951326313473449656330
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime77177333.2 (lucasChecks_of_half (77177333) (runP 77177333 541) 3 571 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 77177333 541) (runQ 77177333 541 3) 3 571 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain33 : intervalExcluded (runQ 116063459 497 3) 11110853377912123203858061002144130603326259779466477264993786732130222998572729055138349416703630632893276065396047458732221452086959361494413011710373951326313473449656330 :=
  intervalExcluded_join _ 4450334055502684315776526500583983827415508806369992233897203771460195406844288754460597171595109688869766921048725430611494770384967402469559433577056603005849934359429130 _ _ midreplayChain32 rw33 (by decide +kernel)
private theorem smallPrime563 : IsPrimeNat 563 :=
  primeNatOfCompact 563 2 10 [2,281]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime281 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime383 : IsPrimeNat 383 :=
  primeNatOfCompact 383 5 9 [2,191]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime191 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime95739277 : IsPrimeNat 95739277 :=
  primeNatOfCompact 95739277 5 27 [2,2,3,37,383,563]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime383 (PrimeFactors.cons smallPrime563 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw34 : intervalExcluded (runQ 95739277 542 3) 27566256254393098685394955821216950157011253716173373834709798827237013223354715085991341735754909283228397349839033757663282260004906632310208005776611521406536373145436170 :=
  replay_one_prime 95739277 542 3 3 3 572 24 27566256254393098685394955821216950157011253716173373834709798827237013223354715085991341735754909283228397349839033757663282260004906632310208005776611521406536373145436170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime95739277.2 (lucasChecks_of_half (95739277) (runP 95739277 542) 3 572 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95739277 542) (runQ 95739277 542 3) 3 572 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain34 : intervalExcluded (runQ 116063459 497 3) 27566256254393098685394955821216950157011253716173373834709798827237013223354715085991341735754909283228397349839033757663282260004906632310208005776611521406536373145436170 :=
  intervalExcluded_join _ 11110853377912123203858061002144130603326259779466477264993786732130222998572729055138349416703630632893276065396047458732221452086959361494413011710373951326313473449656330 _ _ midreplayChain33 rw34 (by decide +kernel)
private theorem smallPrime593 : IsPrimeNat 593 :=
  primeNatOfCompact 593 3 10 [2,2,2,2,37]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime37 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime3559 : IsPrimeNat 3559 :=
  primeNatOfCompact 3559 3 12 [2,3,593]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime593 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime42709 : IsPrimeNat 42709 :=
  primeNatOfCompact 42709 6 16 [2,2,3,3559]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3559 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime119585201 : IsPrimeNat 119585201 :=
  primeNatOfCompact 119585201 3 27 [2,2,2,2,5,5,7,42709]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime42709 PrimeFactors.nil)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw35 : intervalExcluded (runQ 119585201 545 1) 68864449331471467855471512622063127740836654425760701344588429875540056584186059768469045065588696964394954141723217098369123873421793661781033059662759932609820207779676155 :=
  replay_one_prime 119585201 545 1 3 2 573 6 68864449331471467855471512622063127740836654425760701344588429875540056584186059768469045065588696964394954141723217098369123873421793661781033059662759932609820207779676155
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime119585201.2 (lucasChecks_of_half (119585201) (runP 119585201 545) 3 573 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 119585201 545) (runQ 119585201 545 1) 2 573 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain35 : intervalExcluded (runQ 116063459 497 3) 68864449331471467855471512622063127740836654425760701344588429875540056584186059768469045065588696964394954141723217098369123873421793661781033059662759932609820207779676155 :=
  intervalExcluded_join _ 27566256254393098685394955821216950157011253716173373834709798827237013223354715085991341735754909283228397349839033757663282260004906632310208005776611521406536373145436170 _ _ midreplayChain34 rw35 (by decide +kernel)
private theorem smallPrime2677 : IsPrimeNat 2677 :=
  primeNatOfCompact 2677 2 12 [2,2,3,223]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime223 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime283763 : IsPrimeNat 283763 :=
  primeNatOfCompact 283763 2 19 [2,53,2677]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime53 (PrimeFactors.cons smallPrime2677 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime73778381 : IsPrimeNat 73778381 :=
  primeNatOfCompact 73778381 2 27 [2,2,5,13,283763]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime283763 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw36 : intervalExcluded (runQ 73778381 547 1) 169944358922221395808674693547636632546701692594524609734218115084303010886092425181837708950463623803506400801068470257592883914440512299921332093572174831888157787386019835 :=
  replay_one_prime 73778381 547 1 3 2 575 6 169944358922221395808674693547636632546701692594524609734218115084303010886092425181837708950463623803506400801068470257592883914440512299921332093572174831888157787386019835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime73778381.2 (lucasChecks_of_half (73778381) (runP 73778381 547) 3 575 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 73778381 547) (runQ 73778381 547 1) 2 575 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain36 : intervalExcluded (runQ 116063459 497 3) 169944358922221395808674693547636632546701692594524609734218115084303010886092425181837708950463623803506400801068470257592883914440512299921332093572174831888157787386019835 :=
  intervalExcluded_join _ 68864449331471467855471512622063127740836654425760701344588429875540056584186059768469045065588696964394954141723217098369123873421793661781033059662759932609820207779676155 _ _ midreplayChain35 rw36 (by decide +kernel)
private theorem smallPrime2549 : IsPrimeNat 2549 :=
  primeNatOfCompact 2549 2 12 [2,2,7,7,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime5099 : IsPrimeNat 5099 :=
  primeNatOfCompact 5099 2 13 [2,2549]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime2549 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime137 : IsPrimeNat 137 :=
  primeNatOfCompact 137 3 8 [2,2,2,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime92210317 : IsPrimeNat 92210317 :=
  primeNatOfCompact 92210317 2 27 [2,2,3,11,137,5099]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime137 (PrimeFactors.cons smallPrime5099 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw37 : intervalExcluded (runQ 92210317 548 1) 424802577562113032859866221296057675430527009763948784072492405033015358736620512648984199988774165372104625863112327747005223188477408221200872038939534431579048559519989755 :=
  replay_one_prime 92210317 548 1 3 2 576 6 424802577562113032859866221296057675430527009763948784072492405033015358736620512648984199988774165372104625863112327747005223188477408221200872038939534431579048559519989755
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime92210317.2 (lucasChecks_of_half (92210317) (runP 92210317 548) 3 576 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 92210317 548) (runQ 92210317 548 1) 2 576 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain37 : intervalExcluded (runQ 116063459 497 3) 424802577562113032859866221296057675430527009763948784072492405033015358736620512648984199988774165372104625863112327747005223188477408221200872038939534431579048559519989755 :=
  intervalExcluded_join _ 169944358922221395808674693547636632546701692594524609734218115084303010886092425181837708950463623803506400801068470257592883914440512299921332093572174831888157787386019835 _ _ midreplayChain36 rw37 (by decide +kernel)
private theorem smallPrime233 : IsPrimeNat 233 :=
  primeNatOfCompact 233 3 8 [2,2,2,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime467 : IsPrimeNat 467 :=
  primeNatOfCompact 467 2 9 [2,233]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime233 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime173 : IsPrimeNat 173 :=
  primeNatOfCompact 173 2 8 [2,2,43]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime43 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime71 : IsPrimeNat 71 :=
  primeNatOfCompact 71 7 7 [2,5,7]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime7 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime114723221 : IsPrimeNat 114723221 :=
  primeNatOfCompact 114723221 2 27 [2,2,5,71,173,467]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime71 (PrimeFactors.cons smallPrime173 (PrimeFactors.cons smallPrime467 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw38 : intervalExcluded (runQ 114723221 547 3) 1057033997335199155551383573189159107373258900901916521723481900694997790686167923395441961246491237918084724250891607366323495189936682613682903363535358288187048893098229770 :=
  replay_one_prime 114723221 547 3 3 3 577 24 1057033997335199155551383573189159107373258900901916521723481900694997790686167923395441961246491237918084724250891607366323495189936682613682903363535358288187048893098229770
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime114723221.2 (lucasChecks_of_half (114723221) (runP 114723221 547) 3 577 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 114723221 547) (runQ 114723221 547 3) 3 577 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain38 : intervalExcluded (runQ 116063459 497 3) 1057033997335199155551383573189159107373258900901916521723481900694997790686167923395441961246491237918084724250891607366323495189936682613682903363535358288187048893098229770 :=
  intervalExcluded_join _ 424802577562113032859866221296057675430527009763948784072492405033015358736620512648984199988774165372104625863112327747005223188477408221200872038939534431579048559519989755 _ _ midreplayChain37 rw38 (by decide +kernel)
private theorem smallPrime509 : IsPrimeNat 509 :=
  primeNatOfCompact 509 2 9 [2,2,127]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime127 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1019 : IsPrimeNat 1019 :=
  primeNatOfCompact 1019 2 10 [2,509]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime509 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2039 : IsPrimeNat 2039 :=
  primeNatOfCompact 2039 7 11 [2,1019]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1019 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime85639 : IsPrimeNat 85639 :=
  primeNatOfCompact 85639 3 17 [2,3,7,2039]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime2039 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2055337 : IsPrimeNat 2055337 :=
  primeNatOfCompact 2055337 5 21 [2,2,2,3,85639]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime85639 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime69881459 : IsPrimeNat 69881459 :=
  primeNatOfCompact 69881459 2 27 [2,17,2055337]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime17 (PrimeFactors.cons smallPrime2055337 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw39 : intervalExcluded (runQ 69881459 549 3) 2575488285719796135971413618628846601382678737019154733608538058067932371422034100868688761858465125780660674311610814121539816593966011420271913404518453514001439745281884170 :=
  replay_one_prime 69881459 549 3 3 3 579 24 2575488285719796135971413618628846601382678737019154733608538058067932371422034100868688761858465125780660674311610814121539816593966011420271913404518453514001439745281884170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime69881459.2 (lucasChecks_of_half (69881459) (runP 69881459 549) 3 579 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69881459 549) (runQ 69881459 549 3) 3 579 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain39 : intervalExcluded (runQ 116063459 497 3) 2575488285719796135971413618628846601382678737019154733608538058067932371422034100868688761858465125780660674311610814121539816593966011420271913404518453514001439745281884170 :=
  intervalExcluded_join _ 1057033997335199155551383573189159107373258900901916521723481900694997790686167923395441961246491237918084724250891607366323495189936682613682903363535358288187048893098229770 _ _ midreplayChain38 rw39 (by decide +kernel)
private theorem smallPrime61 : IsPrimeNat 61 :=
  primeNatOfCompact 61 2 6 [2,2,3,5]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime54413 : IsPrimeNat 54413 :=
  primeNatOfCompact 54413 2 16 [2,2,61,223]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime223 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime108827 : IsPrimeNat 108827 :=
  primeNatOfCompact 108827 2 17 [2,54413]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime54413 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime86843947 : IsPrimeNat 86843947 :=
  primeNatOfCompact 86843947 7 27 [2,3,7,19,108827]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime19 (PrimeFactors.cons smallPrime108827 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw40 : intervalExcluded (runQ 86843947 552 1) 6401285015648309016647927680252977171573005622441809970518760859367130307435608752474188061652581320165167966081011303046716737573441470807971790437019643150035112780428738555 :=
  replay_one_prime 86843947 552 1 3 2 580 6 6401285015648309016647927680252977171573005622441809970518760859367130307435608752474188061652581320165167966081011303046716737573441470807971790437019643150035112780428738555
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime86843947.2 (lucasChecks_of_half (86843947) (runP 86843947 552) 3 580 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 86843947 552) (runQ 86843947 552 1) 2 580 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain40 : intervalExcluded (runQ 116063459 497 3) 6401285015648309016647927680252977171573005622441809970518760859367130307435608752474188061652581320165167966081011303046716737573441470807971790437019643150035112780428738555 :=
  intervalExcluded_join _ 2575488285719796135971413618628846601382678737019154733608538058067932371422034100868688761858465125780660674311610814121539816593966011420271913404518453514001439745281884170 _ _ midreplayChain39 rw40 (by decide +kernel)
private theorem smallPrime1811 : IsPrimeNat 1811 :=
  primeNatOfCompact 1811 6 11 [2,5,181]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime181 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime47087 : IsPrimeNat 47087 :=
  primeNatOfCompact 47087 5 16 [2,13,1811]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime1811 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime108017579 : IsPrimeNat 108017579 :=
  primeNatOfCompact 108017579 2 27 [2,31,37,47087]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime31 (PrimeFactors.cons smallPrime37 (PrimeFactors.cons smallPrime47087 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw41 : intervalExcluded (runQ 108017579 553 1) 15923995483054390778028083946668446601478942201683955737145340068635915131464951859764551107065978318670046717808092228390809226841370587978371980336228012034292422188822691835 :=
  replay_one_prime 108017579 553 1 3 2 581 6 15923995483054390778028083946668446601478942201683955737145340068635915131464951859764551107065978318670046717808092228390809226841370587978371980336228012034292422188822691835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime108017579.2 (lucasChecks_of_half (108017579) (runP 108017579 553) 3 581 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 108017579 553) (runQ 108017579 553 1) 2 581 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain41 : intervalExcluded (runQ 116063459 497 3) 15923995483054390778028083946668446601478942201683955737145340068635915131464951859764551107065978318670046717808092228390809226841370587978371980336228012034292422188822691835 :=
  intervalExcluded_join _ 6401285015648309016647927680252977171573005622441809970518760859367130307435608752474188061652581320165167966081011303046716737573441470807971790437019643150035112780428738555 _ _ midreplayChain40 rw41 (by decide +kernel)
private theorem smallPrime1951 : IsPrimeNat 1951 :=
  primeNatOfCompact 1951 3 11 [2,3,5,5,13]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime1231 : IsPrimeNat 1231 :=
  primeNatOfCompact 1231 3 11 [2,3,5,41]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime41 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime67247069 : IsPrimeNat 67247069 :=
  primeNatOfCompact 67247069 2 27 [2,2,7,1231,1951]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime1231 (PrimeFactors.cons smallPrime1951 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw42 : intervalExcluded (runQ 67247069 555 1) 39654361185215860000084550871091282234069324152641965347094422348570657030695631080391649661057196312393138152658070843856276654496701874214461002475790290578643421775223848955 :=
  replay_one_prime 67247069 555 1 3 2 583 6 39654361185215860000084550871091282234069324152641965347094422348570657030695631080391649661057196312393138152658070843856276654496701874214461002475790290578643421775223848955
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime67247069.2 (lucasChecks_of_half (67247069) (runP 67247069 555) 3 583 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67247069 555) (runQ 67247069 555 1) 2 583 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain42 : intervalExcluded (runQ 116063459 497 3) 39654361185215860000084550871091282234069324152641965347094422348570657030695631080391649661057196312393138152658070843856276654496701874214461002475790290578643421775223848955 :=
  intervalExcluded_join _ 15923995483054390778028083946668446601478942201683955737145340068635915131464951859764551107065978318670046717808092228390809226841370587978371980336228012034292422188822691835 _ _ midreplayChain41 rw42 (by decide +kernel)
private theorem smallPrime22273 : IsPrimeNat 22273 :=
  primeNatOfCompact 22273 5 15 [2,2,2,2,2,2,2,2,3,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime83390113 : IsPrimeNat 83390113 :=
  primeNatOfCompact 83390113 10 27 [2,2,2,2,2,3,3,13,22273]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime22273 PrimeFactors.nil))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw43 : intervalExcluded (runQ 83390113 556 1) 98347235332381980686748762438837310777483354432070273243768828090248289580441138465088247920276534281476181243669304844533232101989216137228395463021575917179555002718187683835 :=
  replay_one_prime 83390113 556 1 3 2 584 6 98347235332381980686748762438837310777483354432070273243768828090248289580441138465088247920276534281476181243669304844533232101989216137228395463021575917179555002718187683835
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime83390113.2 (lucasChecks_of_half (83390113) (runP 83390113 556) 3 584 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83390113 556) (runQ 83390113 556 1) 2 584 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain43 : intervalExcluded (runQ 116063459 497 3) 98347235332381980686748762438837310777483354432070273243768828090248289580441138465088247920276534281476181243669304844533232101989216137228395463021575917179555002718187683835 :=
  intervalExcluded_join _ 39654361185215860000084550871091282234069324152641965347094422348570657030695631080391649661057196312393138152658070843856276654496701874214461002475790290578643421775223848955 _ _ midreplayChain42 rw43 (by decide +kernel)
private theorem smallPrime523 : IsPrimeNat 523 :=
  primeNatOfCompact 523 2 10 [2,3,3,29]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime29 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime8369 : IsPrimeNat 8369 :=
  primeNatOfCompact 8369 3 14 [2,2,2,2,523]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime523 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103 : IsPrimeNat 103 :=
  primeNatOfCompact 103 5 7 [2,3,17]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime17 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime619 : IsPrimeNat 619 :=
  primeNatOfCompact 619 2 10 [2,3,103]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime103 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime103608221 : IsPrimeNat 103608221 :=
  primeNatOfCompact 103608221 2 27 [2,2,5,619,8369]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime619 (PrimeFactors.cons smallPrime8369 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw44 : intervalExcluded (runQ 103608221 555 3) 244383458097878838739801145256621851035965791527810169960335408435900614062541029332397330485133208656265051290436413900740720988522781955283498047499630211447657623471060418570 :=
  replay_one_prime 103608221 555 3 3 3 585 24 244383458097878838739801145256621851035965791527810169960335408435900614062541029332397330485133208656265051290436413900740720988522781955283498047499630211447657623471060418570
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime103608221.2 (lucasChecks_of_half (103608221) (runP 103608221 555) 3 585 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 103608221 555) (runQ 103608221 555 3) 3 585 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain44 : intervalExcluded (runQ 116063459 497 3) 244383458097878838739801145256621851035965791527810169960335408435900614062541029332397330485133208656265051290436413900740720988522781955283498047499630211447657623471060418570 :=
  intervalExcluded_join _ 98347235332381980686748762438837310777483354432070273243768828090248289580441138465088247920276534281476181243669304844533232101989216137228395463021575917179555002718187683835 _ _ midreplayChain43 rw44 (by decide +kernel)
private theorem smallPrime1013 : IsPrimeNat 1013 :=
  primeNatOfCompact 1013 3 10 [2,2,11,23]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime23 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime2027 : IsPrimeNat 2027 :=
  primeNatOfCompact 2027 2 11 [2,1013]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime1013 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime479 : IsPrimeNat 479 :=
  primeNatOfCompact 479 13 9 [2,239]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime239 PrimeFactors.nil)) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime128163157 : IsPrimeNat 128163157 :=
  primeNatOfCompact 128163157 2 27 [2,2,3,11,479,2027]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime11 (PrimeFactors.cons smallPrime479 (PrimeFactors.cons smallPrime2027 PrimeFactors.nil)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw45 : intervalExcluded (runQ 128163157 558 1) 604603673455629876636658327109085901281001560411079825003908728903461335109573086121605046251050166896054644199503333104766183377383547620449268012639432622469395382807864279035 :=
  replay_one_prime 128163157 558 1 3 2 586 6 604603673455629876636658327109085901281001560411079825003908728903461335109573086121605046251050166896054644199503333104766183377383547620449268012639432622469395382807864279035
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime128163157.2 (lucasChecks_of_half (128163157) (runP 128163157 558) 3 586 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 128163157 558) (runQ 128163157 558 1) 2 586 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain45 : intervalExcluded (runQ 116063459 497 3) 604603673455629876636658327109085901281001560411079825003908728903461335109573086121605046251050166896054644199503333104766183377383547620449268012639432622469395382807864279035 :=
  intervalExcluded_join _ 244383458097878838739801145256621851035965791527810169960335408435900614062541029332397330485133208656265051290436413900740720988522781955283498047499630211447657623471060418570 _ _ midreplayChain44 rw45 (by decide +kernel)
private theorem smallPrime8663 : IsPrimeNat 8663 :=
  primeNatOfCompact 8663 5 14 [2,61,71]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime61 (PrimeFactors.cons smallPrime71 PrimeFactors.nil))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime80098099 : IsPrimeNat 80098099 :=
  primeNatOfCompact 80098099 3 27 [2,3,23,67,8663]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime23 (PrimeFactors.cons smallPrime67 (PrimeFactors.cons smallPrime8663 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw46 : intervalExcluded (runQ 80098099 558 3) 1511436079628179382822189553709509397316418783440584333298398907407488642380392077885654674799129522753772602542916252472012346824877972014186881921266234897705687940951305093130 :=
  replay_one_prime 80098099 558 3 3 3 588 24 1511436079628179382822189553709509397316418783440584333298398907407488642380392077885654674799129522753772602542916252472012346824877972014186881921266234897705687940951305093130
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime80098099.2 (lucasChecks_of_half (80098099) (runP 80098099 558) 3 588 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80098099 558) (runQ 80098099 558 3) 3 588 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain46 : intervalExcluded (runQ 116063459 497 3) 1511436079628179382822189553709509397316418783440584333298398907407488642380392077885654674799129522753772602542916252472012346824877972014186881921266234897705687940951305093130 :=
  intervalExcluded_join _ 604603673455629876636658327109085901281001560411079825003908728903461335109573086121605046251050166896054644199503333104766183377383547620449268012639432622469395382807864279035 _ _ midreplayChain45 rw46 (by decide +kernel)
private theorem smallPrime18251 : IsPrimeNat 18251 :=
  primeNatOfCompact 18251 2 15 [2,5,5,5,73]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime73 PrimeFactors.nil))))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime766543 : IsPrimeNat 766543 :=
  primeNatOfCompact 766543 3 20 [2,3,7,18251]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime3 (PrimeFactors.cons smallPrime7 (PrimeFactors.cons smallPrime18251 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem smallPrime99650591 : IsPrimeNat 99650591 :=
  primeNatOfCompact 99650591 23 27 [2,5,13,766543]
    (by decide +kernel) (by decide +kernel) (PrimeFactors.cons primeNatTwo (PrimeFactors.cons smallPrime5 (PrimeFactors.cons smallPrime13 (PrimeFactors.cons smallPrime766543 PrimeFactors.nil)))) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw47 : intervalExcluded (runQ 99650591 559 3) 3760775860452596652818100887542383590467857315149395548039821281573998929462576068703541110648482761818389405796252603256944745227875218713871927669629107574730240411257966428170 :=
  replay_one_prime 99650591 559 3 3 3 589 24 3760775860452596652818100887542383590467857315149395548039821281573998929462576068703541110648482761818389405796252603256944745227875218713871927669629107574730240411257966428170
    (by decide +kernel) (by decide +kernel) (by decide +kernel) smallPrime99650591.2 (lucasChecks_of_half (99650591) (runP 99650591 559) 3 589 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 99650591 559) (runQ 99650591 559 3) 3 589 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem midreplayChain47 : intervalExcluded (runQ 116063459 497 3) 3760775860452596652818100887542383590467857315149395548039821281573998929462576068703541110648482761818389405796252603256944745227875218713871927669629107574730240411257966428170 :=
  intervalExcluded_join _ 1511436079628179382822189553709509397316418783440584333298398907407488642380392077885654674799129522753772602542916252472012346824877972014186881921266234897705687940951305093130 _ _ midreplayChain46 rw47 (by decide +kernel)
#print axioms midreplayChain47
end Erdos287
