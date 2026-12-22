module

public import LucasHalf
public import EarlyReplay34

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw34 : intervalExcluded (runQ 95471111 35 1) 13121449582649147397 :=
  replay_one 95471111 35 1 3 2 9771 63 4 13121449582649147397
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95471111 (runP 95471111 35) 3 63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95471111 35) (runQ 95471111 35 1) 2 63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain34 : intervalExcluded (runQ 47826313 2 1) 13121449582649147397 :=
  intervalExcluded_join _ 6561575950763425797 _ _ earlyreplayChain33 rw34 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw35 : intervalExcluded (runQ 95466589 34 3) 26241656167403094033 :=
  replay_one 95466589 34 3 3 3 9771 64 16 26241656167403094033
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95466589 (runP 95466589 34) 3 64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95466589 34) (runQ 95466589 34 3) 3 64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain35 : intervalExcluded (runQ 47826313 2 1) 26241656167403094033 :=
  intervalExcluded_join _ 13121449582649147397 _ _ earlyreplayChain34 rw35 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw36 : intervalExcluded (runQ 95458841 37 1) 52479052826760183813 :=
  replay_one 95458841 37 1 3 2 9771 65 4 52479052826760183813
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95458841 (runP 95458841 37) 3 65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95458841 37) (runQ 95458841 37 1) 2 65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain36 : intervalExcluded (runQ 47826313 2 1) 52479052826760183813 :=
  intervalExcluded_join _ 26241656167403094033 _ _ earlyreplayChain35 rw36 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw37 : intervalExcluded (runQ 95453341 36 3) 104952058339567599633 :=
  replay_one 95453341 36 3 3 3 9771 66 16 104952058339567599633
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95453341 (runP 95453341 36) 3 66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95453341 36) (runQ 95453341 36 3) 3 66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain37 : intervalExcluded (runQ 47826313 2 1) 104952058339567599633 :=
  intervalExcluded_join _ 52479052826760183813 _ _ earlyreplayChain36 rw37 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw38 : intervalExcluded (runQ 95449583 37 3) 209895852749740834833 :=
  replay_one 95449583 37 3 3 3 9770 67 16 209895852749740834833
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95449583 (runP 95449583 37) 3 67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95449583 37) (runQ 95449583 37 3) 3 67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain38 : intervalExcluded (runQ 47826313 2 1) 209895852749740834833 :=
  intervalExcluded_join _ 104952058339567599633 _ _ earlyreplayChain37 rw38 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw39 : intervalExcluded (runQ 95449579 38 3) 419791687907295625233 :=
  replay_one 95449579 38 3 3 3 9770 68 16 419791687907295625233
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95449579 (runP 95449579 38) 3 68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95449579 38) (runQ 95449579 38 3) 3 68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain39 : intervalExcluded (runQ 47826313 2 1) 419791687907295625233 :=
  intervalExcluded_join _ 209895852749740834833 _ _ earlyreplayChain38 rw39 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw40 : intervalExcluded (runQ 95449397 39 3) 839581774925661208593 :=
  replay_one 95449397 39 3 3 3 9770 69 16 839581774925661208593
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95449397 (runP 95449397 39) 3 69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95449397 39) (runQ 95449397 39 3) 3 69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain40 : intervalExcluded (runQ 47826313 2 1) 839581774925661208593 :=
  intervalExcluded_join _ 419791687907295625233 _ _ earlyreplayChain39 rw40 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw41 : intervalExcluded (runQ 95438911 40 3) 1678979078188460670993 :=
  replay_one 95438911 40 3 3 3 9770 70 16 1678979078188460670993
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95438911 (runP 95438911 40) 3 70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95438911 40) (runQ 95438911 40 3) 3 70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain41 : intervalExcluded (runQ 47826313 2 1) 1678979078188460670993 :=
  intervalExcluded_join _ 839581774925661208593 _ _ earlyreplayChain40 rw41 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw42 : intervalExcluded (runQ 95427659 43 1) 3357562261822177804293 :=
  replay_one 95427659 43 1 3 2 9769 71 4 3357562261822177804293
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95427659 (runP 95427659 43) 3 71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95427659 43) (runQ 95427659 43 1) 2 71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain42 : intervalExcluded (runQ 47826313 2 1) 3357562261822177804293 :=
  intervalExcluded_join _ 1678979078188460670993 _ _ earlyreplayChain41 rw42 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw43 : intervalExcluded (runQ 95420893 44 1) 6714648408721249533957 :=
  replay_one 95420893 44 1 3 2 9769 72 4 6714648408721249533957
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95420893 (runP 95420893 44) 3 72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95420893 44) (runQ 95420893 44 1) 2 72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain43 : intervalExcluded (runQ 47826313 2 1) 6714648408721249533957 :=
  intervalExcluded_join _ 3357562261822177804293 _ _ earlyreplayChain42 rw43 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw44 : intervalExcluded (runQ 95414201 43 3) 13428355002170425212945 :=
  replay_one 95414201 43 3 3 3 9769 73 16 13428355002170425212945
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95414201 (runP 95414201 43) 3 73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95414201 43) (runQ 95414201 43 3) 3 73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain44 : intervalExcluded (runQ 47826313 2 1) 13428355002170425212945 :=
  intervalExcluded_join _ 6714648408721249533957 _ _ earlyreplayChain43 rw44 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw45 : intervalExcluded (runQ 95399107 46 1) 26852461421042379784197 :=
  replay_one 95399107 46 1 3 2 9768 74 4 26852461421042379784197
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95399107 (runP 95399107 46) 3 74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95399107 46) (runQ 95399107 46 1) 2 74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain45 : intervalExcluded (runQ 47826313 2 1) 26852461421042379784197 :=
  intervalExcluded_join _ 13428355002170425212945 _ _ earlyreplayChain44 rw45 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw46 : intervalExcluded (runQ 95396933 45 3) 53703698988886021636113 :=
  replay_one 95396933 45 3 3 3 9768 75 16 53703698988886021636113
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95396933 (runP 95396933 45) 3 75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95396933 45) (runQ 95396933 45 3) 3 75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain46 : intervalExcluded (runQ 47826313 2 1) 53703698988886021636113 :=
  intervalExcluded_join _ 26852461421042379784197 _ _ earlyreplayChain45 rw46 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw47 : intervalExcluded (runQ 95390569 46 3) 107400232750764896813073 :=
  replay_one 95390569 46 3 3 3 9767 76 16 107400232750764896813073
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95390569 (runP 95390569 46) 3 76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95390569 46) (runQ 95390569 46 3) 3 76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain47 : intervalExcluded (runQ 47826313 2 1) 107400232750764896813073 :=
  intervalExcluded_join _ 53703698988886021636113 _ _ earlyreplayChain46 rw47 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw48 : intervalExcluded (runQ 95383877 47 3) 214785396457176611946513 :=
  replay_one 95383877 47 3 3 3 9767 77 16 214785396457176611946513
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95383877 (runP 95383877 47) 3 77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95383877 47) (runQ 95383877 47 3) 3 77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain48 : intervalExcluded (runQ 47826313 2 1) 214785396457176611946513 :=
  intervalExcluded_join _ 107400232750764896813073 _ _ earlyreplayChain47 rw48 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw49 : intervalExcluded (runQ 95381281 48 3) 429559101569720570085393 :=
  replay_one 95381281 48 3 3 3 9767 78 16 429559101569720570085393
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95381281 (runP 95381281 48) 3 78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95381281 48) (runQ 95381281 48 3) 3 78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain49 : intervalExcluded (runQ 47826313 2 1) 429559101569720570085393 :=
  intervalExcluded_join _ 214785396457176611946513 _ _ earlyreplayChain48 rw49 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw50 : intervalExcluded (runQ 95366849 51 1) 858988211239796718174213 :=
  replay_one 95366849 51 1 3 2 9766 79 4 858988211239796718174213
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95366849 (runP 95366849 51) 3 79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95366849 51) (runQ 95366849 51 1) 2 79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem earlyreplayChain50 : intervalExcluded (runQ 47826313 2 1) 858988211239796718174213 :=
  intervalExcluded_join _ 429559101569720570085393 _ _ earlyreplayChain49 rw50 (by decide +kernel)
#print axioms earlyreplayChain50
end Erdos287
