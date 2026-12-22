module

public import CubePocklington
public import CompleteThrough58
public import CoverLCM

@[expose] public section

namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option exponentiation.threshold 10000
def cube59Cut : Nat := 37436538411531239786428853071197802971063485597230867233785836082062361631371000433545618419489862922163870051813546136118499210814167624336324087159734869968683555981466548017651867210077703311473649549948743182923268024655580663714913068000637753783345815362248422357660744455753254267793638209889372000239284292329156216491314448781125688832632824175369960119288214343416815218217849341248698167429726797830121218606247973892313230055963388072354773960999491640350999572629706692255103328405536802453903416655762185634189660840363774208412023427182135670769064858526442519581971173904107729061875815673149084800770540105333621001802630801772232215056390980316694013768610869607038882881479178376863371442115976475894154076339335419565802427905330303743476457422780643033477764209356806168819412357174803501415614486211926363847234892812325929258217920784524613424804428645308717177298301408696251063424163185259597959241243632122040360793297370047070208712869029415134171960522454178807873294763113850013476535544169337790019398071304453562104961964044594170301986747243823105
def cube59P : Nat := (cube59Cut+1)/2
def cube59Q : Nat := cube59Cut/145
def cube59U : Nat := 173*(cube59Cut/64)
theorem cube59P_prime : cube59P.Prime := by
  apply prime_of_cube_modular_checks cube59P 2 1193 5 3583 5 <;> first | decide +kernel | (intro x hx; interval_cases x <;> decide +kernel)
theorem cube59Q_prime : cube59Q.Prime := by
  apply prime_of_cube_modular_checks cube59Q 3 752 2 3577 11 <;> first | decide +kernel | (intro x hx; interval_cases x <;> decide +kernel)
theorem cube59Window : intervalExcluded (cube59Cut+1) cube59U := by
  apply interval_adjacent_prime_multiples cube59Q cube59P cube59Cut cube59U
    (listLCM (List.range' 1 391)) (listLCM (List.range' 1 5)) 391 5
    cube59Q_prime.one_lt cube59P_prime.one_lt
  · intro r hd h1 h2
    rcases (Nat.dvd_prime cube59Q_prime).mp hd with h | h <;> omega
  · intro r hd h1 h2
    rcases (Nat.dvd_prime cube59P_prime).mp hd with h | h <;> omega
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact lcm_cofactors 391
  · exact lcm_cofactors 5
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
theorem cube59Overlap : cube59Cut+1 ≤ adj58U+1 := by decide +kernel
theorem cube59Extension : adj58U < cube59U := by decide +kernel
theorem cube59Complete : intervalExcluded 2 cube59U :=
  intervalExcluded_join _ _ _ _ completeThrough58 cube59Window cube59Overlap
#print axioms cube59Complete
end Erdos287
