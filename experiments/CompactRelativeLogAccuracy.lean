import CompactAllPrimeTrimRelative
import CompactLogLinearBudget
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem error_of_budget (B A N:ℕ) (hB:10000*(N+1)≤B)
    (hA:A*Nat.log 2 B*(10000*(N+1))≤B):
    (1+(A:ℚ)*Nat.log 2 B)/((B+4)/5:ℕ)≤1/((N:ℚ)+1) := by
  have hpos:0<((B+4)/5:ℕ):=by omega
  have hc:(0:ℚ)<((B+4)/5:ℕ):=by exact_mod_cast hpos
  have hN:(0:ℚ)<(N:ℚ)+1:=by positivity
  have h1:(10000:ℚ)*((N:ℚ)+1)≤B:=by exact_mod_cast hB
  have h2:(A:ℚ)*Nat.log 2 B*(10000*((N:ℚ)+1))≤B:=by exact_mod_cast hA
  have hb:(B:ℚ)≤5*((B+4)/5:ℕ):=by exact_mod_cast (show B≤5*((B+4)/5) by omega)
  rw [div_le_div_iff₀ hc hN]
  nlinarith only [h1,h2,hb]

theorem all_prime_relative_log_accuracy (I:Finset ℕ) (H:ℕ) (hH:3≤H)
    (hP:∀ p∈I,p.Prime∧p≤H):
    ∃ C:ℕ,∀ N:ℕ,∀ z:ℚ,49/50≤z∧z≤6/5→
      ∃ B>N, B≤C*(N+1)*(Nat.log 2 (((∑ p∈I,max 1 (deepBase p).card)*10000+1)*(N+1))+1) ∧
      ∃ S⊆Finset.Icc ((B+4)/5) B,compactGapSafe S ((B+4)/5) B ∧
        (∀ p∈I,(p:ℤ)^Nat.log p B∣∑ d∈S,((evenD B/d:ℕ):ℤ)) ∧
        |bandMass S-z|≤1/((N:ℚ)+1) := by
  obtain ⟨D,hD⟩:=all_prime_trim_relative I H hH hP
  let K:=∑ p∈I,max 1 (deepBase p).card
  refine ⟨D*(16*(K*10000+1)+10002),?_⟩
  intro N z hz
  let Q:=10000*(N+1)
  let J:=16*(K*Q+1)*(Nat.log 2 (K*Q+1)+1)
  let M:=Nat.log 2 ((K*10000+1)*(N+1))+1
  obtain ⟨B,hB,hupper,S,hS,hg,hmod,herr⟩:=hD (J+Q+N) z hz
  have hBJ:J≤B:=by omega
  have hBQ:Q≤B:=by omega
  have hA:=log_linear_budget (K*Q) B hBJ
  have hA':K*Nat.log 2 B*Q≤B:=by
    calc
      _=K*Q*Nat.log 2 B:=by ring
      _≤B:=hA
  have h0:K*Q+1≤(K*10000+1)*(N+1):=by dsimp [Q];nlinarith
  have h1:Nat.log 2 (K*Q+1)+1≤M:=Nat.add_le_add_right (Nat.log_mono_right h0) 1
  have hJ:J≤16*(K*10000+1)*(N+1)*M:=by
    have h2:16*(K*Q+1)≤16*(K*10000+1)*(N+1):=by
      rw [Nat.mul_assoc];exact Nat.mul_le_mul_left 16 h0
    exact Nat.mul_le_mul h2 h1
  have hM:1≤M:=by dsimp [M];omega
  have hq:Q+N+1≤10002*(N+1):=by dsimp [Q];omega
  have hq':Q+N+1≤10002*(N+1)*M:=by
    exact hq.trans (by simpa using Nat.mul_le_mul_left (10002*(N+1)) hM)
  have hn:J+Q+N+1≤(16*(K*10000+1)+10002)*(N+1)*M:=by
    calc
      J+Q+N+1=J+(Q+N+1):=by omega
      _≤16*(K*10000+1)*(N+1)*M+10002*(N+1)*M:=Nat.add_le_add hJ hq'
      _=(16*(K*10000+1)+10002)*(N+1)*M:=by rw [Nat.add_mul,Nat.add_mul]
  refine ⟨B,by omega,?_,S,hS,hg,hmod,herr.trans (error_of_budget B K N hBQ hA')⟩
  change B≤D*(16*(K*10000+1)+10002)*(N+1)*M
  calc
    B≤D*(J+Q+N+1):=hupper
    _≤D*((16*(K*10000+1)+10002)*(N+1)*M):=Nat.mul_le_mul_left D hn
    _=D*(16*(K*10000+1)+10002)*(N+1)*M:=by ring
#print axioms all_prime_relative_log_accuracy
end Erdos287.FreeLayerLift
