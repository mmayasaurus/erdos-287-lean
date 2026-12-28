import Mathlib.Tactic
namespace Erdos287
/-- Every sufficiently long multiplier interval contains a fixed
proportion band placing the entire column range strictly inside
the physical denominator interval. -/
theorem protected_physical_interval (M A a:ℕ)
    (hA:0<A) (hB:100≤M/A) (ha:5*a≤2*M) :
    ∃ U V:ℕ,0<U ∧ U<V ∧ V≤20*(V-U) ∧
      M≤40*A*(V-U+1) ∧ a<A*U ∧ 2*A*V<M ∧
      M/A≤20*(V-U+1) := by
  let B:=M/A
  let U:=2*B/5+2
  let V:=B/2-1
  have hB':100≤B:=hB
  have hM1:A*B≤M:=Nat.mul_div_le M A |> fun h=>by simpa [B,Nat.mul_comm] using h
  have hM2:M<A*(B+1):=by
    have h:=Nat.mod_lt M hA
    have he:=Nat.div_add_mod M A
    dsimp [B]
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hu:2*B+2≤5*U:=by dsimp [U];omega
  have hv:2*V+2≤B:=by dsimp [V];omega
  have hUV:U<V:=by dsimp [U,V];omega
  have hwidth:B≤20*(V-U+1):=by dsimp [U,V];omega
  have hwidth2:B+1≤40*(V-U+1):=by omega
  have haU:a<A*U:=by
    have h1:=Nat.mul_le_mul_left A hu
    have h2:=Nat.mul_lt_mul_left (by decide:0<2) |>.2 hM2
    nlinarith
  have hVM:2*A*V<M:=by
    have h1:=Nat.mul_le_mul_left A hv
    nlinarith
  refine ⟨U,V,by dsimp [U];omega,hUV,?_,?_,haU,hVM,hwidth⟩
  · dsimp [U,V];omega
  · have hh:=Nat.mul_le_mul_left A hwidth2
    nlinarith

#print axioms protected_physical_interval
end Erdos287
