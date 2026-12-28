import Mathlib.Tactic
namespace Erdos287
set_option maxHeartbeats 25000
set_option maxRecDepth 1000

theorem ambient_root_exponent (r e:ℕ) (he:0<e):
    2*r≤2*e*r :=
  Nat.mul_le_mul_right r (by omega)

theorem rough_ambient_roots (M Q W r e g:ℕ)
    (he:0<e) (hg:0<g) (hW:0<W) (hQ:2^(4*e*r)≤Q)
    (hM:2^(4*g*r)≤M):
    2^r≤(Nat.sqrt (Q*W)).sqrt∧2^(2*e*r)≤Nat.sqrt (Q*W)∧2^r≤M.sqrt := by
  have hQ':2^(4*e*r)≤Q*W:=hQ.trans (by simpa using Nat.mul_le_mul_left Q (show 1≤W by omega))
  have h1:(2^(2*e*r):ℕ)^2=2^(4*e*r):=by
    calc
      _=2^((2*e*r)*2):=(pow_mul 2 (2*e*r) 2).symm
      _=_:=congrArg (fun x:ℕ=>2^x) (by ring)
  have hs:2^(2*e*r)≤Nat.sqrt (Q*W):=Nat.le_sqrt'.mpr (h1.trans_le hQ')
  have h2:(2^r:ℕ)^2=2^(2*r):=by
    calc
      _=2^(r*2):=(pow_mul 2 r 2).symm
      _=_:=congrArg (fun x:ℕ=>2^x) (by ring)
  have hr2:2^(2*r)≤2^(2*e*r):=Nat.pow_le_pow_right (by decide) (ambient_root_exponent r e he)
  have hr4:2^r≤(Nat.sqrt (Q*W)).sqrt:=Nat.le_sqrt'.mpr (h2.trans_le (hr2.trans hs))
  have hg':2*r≤4*g*r:=Nat.mul_le_mul_right r (by omega)
  have hm:2^r≤M.sqrt:=Nat.le_sqrt'.mpr (h2.trans_le ((Nat.pow_le_pow_right (by decide) hg').trans hM))
  exact ⟨hr4,hs,hm⟩
#print axioms rough_ambient_roots
end Erdos287
