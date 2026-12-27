import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
namespace Erdos287

/-- Exact two-linear-form parametrization of a prime contact. The
determinant has absolute value one; no shared fixed divisor can
arise from the determinant. This is the arithmetic input to an
upper-bound sieve, not an assertion of the sieve estimate. -/
theorem prime_contact_linear_forms (j k q p:ℕ) (σ:ℤ)
    (hk:0<k) (hs:σ=1∨σ= -1)
    (h:(j:ℤ)*q+σ=k*p) :
    ∃ x r:ℕ,∃ b:ℤ, r<k ∧ q=k*x+r ∧
      (p:ℤ)=j*x+b ∧ (k:ℤ)*b-(j:ℤ)*r=σ := by
  refine ⟨q/k,q%k,(p:ℤ)-(j:ℤ)*((q/k:ℕ):ℤ),Nat.mod_lt _ hk,?_,by ring,?_⟩
  · exact (Nat.div_add_mod q k).symm
  · have hq:q=k*(q/k)+q%k:=(Nat.div_add_mod q k).symm
    have hh:(q:ℤ)=(k:ℤ)*((q/k:ℕ):ℤ)+(q%k:ℕ):=by exact_mod_cast hq
    nlinarith [congrArg (fun z:ℤ=>(j:ℤ)*z) hh]

/-- Any prime dividing the slope and intercept of both forms
would divide the determinant, which is ±1. -/
theorem contact_forms_no_common_root (j k:ℕ) (b:ℤ) (r:ℕ) (σ:ℤ) (l:ℕ)
    (hl:1<l) (hs:σ=1∨σ= -1)
    (hdet:(k:ℤ)*b-(j:ℤ)*r=σ):
    ∀ x:ℤ,¬((l:ℤ)∣(k:ℤ)*x+r ∧ (l:ℤ)∣(j:ℤ)*x+b) := by
  intro x h
  have h1:(l:ℤ)∣(k:ℤ)*((j:ℤ)*x+b):=dvd_mul_of_dvd_right h.2 _
  have h2:(l:ℤ)∣(j:ℤ)*((k:ℤ)*x+r):=dvd_mul_of_dvd_right h.1 _
  have he:(k:ℤ)*((j:ℤ)*x+b)-(j:ℤ)*((k:ℤ)*x+r)=σ:=by linarith only [hdet,show (k:ℤ)*((j:ℤ)*x+b)-(j:ℤ)*((k:ℤ)*x+r)=(k:ℤ)*b-(j:ℤ)*r by ring]
  have hz:=dvd_sub h1 h2
  rw [he] at hz
  have hpos:0<(l:ℤ):=by omega
  rcases hs with rfl|rfl
  · have hle:=Int.le_of_dvd (by decide:0<(1:ℤ)) hz
    omega
  · have hh:(l:ℤ)∣(1:ℤ):=by simpa using (dvd_neg.mpr hz)
    have hle:=Int.le_of_dvd (by decide:0<(1:ℤ)) hh
    omega

#print axioms prime_contact_linear_forms
#print axioms contact_forms_no_common_root
end Erdos287

namespace Erdos287
/-- For one prime modulus, away from both slopes, exactly two
distinct classes are forbidden by the contact linear forms. -/
theorem contact_forms_distinct_roots (j k r:ℕ) (b:ℤ) (σ:ℤ) (l:ℕ) [Fact l.Prime]
    (hs:σ=1∨σ= -1) (hdet:(k:ℤ)*b-(j:ℤ)*r=σ)
    (hj:(j:ZMod l)≠0) (hk:(k:ZMod l)≠0):
    ∃ u v:ZMod l,u≠v ∧ ∀ x:ZMod l,
      ((k:ZMod l)*x+r=0 ∨ (j:ZMod l)*x+b=0)↔x=u∨x=v := by
  let u:ZMod l:=-(r:ZMod l)/(k:ZMod l)
  let v:ZMod l:=-(b:ZMod l)/(j:ZMod l)
  have hu:(k:ZMod l)*u+r=0:=by
    dsimp [u]
    field_simp <;> ring
  have hv:(j:ZMod l)*v+b=0:=by
    dsimp [v]
    field_simp <;> ring
  have huv:u≠v:=by
    intro he
    rw [←he] at hv
    have hd:=congrArg (fun x:ℤ=>(x:ZMod l)) hdet
    push_cast at hd
    have hz:(k:ZMod l)*b-(j:ZMod l)*r=0:=by
      linear_combination (k:ZMod l)*hv-(j:ZMod l)*hu
    rw [hz] at hd
    rcases hs with rfl|rfl <;> simp at hd
  refine ⟨u,v,huv,?_⟩
  intro x
  constructor
  · rintro (hx|hx)
    · left
      have ht:(k:ZMod l)*(x-u)=0:=by linear_combination hx-hu
      exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hk)
    · right
      have ht:(j:ZMod l)*(x-v)=0:=by linear_combination hx-hv
      exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hj)
  · rintro (rfl|rfl)
    · exact Or.inl hu
    · exact Or.inr hv
#print axioms contact_forms_distinct_roots
end Erdos287

namespace Erdos287
/-- When one slope vanishes modulo a prime, determinant ±1 ensures
its constant does not vanish. The other slope is necessarily
nonzero, leaving exactly one forbidden class. -/
theorem contact_forms_one_root (j k r:ℕ) (b:ℤ) (σ:ℤ) (l:ℕ) [Fact l.Prime]
    (hs:σ=1∨σ= -1) (hdet:(k:ℤ)*b-(j:ℤ)*r=σ)
    (hk:(k:ZMod l)=0):
    ∃ v:ZMod l,∀ x:ZMod l,
      ((k:ZMod l)*x+r=0 ∨ (j:ZMod l)*x+b=0)↔x=v := by
  have hd:=congrArg (fun z:ℤ=>(z:ZMod l)) hdet
  push_cast at hd
  rw [hk,zero_mul,zero_sub] at hd
  have hn:(σ:ZMod l)≠0:=by rcases hs with rfl|rfl <;> simp
  have hj:(j:ZMod l)≠0:=by intro he; rw [he,zero_mul,neg_zero] at hd; exact hn hd.symm
  have hr:(r:ZMod l)≠0:=by intro he; rw [he,mul_zero,neg_zero] at hd; exact hn hd.symm
  let v:ZMod l:=-(b:ZMod l)/(j:ZMod l)
  have hv:(j:ZMod l)*v+b=0:=by dsimp [v];field_simp <;> ring
  refine ⟨v,fun x=>?_⟩
  rw [hk,zero_mul,zero_add,or_iff_right hr]
  constructor
  · intro hx
    have ht:(j:ZMod l)*(x-v)=0:=by linear_combination hx-hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hj)
  · rintro rfl
    exact hv

#print axioms contact_forms_one_root
end Erdos287
