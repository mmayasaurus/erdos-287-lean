import ChenGridFiberFactor
open scoped BigOperators
namespace Erdos287

/-- A prime row on a rational grid with total integer cofactor
mass less than p cannot exchange any nonzero mass with a
complementary p-free grid. Hence the distinct-sum counts multiply. -/
theorem prime_grid_mass_fiber_factor (U V:Finset ℕ) (p D E:ℕ) [Fact p.Prime]
    (hd:Disjoint U V) (hD:0<D) (hE:0<E) (hc:E.Coprime p)
    (a b:ℕ→ℕ) (ha:∑ n∈U,a n<p)
    (w:ℕ→ℚ)
    (hU:∀ n∈U,w n=(a n:ℚ)/(p*D:ℕ))
    (hV:∀ n∈V,w n=(b n:ℚ)/E) (x₀ y₀:ℚ)
    (hx₀:(reciprocalMassFiber U w x₀).Nonempty) (hy₀:(reciprocalMassFiber V w y₀).Nonempty):
    (reciprocalMassFiber (U∪V) w (x₀+y₀)).card=
      (reciprocalMassFiber U w x₀).card*(reciprocalMassFiber V w y₀).card := by
  apply reciprocal_mass_fiber_factor U V w x₀ y₀ hd _ hx₀ hy₀
  intro A hA B hB C hC F hF he
  have hp:Nat.Prime p:=Fact.out
  have hUV (S:Finset ℕ) (hS:S⊆U) :
      (∑ n∈S,w n)=(∑ n∈S,a n:ℕ)/(p*D:ℕ) := by
    rw [Nat.cast_sum,Finset.sum_div]
    exact Finset.sum_congr rfl (fun n hn=>hU n (hS hn))
  have hVV (S:Finset ℕ) (hS:S⊆V) :
      (∑ n∈S,w n)=(∑ n∈S,b n:ℕ)/E := by
    rw [Nat.cast_sum,Finset.sum_div]
    exact Finset.sum_congr rfl (fun n hn=>hV n (hS hn))
  rw [hUV A hA,hUV B hB,hVV C hC,hVV F hF] at he
  let x:=∑ n∈A,a n
  let y:=∑ n∈B,a n
  let u:=∑ n∈C,b n
  let v:=∑ n∈F,b n
  have hx:x<p:=(Finset.sum_le_sum_of_subset hA).trans_lt ha
  have hy:y<p:=(Finset.sum_le_sum_of_subset hB).trans_lt ha
  change (x:ℚ)/(p*D:ℕ)+(u:ℚ)/E=(y:ℚ)/(p*D:ℕ)+(v:ℚ)/E at he
  have hpe:(p*D:ℕ)≠0:=Nat.ne_of_gt (Nat.mul_pos hp.pos hD)
  have hEq:x*E+u*(p*D)=y*E+v*(p*D) := by
    have h1:(p*D:ℕ)≠0:=hpe
    have h2:E≠0:=hE.ne'
    field_simp [show ((p*D:ℕ):ℚ)≠0 by exact_mod_cast h1,
      show (E:ℚ)≠0 by exact_mod_cast h2] at he
    exact_mod_cast (show (x:ℚ)*E+u*(p*D:ℕ)=y*E+v*(p*D:ℕ) by nlinarith [he])
  have hmod: (x:ZMod p)*(E:ZMod p)=(y:ZMod p)*(E:ZMod p) := by
    have hh:=congrArg (fun n:ℕ=>(n:ZMod p)) hEq
    push_cast at hh
    simpa using hh
  have hne:(E:ZMod p)≠0:=by
    intro hz
    have h:=ZMod.coe_mul_inv_eq_one E hc
    rw [hz,zero_mul] at h
    exact zero_ne_one h
  have hxy:=mul_right_cancel₀ hne hmod
  have hh:=congrArg ZMod.val hxy
  rw [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] at hh
  rw [hUV A hA,hUV B hB]
  exact congrArg (fun n:ℕ=>(n:ℚ)/(p*D:ℕ)) hh
#print axioms prime_grid_mass_fiber_factor
end Erdos287
