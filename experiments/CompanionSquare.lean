module
public import CompanionPair
@[expose] public section
namespace Erdos287
open Matrix
set_option maxHeartbeats 0

/-- Multiplication by the companion generator needs only small
scalar arithmetic; squaring a pair needs two large products. -/
def CompanionPair.step (n a : Nat) (v : CompanionPair) : CompanionPair :=
  ⟨(n-v.y%n)%n,(v.x+a*v.y)%n⟩

def CompanionPair.square (n a : Nat) (v : CompanionPair) : CompanionPair :=
  ⟨((v.x+n-v.y%n)*(v.x+v.y))%n,(v.y*(2*v.x+a*v.y))%n⟩

theorem CompanionPair.eval_square (n a : Nat) (hn : 0<n) (v : CompanionPair) :
    (v.square n a).eval n a = v.eval n a * v.eval n a := by
  have hz : v.y%n ≤ v.x+n := by have := Nat.mod_lt v.y hn; omega
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CompanionPair.eval,CompanionPair.square,Matrix.mul_apply,Fin.sum_univ_two,ZMod.natCast_mod,Nat.cast_sub hz] <;> ring

theorem CompanionPair.eval_step (n a : Nat) (hn : 0<n) (v : CompanionPair) :
    (v.step n a).eval n a = v.eval n a * CompanionPair.gen.eval n a := by
  have hz : v.y%n ≤ n := Nat.le_of_lt (Nat.mod_lt _ hn)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [CompanionPair.eval,CompanionPair.step,CompanionPair.gen,Matrix.mul_apply,Fin.sum_univ_two,ZMod.natCast_mod,Nat.cast_sub hz] <;> ring

def CompanionPair.powSquare (n a : Nat) : Nat → Nat → CompanionPair
  | 0, _ => CompanionPair.one
  | fuel+1,e =>
    if e=0 then CompanionPair.one else
      let r := CompanionPair.powSquare n a fuel (e/2)
      let s := r.square n a
      if e%2=0 then s else s.step n a

theorem CompanionPair.powSquare_correct (n a : Nat) (hn : 0<n) (f e : Nat) (he : e<2^f) :
    CompanionPair.eval n a (CompanionPair.powSquare n a f e) = (CompanionPair.eval n a CompanionPair.gen)^e := by
  induction f generalizing e with
  | zero =>
    have hz : e=0 := by simp at he; omega
    subst e
    simp [CompanionPair.powSquare,CompanionPair.eval_one]
  | succ f ih =>
    by_cases hz : e=0
    · simp [hz,CompanionPair.powSquare,CompanionPair.eval_one]
    · have hh : e/2<2^f := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
        simpa [Nat.pow_succ] using he
      rw [CompanionPair.powSquare,if_neg hz]
      rcases Nat.mod_two_eq_zero_or_one e with h0|h1
      · simp only [h0,if_true,CompanionPair.eval_square _ _ hn,ih _ hh]
        rw [←pow_add]
        congr 1; omega
      · simp only [h1,Nat.one_ne_zero,if_false,CompanionPair.eval_step _ _ hn,CompanionPair.eval_square _ _ hn,ih _ hh]
        rw [←pow_add,←pow_succ]
        congr 1; omega
theorem companion_square_pocklington (p k n E a f : Nat)
    (hp : p.Prime) (hp3 : 2<p) (hk : 0<k) (hn : 1<n)
    (hdiv : p^k ∣ E) (hE : 0<E)
    (hpow : (p^k-1)^2 > n) (hf : E<2^f)
    (ha : CompanionPair.powSquare n a f E = CompanionPair.one)
    (hc : Nat.Coprime (CompanionPair.powSquare n a f (E/p)).y n) : n.Prime := by
  let A := companionSL n a hn
  have hgen : (A.val : Matrix (Fin 2) (Fin 2) (ZMod n)) = CompanionPair.eval n a CompanionPair.gen := by
    have hh : ((n-1 : Nat) : ZMod n) = -1 := by
      rw [Nat.cast_sub (by omega : 1≤n)]; simp
    ext i j; fin_cases i <;> fin_cases j <;> simp [A,companionSL,Quad.eval,CompanionPair.eval,CompanionPair.gen,hh]
  apply matrix_prime_power_order_bound p k n E hp hp3 hk hn hdiv hE hpow
  intro r hr hrd
  let g := SpecialLinearGroup.map (n:=Fin 2) (ZMod.castHom hrd (ZMod r))
  have hAe : A^E=1 := by
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_pow,hgen,←CompanionPair.powSquare_correct n a (by omega) f E hf,ha,CompanionPair.eval_one]
    rfl
  refine ⟨g A, by rw [←map_pow,hAe,map_one], ?_⟩
  intro he
  rw [←map_pow] at he
  have he' : (ZMod.castHom hrd (ZMod r)) ((A^(E/p)).val 1 0)=0 := by
    have hval := congrArg (fun B : SpecialLinearGroup (Fin 2) (ZMod r) => B.val 1 0) he
    simpa [g,SpecialLinearGroup.map,Matrix.one_apply] using hval
  have hh : E/p<2^f := (Nat.div_le_self _ _).trans_lt hf
  rw [SpecialLinearGroup.coe_pow,hgen,←CompanionPair.powSquare_correct n a (by omega) f (E/p) hh] at he'
  change (ZMod.castHom hrd (ZMod r)) ((CompanionPair.powSquare n a f (E/p)).y : ZMod n) = 0 at he'
  rw [map_natCast] at he'
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp he'
  have hg := Nat.dvd_gcd hd hrd
  rw [hc.gcd_eq_one] at hg
  exact hr.ne_one (Nat.dvd_one.mp hg)

#print axioms companion_square_pocklington
#print axioms CompanionPair.eval_square
#print axioms CompanionPair.powSquare_correct
end Erdos287
