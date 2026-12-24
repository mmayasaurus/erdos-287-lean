module
public import MatrixOrderMinus
@[expose] public section
namespace Erdos287
open Matrix
set_option maxHeartbeats 0
structure Quad where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving DecidableEq, Repr

def Quad.mul (n : Nat) (x y : Quad) : Quad :=
  ⟨(x.a*y.a+x.b*y.c)%n,(x.a*y.b+x.b*y.d)%n,
   (x.c*y.a+x.d*y.c)%n,(x.c*y.b+x.d*y.d)%n⟩
def Quad.one : Quad := ⟨1,0,0,1⟩
def Quad.eval (n : Nat) (x : Quad) : Matrix (Fin 2) (Fin 2) (ZMod n) :=
  !![x.a,x.b;x.c,x.d]

theorem Quad.eval_mul (n : Nat) (x y : Quad) :
    Quad.eval n (Quad.mul n x y) = Quad.eval n x * Quad.eval n y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Quad.eval,Quad.mul,Matrix.mul_apply,Fin.sum_univ_two,ZMod.natCast_mod]

theorem Quad.eval_one (n : Nat) : Quad.eval n Quad.one = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Quad.eval,Quad.one,Matrix.one_apply]

def Quad.powMod (n : Nat) (x : Quad) : Nat → Nat → Quad
  | 0, _ => Quad.one
  | fuel+1, e =>
    if e=0 then Quad.one else
      let r := Quad.powMod n x fuel (e/2)
      let s := r.mul n r
      if e%2=0 then s else s.mul n x

theorem Quad.powMod_correct (n : Nat) (x : Quad) (f e : Nat) (he : e<2^f) :
    Quad.eval n (Quad.powMod n x f e) = (Quad.eval n x)^e := by
  induction f generalizing e with
  | zero =>
    have hz : e=0 := by simp at he; omega
    subst e
    simp [Quad.powMod,Quad.eval_one]
  | succ f ih =>
    by_cases hz : e=0
    · simp [hz,Quad.powMod,Quad.eval_one]
    · have hh : e/2<2^f := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
        simpa [Nat.pow_succ] using he
      rw [Quad.powMod,if_neg hz]
      rcases Nat.mod_two_eq_zero_or_one e with h0|h1
      · simp only [h0,if_true,Quad.eval_mul,ih _ hh]
        rw [←pow_add]
        congr 1
        omega
      · simp only [h1,Nat.one_ne_zero,if_false,Quad.eval_mul,ih _ hh]
        rw [←pow_add,←pow_succ]
        congr 1
        omega
/-- The companion matrix [a,-1;1,0] has determinant one. -/
def companionSL (n a : Nat) (hn : 1<n) : SpecialLinearGroup (Fin 2) (ZMod n) :=
  ⟨Quad.eval n ⟨a,n-1,1,0⟩, by
    have hh : ((n-1 : Nat) : ZMod n) = -1 := by
      rw [Nat.cast_sub (by omega : 1≤n)]
      simp
    simp [Quad.eval,Matrix.det_fin_two_of,hh]⟩

theorem matrix_pocklington_fast (p k n E a f : Nat)
    (hp : p.Prime) (hp3 : 2<p) (hk : 0<k) (hn : 1<n)
    (hdiv : p^k ∣ E) (hE : 0<E)
    (hpow : (p^k-1)^2 > n) (hf : E<2^f)
    (ha : Quad.powMod n ⟨a,n-1,1,0⟩ f E = Quad.one)
    (hc : Nat.Coprime (Quad.powMod n ⟨a,n-1,1,0⟩ f (E/p)).b n) : n.Prime := by
  let A := companionSL n a hn
  apply matrix_pocklington p k n E hp hp3 hk hn hdiv hE hpow A
  · apply Subtype.ext
    change (A^E).val = (1 : SpecialLinearGroup (Fin 2) (ZMod n)).val
    rw [SpecialLinearGroup.coe_pow]
    change (Quad.eval n ⟨a,n-1,1,0⟩)^E = 1
    rw [←Quad.powMod_correct n _ f E hf,ha,Quad.eval_one]
  · have h2 : E/p<2^f := (Nat.div_le_self _ _).trans_lt hf
    change Nat.Coprime (((A^(E/p)).val 0 1).val) n
    rw [SpecialLinearGroup.coe_pow]
    change Nat.Coprime ((((Quad.eval n ⟨a,n-1,1,0⟩)^(E/p)) 0 1).val) n
    rw [←Quad.powMod_correct n _ f (E/p) h2]
    letI : NeZero n := ⟨by omega⟩
    change Nat.Coprime (((Quad.powMod n ⟨a,n-1,1,0⟩ f (E/p)).b : ZMod n).val) n
    rw [ZMod.val_natCast]
    change Nat.gcd (_ % n) n = 1
    rw [←Nat.gcd_rec n _, Nat.gcd_comm n _]
    exact hc

#print axioms matrix_pocklington_fast
#print axioms Quad.eval_mul
#print axioms Quad.powMod_correct
end Erdos287
