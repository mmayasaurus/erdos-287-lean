module
public import Mathlib.Tactic
public import Mathlib.Data.ZMod.Basic
@[expose] public section
namespace Erdos287
open scoped BigOperators

def arProd : ℕ→ℕ→ℕ
  | _,0=>1
  | c,n+1=>c*arProd (c+1) n

def arNum : ℕ→ℕ→ℕ
  | _,0=>0
  | c,n+1=>arProd (c+1) n-c*arNum (c+1) n

theorem arProd_pos (c n : ℕ) (hc : 0<c) : 0<arProd c n := by
  induction n generalizing c with
  | zero=>simp [arProd]
  | succ n ih=>exact Nat.mul_pos hc (ih (c+1) (by omega))

/-- Alternating reciprocal numerator is positive and at most the
product of all cofactors except the initial one. -/
theorem arNum_bounds (c n : ℕ) (hc : 0<c) :
    0<arNum c (n+1) ∧ arNum c (n+1)≤arProd (c+1) n := by
  induction n generalizing c with
  | zero=>norm_num [arNum,arProd]
  | succ n ih=>
    have h := ih (c+1) (by omega)
    have hp := arProd_pos (c+2) n (by omega)
    have hle : c*arNum (c+1) (n+1)≤c*arProd (c+2) n := Nat.mul_le_mul_left _ h.2
    have hlt : c*arProd (c+2) n < (c+1)*arProd (c+2) n := Nat.mul_lt_mul_of_pos_right (by omega) hp
    have he : arProd (c+1) (n+1)=(c+1)*arProd (c+2) n := rfl
    have hh : c*arNum (c+1) (n+1)<arProd (c+1) (n+1) := by rw [he]; exact hle.trans_lt hlt
    change 0<arProd (c+1) (n+1)-c*arNum (c+1) (n+1) ∧ arProd (c+1) (n+1)-c*arNum (c+1) (n+1)≤arProd (c+1) (n+1)
    exact ⟨Nat.sub_pos_of_lt hh,Nat.sub_le _ _⟩

theorem arProd_le_pow (c n K : ℕ) (h : c+n≤K+1) : arProd c n≤K^n := by
  induction n generalizing c with
  | zero=>simp [arProd]
  | succ n ih=>
    simp only [arProd,pow_succ]
    rw [Nat.mul_comm (K^n) K]
    exact Nat.mul_le_mul (by omega) (ih (c+1) (by omega))

theorem arNum_small (c n K p : ℕ) (hc : 0<c) (hK : c+n≤K)
    (hp : K^n<p) : 0<arNum c (n+1) ∧ arNum c (n+1)<p := by
  obtain ⟨h1,h2⟩ := arNum_bounds c n hc
  exact ⟨h1,h2.trans_lt ((arProd_le_pow (c+1) n K (by omega)).trans_lt hp)⟩

def arResidue (p : ℕ) [Fact p.Prime] : ℕ→ℕ→ZMod p
  | _,0=>0
  | c,n+1=>(1:ZMod p)/(c:ZMod p)-arResidue p (c+1) n

theorem arProd_cast_ne (p c n : ℕ) (hc : 0<c) (h : c+n≤p)
    [Fact p.Prime] : (arProd c n : ZMod p)≠0 := by
  induction n generalizing c with
  | zero=>simp [arProd]
  | succ n ih=>
    have hcp : c<p := by omega
    have hn : (c:ZMod p)≠0 := by
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
      exact (Nat.not_le.mpr hcp) (Nat.le_of_dvd hc hd)
    simp only [arProd,Nat.cast_mul,ne_eq,mul_eq_zero,not_or]
    exact ⟨hn,ih (c+1) (by omega) (by omega)⟩

/-- The recursive numerator is the exact cleared alternating residue.
This proof works for every finite length. -/
theorem arResidue_clear (p c n : ℕ) (hc : 0<c) (h : c+n≤p)
    [Fact p.Prime] :
    (arProd c n : ZMod p)*arResidue p c n=(arNum c n : ZMod p) := by
  induction n generalizing c with
  | zero=>simp [arProd,arNum,arResidue]
  | succ n ih=>
    have hcp : c<p := by omega
    have hn : (c:ZMod p)≠0 := by
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
      exact (Nat.not_le.mpr hcp) (Nat.le_of_dvd hc hd)
    have hp : c*arNum (c+1) n≤arProd (c+1) n := by
      cases n with
      | zero=>simp [arNum,arProd]
      | succ n=>
        have hb := (arNum_bounds (c+1) n (by omega)).2
        have h1 := Nat.mul_le_mul_left c hb
        have h2 : c*arProd (c+2) n≤(c+1)*arProd (c+2) n := Nat.mul_le_mul_right _ (by omega)
        exact h1.trans h2
    simp only [arProd,arResidue,arNum,Nat.cast_mul]
    rw [Nat.cast_sub hp,Nat.cast_mul,mul_sub]
    have he : (c:ZMod p)*(arProd (c+1) n:ZMod p)*((1:ZMod p)/(c:ZMod p))=(arProd (c+1) n:ZMod p) := by field_simp
    rw [he,mul_assoc,ih (c+1) (by omega) (by omega)]

theorem alternating_row_nonzero (p c n K : ℕ) [Fact p.Prime]
    (hc : 0<c) (hK : c+n≤K) (hkp : K<p) (hh : K^n<p) :
    arResidue p c (n+1)≠0 := by
  obtain ⟨hp,hlt⟩ := arNum_small c n K p hc hK hh
  intro hz
  have h := arResidue_clear p c (n+1) hc (by omega)
  rw [hz,mul_zero] at h
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp h.symm
  exact (Nat.not_le.mpr hlt) (Nat.le_of_dvd hp hd)

/-- A run of exactly-one adjacent pairs cannot have an early
choice followed immediately by a late one. Thus the early-choice
indicator is monotone on the run. -/
theorem one_choice_run_monotone (b : ℕ→Bool) (N : ℕ)
    (hg : ∀ i<N,b i=true→b (i+1)=true)
    (i j : ℕ) (hij : i≤j) (hj : j≤N) (hi : b i=true) : b j=true := by
  induction j with
  | zero=>simpa [show i=0 by omega] using hi
  | succ j ih=>
    by_cases h : i=j+1
    · simpa [h] using hi
    · exact hg j (by omega) (ih (by omega) (by omega))

/-- The physical gap rule prohibits early then late choices; the
middle two sites would both be omitted. -/
theorem one_choice_run_gap (x : ℕ→Bool) (a i : ℕ)
    (h1 : x (a+2*i+1)= !(x (a+2*i)))
    (hgap : x (a+2*i+1)=true∨x (a+2*i+2)=true) :
    x (a+2*i)=true→x (a+2*i+2)=true := by
  intro h
  rw [h] at h1
  simp at h1
  exact hgap.resolve_left (by simp [h1])

/-- Two conditional switch residues that differ by a nonempty
consecutive alternating row block cannot coincide under the height bound. -/
theorem alternating_switch_distinct (p c n K : ℕ) [Fact p.Prime]
    (u v : ZMod p) (hc : 0<c) (hK : c+n≤K) (hkp : K<p) (hh : K^n<p)
    (hs : u-v=arResidue p c (n+1)∨v-u=arResidue p c (n+1)) :
    u≠v := by
  intro he
  have hn := alternating_row_nonzero p c n K hc hK hkp hh
  rcases hs with hs|hs
  · rw [he,sub_self] at hs; exact hn hs.symm
  · rw [he,sub_self] at hs; exact hn hs.symm

/-- Prefix residue with alternating sign on consecutive cofactors. -/
def arPrefix (p : ℕ) [Fact p.Prime] (c : ℕ) : ℕ→ZMod p
  | 0=>0
  | n+1=>arPrefix p c n+(-1:ZMod p)^n*((1:ZMod p)/((c+n:ℕ):ZMod p))

/-- Prefix difference is the signed alternating sum of the intervening
consecutive cofactor block. -/
theorem arPrefix_diff (p c a b : ℕ) [Fact p.Prime] :
    arPrefix p c (a+b)-arPrefix p c a=(-1:ZMod p)^a*arPrefix p (c+a) b := by
  induction b with
  | zero=>simp [arPrefix]
  | succ b ih=>
    rw [Nat.add_succ,arPrefix,arPrefix]
    rw [show arPrefix p c (a+b)+(-1:ZMod p)^(a+b)*((1:ZMod p)/((c+(a+b):ℕ):ZMod p))-arPrefix p c a =
      (arPrefix p c (a+b)-arPrefix p c a)+(-1:ZMod p)^(a+b)*((1:ZMod p)/((c+(a+b):ℕ):ZMod p)) by ring]
    rw [ih,pow_add,mul_add,Nat.add_assoc]
    ring

theorem arPrefix_rec (p c n : ℕ) [Fact p.Prime] :
    arPrefix p c (n+1)=(1:ZMod p)/(c:ZMod p)-arPrefix p (c+1) n := by
  induction n generalizing c with
  | zero=>simp [arPrefix]
  | succ n ih=>
    rw [arPrefix,ih,arPrefix]
    rw [pow_succ]
    have he : c+(n+1)=c+1+n := by omega
    rw [he]
    ring

theorem arPrefix_eq_residue (p c n : ℕ) [Fact p.Prime] :
    arPrefix p c n=arResidue p c n := by
  induction n generalizing c with
  | zero=>rfl
  | succ n ih=>rw [arPrefix_rec,arResidue,ih]

/-- Every prefix-residue is distinct on a row of t consecutive carriers
when K^(t-1)<p and the cofactors are at most K<p. -/
theorem arPrefix_injective (p c t K : ℕ) [Fact p.Prime]
    (hc : 0<c) (hK : c+t≤K+1) (hkp : K<p) (hh : K^(t-1)<p)
    (a b : ℕ) (ha : a≤t) (hb : b≤t)
    (he : arPrefix p c a=arPrefix p c b) : a=b := by
  have hless : ∀ u v : ℕ,u<v→v≤t→arPrefix p c u≠arPrefix p c v := by
    intro u v huv hvt hev
    let n := v-u-1
    have hev' : v=u+(n+1) := by dsimp [n]; omega
    have hpow : K^n≤K^(t-1) := Nat.pow_le_pow_right (by omega) (by dsimp [n]; omega)
    have hn := alternating_row_nonzero p (c+u) n K (by omega) (by dsimp [n]; omega) hkp (hpow.trans_lt hh)
    have hd := arPrefix_diff p c u (n+1)
    rw [←hev',←hev,sub_self,arPrefix_eq_residue] at hd
    have hz := mul_eq_zero.mp hd.symm
    exact hz.elim (fun h=> (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h) hn
  by_contra h
  rcases lt_or_gt_of_ne h with hlt|hlt
  · exact (hless a b hlt hb) he
  · exact (hless b a hlt ha) he.symm

/-- If outside contributions are fixed, the prescribed total row
residue determines at most one carrier-prefix count. -/
theorem arConditional_unique (p c t K : ℕ) [Fact p.Prime]
    (hc : 0<c) (hK : c+t≤K+1) (hkp : K<p) (hh : K^(t-1)<p)
    (outside target : ZMod p) (a b : ℕ) (ha : a≤t) (hb : b≤t)
    (h1 : outside+arPrefix p c a=target)
    (h2 : outside+arPrefix p c b=target) : a=b := by
  apply arPrefix_injective p c t K hc hK hkp hh a b ha hb
  exact add_left_cancel (h1.trans h2.symm)

/-- When the height hypothesis fails, collision can actually occur:
three consecutive carriers modulo 5 have equal empty and full prefix. -/
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
theorem arPrefix_collision5 :
    arPrefix 5 1 0=arPrefix 5 1 3 := by
  decide +kernel

#print axioms arConditional_unique
#print axioms arPrefix_collision5
#print axioms arPrefix_injective
#print axioms arPrefix_diff
#print axioms one_choice_run_monotone
#print axioms one_choice_run_gap
#print axioms alternating_switch_distinct
#print axioms arNum_bounds
#print axioms arResidue_clear
#print axioms alternating_row_nonzero
end Erdos287
