import Mathlib.Tactic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Factorization.Basic
open scoped BigOperators
namespace Erdos287.CompactPole
theorem sum_den_dvd_common {I:Type*} (S:Finset I) (x:I→ℚ) (D:ℕ)
    (h:∀ i∈S,(x i).den∣D) :
    (∑ i∈S,x i).den∣D := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj=>h j (Finset.mem_insert_of_mem hj))))

theorem grid_numerator_divisibility (N C G:ℕ) (hC:0<C) (hG:0<G)
    (hg:G∣C) (hden:((N:ℚ)/C).den∣G) :
    C/G∣N := by
  let x:ℚ:=(N:ℚ)/C
  obtain ⟨k,hk⟩:=hden
  have hden0:0<x.den:=x.den_pos
  have hnum:x.num≥0:=Rat.num_nonneg.mpr (by dsimp [x];positivity)
  have hx:x=(x.num:ℚ)/x.den:=(Rat.num_div_den x).symm
  have hx':(N:ℚ)/C=(x.num.natAbs:ℚ)/x.den:=by
    calc
      _=x:=rfl
      _=(x.num:ℚ)/x.den:=hx
      _=_:=by congr 1; have hh:=congrArg (fun z:ℤ=>(z:ℚ)) (Int.natAbs_of_nonneg hnum).symm; simpa only [Int.cast_natCast] using hh
  have he:N*x.den=x.num.natAbs*C:=by
    exact_mod_cast (div_eq_div_iff (by positivity : (C:ℚ)≠0) (by positivity : (x.den:ℚ)≠0)).mp hx'
  have hCG:C/G*G=C:=Nat.div_mul_cancel hg
  have hN:N=(C/G)*(k*x.num.natAbs):=by
    apply Nat.eq_of_mul_eq_mul_right hden0
    calc
      N*x.den=x.num.natAbs*C:=he
      _=x.num.natAbs*((C/G)*(x.den*k)):=by rw [←hk, hCG]
      _=_:=by ring
  exact ⟨k*x.num.natAbs,hN⟩

theorem prime_power_lcm_carrier (J:Finset ℕ) (q e:ℕ) (hq:q.Prime) (he0:0<e)
    (hpos:∀ j∈J,0<j) (he:q^e∣J.lcm id) :
    ∃ j∈J,q^e∣j := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    simp at he
    rcases he with h|h
    · exact False.elim (hq.ne_one h)
    · omega
  | @insert j J hj ih =>
    have hj0:0<j:=hpos j (Finset.mem_insert_self _ _)
    have hJpos:∀ x∈J,0<x:=fun x hx=>hpos x (Finset.mem_insert_of_mem hx)
    have hC:0<J.lcm id:=by
      apply Nat.pos_of_ne_zero
      simp only [ne_eq,Finset.lcm_eq_zero_iff]
      push_neg
      exact fun n hn=>(hJpos n hn).ne'
    rw [Finset.lcm_insert] at he
    change q^e∣Nat.lcm j (J.lcm id) at he
    have hn:0<Nat.lcm j (J.lcm id):=Nat.lcm_pos hj0 hC
    have hfac: e≤(Nat.lcm j (J.lcm id)).factorization q:=(hq.pow_dvd_iff_le_factorization hn.ne').mp he
    rw [Nat.factorization_lcm hj0.ne' hC.ne'] at hfac
    change e≤max (j.factorization q) ((J.lcm id).factorization q) at hfac
    rcases le_max_iff.mp hfac with h|h
    · exact ⟨j,Finset.mem_insert_self _ _,(hq.pow_dvd_iff_le_factorization hj0.ne').mpr h⟩
    · obtain ⟨x,hx,hd⟩:=ih hJpos ((hq.pow_dvd_iff_le_factorization hC.ne').mpr h)
      exact ⟨x,Finset.mem_insert_of_mem hx,hd⟩

/-- Extend prime-pole exclusion from exact unit mass to an arbitrary
target grid with denominator coprime to the prime. -/
theorem prime_pole_target_grid (J T:Finset ℕ) (p C D K:ℕ) (t:ℚ)
    (hp:p.Prime) (hC:0<C) (hD:0<D)
    (hpD:¬p∣D) (hpK:¬p∣K)
    (hJ:∀ j∈J,0<j∧j∣C)
    (hT:∀ n∈T,0<n∧n∣D)
    (ht:t.den∣K)
    (hs:(∑ j∈J,(1:ℚ)/(p*j:ℕ))+(∑ n∈T,(1:ℚ)/n)=t)
    (hsmall:(∑ j∈J,C/j)<p):J=∅:=by
  let N:=∑ j∈J,C/j
  let y:=∑ n∈T,(1:ℚ)/n
  have hy:y.den∣D:=by
    apply sum_den_dvd_common
    intro n hn
    have h:=Rat.den_dvd (1:ℤ) (n:ℤ)
    exact (by simpa [Rat.divInt_eq_div] using Int.natCast_dvd_natCast.mp h : ((1:ℚ)/n).den∣n).trans (hT n hn).2
  have hrow:(∑ j∈J,(1:ℚ)/(p*j:ℕ))=(N:ℚ)/(p*C:ℕ):=by
    dsimp [N]
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    have h:=hJ j hj
    have hEq:((C/j:ℕ):ℚ)*(j:ℚ)=C:=by exact_mod_cast Nat.div_mul_cancel h.2
    have hj0:(j:ℚ)≠0:=by exact_mod_cast h.1.ne'
    have hp0:(p:ℚ)≠0:=by exact_mod_cast hp.ne_zero
    have hC0:(C:ℚ)≠0:=by exact_mod_cast hC.ne'
    field_simp
    nlinarith [hEq]
  have hsum:(N:ℚ)/(p*C:ℕ)+y=t:=by rw [←hrow];exact hs
  have hden:((N:ℚ)/(p*C:ℕ)).den∣Nat.lcm K D:=by
    have he:(N:ℚ)/(p*C:ℕ)=t-y:=by linarith
    rw [he]
    exact (Rat.sub_den_dvd_lcm t y).trans (Nat.lcm_dvd (ht.trans (Nat.dvd_lcm_left _ _)) (hy.trans (Nat.dvd_lcm_right _ _)))
  have hc:p.Coprime (Nat.lcm K D):=by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    exact (hp.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul K D))).elim hpK hpD
  have hgd:Nat.gcd (p*C) (Nat.lcm K D)∣C:=by
    rw [Nat.Coprime.gcd_mul_left_cancel C hc]
    exact Nat.gcd_dvd_left _ _
  have hden2:((N:ℚ)/(p*C:ℕ)).den∣Nat.gcd (p*C) (Nat.lcm K D):=by
    have hh:=Rat.den_dvd (N:ℤ) ((p*C:ℕ):ℤ)
    exact Nat.dvd_gcd (by simpa [Rat.divInt_eq_div] using Int.natCast_dvd_natCast.mp hh) hden
  have hpass:p∣N:=by
    have h:=grid_numerator_divisibility N (p*C) C (Nat.mul_pos hp.pos hC) hC (dvd_mul_left C p) (hden2.trans hgd)
    simpa [Nat.mul_div_cancel _ hC] using h
  have hzero:N=0:=by
    by_contra! hne
    exact (not_le_of_gt hsmall) (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hpass)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have hpos:0<C/j:=Nat.div_pos (Nat.le_of_dvd hC (hJ j hj).2) (hJ j hj).1
  have hh:C/j≤N:=Finset.single_le_sum (f:=fun j=>C/j) (fun _ _=>Nat.zero_le _) hj
  omega

def gridMass (S : Finset ℕ) : ℚ := ∑ n∈S, (1:ℚ)/n
def poleCofactors (m:ℕ):Finset ℕ:=Finset.Icc 1 m
def poleGrid (m:ℕ):ℕ:=(poleCofactors m).lcm id
def poleBudget (m:ℕ):ℕ:=∑ j∈poleCofactors m,poleGrid m/j

theorem actual_prime_pole_target (S:Finset ℕ) (M p m K:ℕ)
    (hp:p.Prime) (hK:¬p∣K) (hm:M/p≤m)
    (hsmall:poleBudget m<p)
    (hS:∀ n∈S,0<n∧n≤M) (hgrid:(gridMass S).den∣K):
    ∀ n∈S,¬p∣n:=by
  classical
  let P:=S.filter (fun n=>p∣n)
  let J:=P.image (fun n=>n/p)
  let T:=S.filter (fun n=>¬p∣n)
  let C:=poleGrid m
  let D:=T.lcm id
  have hJ:J⊆poleCofactors m:=by
    intro j hj
    obtain ⟨n,hn,rfl⟩:=Finset.mem_image.mp hj
    have hn':=Finset.mem_filter.mp hn
    have hnpos:0<n:=(hS n hn'.1).1
    have hnp:p≤n:=Nat.le_of_dvd hnpos hn'.2
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos hnp hp.pos,(Nat.div_le_div_right (hS n hn'.1).2).trans hm⟩
  have hC:0<C:=Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun j hj=>(Nat.ne_of_gt (Finset.mem_Icc.mp hj).1)))
  have hD:0<D:=Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun n hn=>(hS n (Finset.mem_filter.mp hn).1).1.ne'))
  have hpD:¬p∣D:=by
    intro hd
    obtain ⟨n,hn,hpn⟩:=prime_power_lcm_carrier T p 1 hp (by decide) (fun n hn=>(hS n (Finset.mem_filter.mp hn).1).1) (by simpa [D] using hd)
    exact (Finset.mem_filter.mp hn).2 (by simpa using hpn)
  have hJ' :∀ j∈J,0<j∧j∣C:=fun j hj=>⟨(Finset.mem_Icc.mp (hJ hj)).1,Finset.dvd_lcm (hJ hj)⟩
  have hT':∀ n∈T,0<n∧n∣D:=fun n hn=>⟨(hS n (Finset.mem_filter.mp hn).1).1,Finset.dvd_lcm hn⟩
  have hinj:Set.InjOn (fun n:ℕ=>n/p) ↑P:=by
    intro n hn k hk he
    have h1:=Nat.div_mul_cancel (Finset.mem_filter.mp (show n∈P from hn)).2
    have h2:=Nat.div_mul_cancel (Finset.mem_filter.mp (show k∈P from hk)).2
    change n/p=k/p at he
    rw [he] at h1
    exact h1.symm.trans h2
  have hs:(∑ j∈J,(1:ℚ)/(p*j:ℕ))+(∑ n∈T,(1:ℚ)/n)=gridMass S:=by
    rw [Finset.sum_image hinj]
    have h: (∑ n∈P,(1:ℚ)/(p*(n/p):ℕ))=∑ n∈P,(1:ℚ)/n:=by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]
    rw [h]
    exact Finset.sum_filter_add_sum_filter_not S (fun n=>p∣n) _
  have hsmallJ:(∑ j∈J,C/j)<p:=
    (Finset.sum_le_sum_of_subset hJ).trans_lt hsmall
  have hz:=prime_pole_target_grid J T p C D K (gridMass S) hp hC hD hpD hK hJ' hT' hgrid hs hsmallJ
  intro n hn hpn
  have hnp:n∈P:=Finset.mem_filter.mpr ⟨hn,hpn⟩
  have hj:n/p∈J:=Finset.mem_image_of_mem _ hnp
  rw [hz] at hj
  exact Finset.notMem_empty _ hj

#print axioms actual_prime_pole_target
end Erdos287.CompactPole
