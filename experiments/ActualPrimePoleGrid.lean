import PrimePoleTerminalGrid
open scoped BigOperators
namespace Erdos287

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

/-- If a prime lies in the top cofactor band and is larger than
the bounded cofactor budget, a terminal-grid baseline cannot
retain its K-multiple. -/
theorem complete_reserve_grid_obstruction (S:Finset ℕ) (a M K p:ℕ)
    (hp:p.Prime) (hK:0<K) (hpK:K<p)
    (hlo:a<K*p) (hhi:K*p≤M) (hm:M/p≤2*K)
    (hsmall:poleBudget (2*K)<p)
    (hS:∀ n∈S,0<n∧n≤M) (hgrid:(gridMass S).den∣K):
    K*p∉S:=by
  intro hn
  have hnot:¬p∣K:=fun h=>not_lt_of_ge (Nat.le_of_dvd hK h) hpK
  exact actual_prime_pole_target S M p (2*K) K hp hnot hm hsmall hS hgrid _ hn (dvd_mul_left p K)

#print axioms actual_prime_pole_target
#print axioms complete_reserve_grid_obstruction
end Erdos287
