import EndpointHalfMass
import PowerLayerNormalization
open scoped BigOperators
namespace Erdos287

/-- In the universal LCM grid, the top dyadic carrier has a nonzero
mod-2 weight, whereas every other positive site at most M has zero
weight. Hence any integral reciprocal sum omits the carrier. -/
theorem top_dyadic_carrier_omitted (A:Finset ℕ) (M:ℕ) (hM:0<M)
    (hA:∀ n∈A,0<n ∧ n≤M)
    (hpass: (∑ n∈A,Nat.lcmUpto M/n)%2=0) :
    2^Nat.log 2 M∉A := by
  let e:=Nat.log 2 M
  let d:=2^e
  letI:Fact (Nat.Prime 2):=⟨Nat.prime_two⟩
  have hlt:M<2^(e+1):=Nat.lt_pow_succ_log_self (by decide) _
  have hd:d≤M:=Nat.pow_log_le_self 2 hM.ne'
  have hpow:d∣Nat.lcmUpto M:= (power_layer_lcm_unit M 2).1
  have hunit:((Nat.lcmUpto M/d:ℕ):ZMod 2)≠0:=(power_layer_lcm_unit M 2).2
  have hzero:∀ n∈A,n≠d→((Nat.lcmUpto M/n:ℕ):ZMod 2)=0:=by
    intro n hn hne
    have hdiv:¬d∣n:=by
      intro hh
      obtain ⟨k,hk⟩:=hh
      have hk0:0<k:=by
        by_contra! hz
        have hh:k=0:=by omega
        have hn0:n=0:=by simpa [hh] using hk
        exact (hA n hn).1.ne' hn0
      have hk1:k≠1:=by intro he; apply hne; simpa [he] using hk
      have h2:2≤k:=by omega
      have hh:=Nat.mul_le_mul_left d h2
      have hlt':M<d*2:=by simpa [d,pow_succ] using hlt
      have hmax: n≤M:=(hA n hn).2
      omega
    have hval:n.factorization 2<e:=by
      by_contra! hh
      exact hdiv ((Nat.prime_two.pow_dvd_iff_le_factorization (hA n hn).1.ne').mpr hh)
    have hnD:n∣Nat.lcmUpto M:=Finset.dvd_lcm (Finset.mem_Icc.mpr (hA n hn))
    have hD0:Nat.lcmUpto M≠0:=Nat.lcmUpto_ne_zero M
    have hW0:(Nat.lcmUpto M/n)≠0:=(Nat.div_pos (Nat.le_of_dvd (Nat.lcmUpto_pos M) hnD) (hA n hn).1).ne'
    have heq:(Nat.lcmUpto M/n)*n=Nat.lcmUpto M:=Nat.div_mul_cancel hnD
    have hf:=congrArg (fun k:ℕ=>k.factorization 2) heq
    rw [Nat.factorization_mul hW0 (hA n hn).1.ne',Finsupp.add_apply,Nat.factorization_lcmUpto M Nat.prime_two] at hf
    have hW:2∣Nat.lcmUpto M/n:=(Nat.prime_two.dvd_iff_one_le_factorization hW0).mpr (by omega)
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hW
  intro hh
  change d∈A at hh
  have hs:(∑ n∈A,((Nat.lcmUpto M/n:ℕ):ZMod 2))=0:=by
    rw [←Nat.cast_sum]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr hpass)
  rw [←Finset.sum_erase_add _ _ hh] at hs
  have hz:(∑ n∈A.erase d,((Nat.lcmUpto M/n:ℕ):ZMod 2))=0:=Finset.sum_eq_zero
    (fun n hn=>hzero n (Finset.mem_erase.mp hn).2 (Finset.mem_erase.mp hn).1)
  rw [hz,zero_add] at hs
  exact hunit hs

/-- The full even backbone necessarily includes the top dyadic carrier
in any sum-one span; independent odd corrections cannot repair its
failure to be integral. -/
theorem even_backbone_sum_one_impossible (A:Finset ℕ) (a M:ℕ)
    (ha:0<a) (ham:a<M) (hA:A⊆Finset.Icc a M) (hM:M∈A)
    (hback:∀ n∈Finset.Icc a M,n%2=0→n∈A)
    (hs:(∑ n∈A,(1:ℚ)/n)=1) : False := by
  have hM0:0<M:=by omega
  let e:=Nat.log 2 M
  have hhalf:=reciprocal_endpoint_half A a M ha ham hA hM hs
  have he:0<e:=by
    have hlog:1≤Nat.log 2 M:=Nat.le_log_of_pow_le (by decide) (by simp;omega)
    exact hlog
  have hlt:M<2^(e+1):=Nat.lt_pow_succ_log_self (by decide) _
  have hd:2^e≤M:=Nat.pow_log_le_self 2 hM0.ne'
  have hda:a≤2^e:=by rw [pow_succ] at hlt; omega
  have hmod:2^e%2=0:=Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self _ he.ne')
  have hmem:=hback _ (Finset.mem_Icc.mpr ⟨hda,hd⟩) hmod
  have hA':∀ n∈A,0<n ∧ n≤M:=fun n hn=>⟨ha.trans_le (Finset.mem_Icc.mp (hA hn)).1,(Finset.mem_Icc.mp (hA hn)).2⟩
  have hp:2∣Nat.lcmUpto M:=Finset.dvd_lcm (Finset.mem_Icc.mpr (by omega))
  exact top_dyadic_carrier_omitted A M hM0 hA' (sum_one_modular_pass A M 2 hA' hp hs) hmem
#print axioms top_dyadic_carrier_omitted
#print axioms even_backbone_sum_one_impossible
end Erdos287
