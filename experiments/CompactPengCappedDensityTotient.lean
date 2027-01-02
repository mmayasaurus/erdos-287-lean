-- Prime-modulus totient calculation adapted from Peng SinglePrimeMoment/CRT.lean.
import CompactPengCappedPrimeErrorPayment
namespace Erdos287.CompactPole
noncomputable section
open Set
set_option maxHeartbeats 1000000

theorem compact_totient_mul_of_prime_support {a W:ℕ} (ha:0<a)
    (hprimes:∀ p:ℕ,p.Prime→p∣a→p∣W):
    Nat.totient (a*W)=a*Nat.totient W:=by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases ha1:a=1
    · subst a; simp
    obtain ⟨p,hp,hpa⟩:=Nat.exists_prime_and_dvd ha1
    let b:=a/p
    have hb:0<b:=Nat.div_pos (Nat.le_of_dvd ha hpa) hp.pos
    have hba:b<a:=Nat.div_lt_self ha hp.one_lt
    have heq:p*b=a:=Nat.mul_div_cancel' hpa
    have hpW:=hprimes p hp hpa
    have hbpr:∀ q:ℕ,q.Prime→q∣b→q∣W:=fun q hq hqb=>
      hprimes q hq (hqb.trans (by rw [←heq];exact dvd_mul_left _ _))
    calc
      Nat.totient (a*W)=Nat.totient (p*(b*W)):=by rw [←heq];ring_nf
      _=p*Nat.totient (b*W):=Nat.totient_mul_of_dvd (dvd_mul_of_dvd_right hpW b)
      _=p*(b*Nat.totient W):=by rw [ih b hba hb hbpr]
      _=a*Nat.totient W:=by rw [←mul_assoc,heq]

theorem compact_tuple_prime_modulus_totient {k:ℕ} (W a:ℕ)
    (ha:0<a) (hW:0<W) (hprimes:∀ p:ℕ,p.Prime→p∣a→p∣W)
    (d:(Fin k→ℕ)×(Fin k→ℕ)) (hd:compactTupleAllowed W d):
    Nat.totient (a*W*(∏ i,Nat.lcm (d.1 i) (d.2 i)))=
      a*W.totient*(∏ i,(Nat.lcm (d.1 i) (d.2 i)).totient):=by
  let q:Fin k→ℕ:=fun i=>Nat.lcm (d.1 i) (d.2 i)
  have hWj(i:Fin k):W.Coprime (q i):=
    Nat.Coprime.of_dvd_right (Nat.lcm_dvd_mul _ _) ((hd.2.1 i).1.symm.mul_right (hd.2.1 i).2.symm)
  have hWq:W.Coprime (∏ i,q i):=Nat.Coprime.prod_right (fun i _=>hWj i)
  have haq:a.Coprime (∏ i,q i):=by
    apply Nat.coprime_of_dvd'
    intro p hp hpa hpq
    exact hWq.gcd_eq_one ▸ Nat.dvd_gcd (hprimes p hp hpa) hpq
  have hφ:Nat.totient (∏ i,q i)=∏ i,Nat.totient (q i):=
    ArithmeticFunction.IsMultiplicative.map_prod q ArithmeticFunction.isMultiplicative_totient Finset.univ (fun i _ j _ hij=>hd.2.2 hij)
  change Nat.totient (a*W*(∏ i,q i))=a*W.totient*(∏ i,(q i).totient)
  rw [Nat.totient_mul (haq.mul_left hWq),compact_totient_mul_of_prime_support ha hprimes,hφ]

theorem compact_tuple_prime_density {k:ℕ} (W a:ℕ) (ha:0<a) (hW:0<W)
    (hprimes:∀ p:ℕ,p.Prime→p∣a→p∣W) (d:(Fin k→ℕ)×(Fin k→ℕ)) (hd:compactTupleAllowed W d):
    (a:ℝ)/(Nat.totient (a*W*(∏ i,Nat.lcm (d.1 i) (d.2 i)))) =
      (W.totient:ℝ)⁻¹*(∏ i,((Nat.lcm (d.1 i) (d.2 i)).totient:ℝ))⁻¹:=by
  rw [compact_tuple_prime_modulus_totient W a ha hW hprimes d hd]
  push_cast
  have hane:(a:ℝ)≠0:=by positivity
  field_simp [hane]
#print axioms compact_tuple_prime_modulus_totient
#print axioms compact_tuple_prime_density
end
end Erdos287.CompactPole
