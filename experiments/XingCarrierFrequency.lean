import XingCarrierMissing
import XingCarrierDeletion
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Turn a weighted certificate into a bound on actual integer phase distances. -/
theorem xing_frequency_budget
    (A S D P:Finset ℕ) (C:ℕ→ℕ→Finset ℕ) (B:ℕ→ℕ)
    (eligible:ℕ→Finset ℕ) (w:ℕ→ℕ→ℕ) (Q T k:ℕ) (h:ℤ)
    (hm:∀ a∈A,0<a ∧ (a:ℤ)<2*h ∧ 2*h+(a:ℤ)<2*(Q:ℤ))
    (hcover:∀ v:ℕ,(∀ q∈P,q∣v)→Q∣v)
    (hC:∀ a∈A,∀ q∈P,C a q⊆S)
    (hB:∀ a∈A,∀ q∈P,B a≤∑ n∈C a q,w a n)
    (hel:∀ a∈A,∀ q∈P,∀ n∈C a q,a∈eligible n)
    (hp:∀ n∈S,∀ a∈eligible n,
      (∑ b∈(eligible n).filter (fun b=>b≤a),w b n)≤min T (a^2*(Q/n)^2))
    (hcar:∀ a∈A,∀ q∈P,∀ n∈C a q,0<n ∧ a∣n ∧ q∣n)
    (hk:D.card≤k):
    (∑ a∈A,B a)≤(∑ n∈S\D, (2*(xingDist h n).toNat)^2*(Q/n)^2)+k*T := by
  classical
  have hx:∀ a:ℕ, a∈A → ∃ q∈P,¬(q:ℤ)∣(a:ℤ)*xingNearest h a:=by
    intro a ha
    exact xing_missing_power_choice P Q h a (hm a ha).1 (hm a ha).2.1 (hm a ha).2.2 hcover
  let chosen:ℕ→ℕ:=fun a=>if ha:a∈A then Classical.choose (hx a ha) else 0
  have hchosen:∀ a∈A,chosen a∈P ∧ ¬(chosen a:ℤ)∣(a:ℤ)*xingNearest h a:=by
    intro a ha
    simpa only [chosen,dif_pos ha] using Classical.choose_spec (hx a ha)
  apply carrier_deletion_budget A S D C chosen B (fun n=>2*(xingDist h n).toNat)
    eligible w Q T k
  · intro a ha; exact hC a ha _ (hchosen a ha).1
  · intro a ha; exact hB a ha _ (hchosen a ha).1
  · intro a ha n hn; exact hel a ha _ (hchosen a ha).1 n hn
  · exact hp
  · intro a ha n hn hd
    obtain ⟨hnpos,han,hqn⟩:=hcar a ha _ (hchosen a ha).1 n hn
    obtain ⟨d,hdn⟩:=han
    have hdpos:0<d:=by
      by_contra! hh
      have hz:d=0:=by omega
      rw [hdn,hz,mul_zero] at hnpos
      omega
    have ha':0<(a:ℤ):=by exact_mod_cast (hm a ha).1
    have hd':0<(d:ℤ):=by exact_mod_cast hdpos
    have hqn':(chosen a:ℤ)∣(a:ℤ)*(d:ℤ):=by exact_mod_cast (show chosen a∣a*d by rwa [←hdn])
    have H:=xing_missing_distance h a d (chosen a) ha' hd' hqn' (hchosen a ha).2
    have hn' : (n:ℤ)=(a:ℤ)*(d:ℤ):=by exact_mod_cast hdn
    rw [←hn'] at H
    omega
  · exact hk

#print axioms xing_frequency_budget
end Erdos287
