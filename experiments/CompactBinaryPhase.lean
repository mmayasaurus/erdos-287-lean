import CompactSparsePeriodRecurrence
namespace CompactWideRecurrence
set_option maxHeartbeats 0

def phasePower (p n:ℕ):ℕ:=Nat.log 2 (p^(Nat.log p (2^n)))
def phaseBand (p n:ℕ):ℕ:=n-phasePower p n
def phaseFine (p n:ℕ):ℕ:=(200*2^(phasePower p n))/(p^(Nat.log p (2^n)))

theorem phase_props {p n:ℕ} (hp:1<p):
    phasePower p n≤n ∧ phaseBand p n≤Nat.log 2 p+1 ∧ 100≤phaseFine p n ∧ phaseFine p n≤200 := by
  let a:=Nat.log p (2^n)
  let j:=phasePower p n
  have hpa:0<p^a:=pow_pos (by omega) _
  have h1:2^j≤p^a:=Nat.pow_log_le_self _ hpa.ne'
  have h2:p^a<2^(j+1):=Nat.lt_pow_succ_log_self (by decide) _
  have h3:p^a≤2^n:=Nat.pow_log_le_self _ (by positivity)
  have h4:2^n<p^(a+1):=Nat.lt_pow_succ_log_self hp _
  have hj:j≤n:=by
    by_contra! hn
    have hh:=Nat.pow_le_pow_right (by decide:0<2) (show n+1≤j by omega)
    rw [pow_succ] at hh
    omega
  have hbound:n≤j+(Nat.log 2 p+1):=by
    have hp2:p<2^(Nat.log 2 p+1):=Nat.lt_pow_succ_log_self (by decide) _
    have hmul:=Nat.mul_lt_mul_of_pos_left hp2 hpa
    have hmul2:=Nat.mul_lt_mul_of_pos_right h2 (show 0<2^(Nat.log 2 p+1) by positivity)
    have htotal:2^n<2^(j+1+(Nat.log 2 p+1)):=by
      rw [pow_succ] at h4
      rw [pow_add]
      exact h4.trans (hmul.trans hmul2)
    by_contra! h
    have hh:=Nat.pow_le_pow_right (by decide:0<2) (show j+1+(Nat.log 2 p+1)≤n by omega)
    omega
  refine ⟨hj,by dsimp [phaseBand];omega,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le hpa).mpr
    change 100*p^a≤200*2^j
    rw [pow_succ] at h2
    omega
  · have hh:200*2^j<201*p^a:=by
      have hm:=Nat.mul_le_mul_left 200 h1
      omega
    change 200*2^j/p^a≤200
    have :=(Nat.div_lt_iff_lt_mul hpa).mpr hh
    omega

theorem phase_ratio {p n m:ℕ} (hp:1<p) (hnm:n≤m)
    (hb:phaseBand p n=phaseBand p m) (hf:phaseFine p n=phaseFine p m):
    100*p^(Nat.log p (2^m)-Nat.log p (2^n))<101*2^(m-n) ∧
    100*2^(m-n)<101*p^(Nat.log p (2^m)-Nat.log p (2^n)) := by
  let a:=Nat.log p (2^n)
  let b:=Nat.log p (2^m)
  let j:=phasePower p n
  let k:=phasePower p m
  let t:=phaseFine p n
  have hab:a≤b:=Nat.log_mono_right (Nat.pow_le_pow_right (by decide) hnm)
  have hjk:j≤k:=Nat.log_mono_right (Nat.pow_le_pow_right (by omega) hab)
  have hj:j≤n:=(phase_props hp).1
  have hk:k≤m:=(phase_props hp).1
  change n-j=m-k at hb
  have hdiff:k-j=m-n:=by omega
  have hpa:0<p^a:=pow_pos (by omega) _
  have hpb:0<p^b:=pow_pos (by omega) _
  have ht:100≤t:=(phase_props hp).2.2.1
  have hna:t*p^a≤200*2^j:=(Nat.le_div_iff_mul_le hpa).mp le_rfl
  have hnb:200*2^j<(t+1)*p^a:=(Nat.div_lt_iff_lt_mul hpa).mp (by change t<t+1;omega)
  have hma:t*p^b≤200*2^k:=(Nat.le_div_iff_mul_le hpb).mp (by change t≤phaseFine p m;rw [←hf])
  have hmb:200*2^k<(t+1)*p^b:=(Nat.div_lt_iff_lt_mul hpb).mp (by change phaseFine p m<t+1;rw [←hf];omega)
  have hpowp:p^b=p^a*p^(b-a):=by rw [←pow_add,Nat.add_sub_of_le hab]
  have hpow2:2^k=2^j*2^(m-n):=by rw [←pow_add,←hdiff,Nat.add_sub_of_le hjk]
  rw [hpowp,hpow2] at hma hmb
  have h1:t*p^(b-a)<(t+1)*2^(m-n):=by
    have h':=Nat.mul_lt_mul_of_pos_right hnb (show 0<2^(m-n) by positivity)
    have hh:p^a*(t*p^(b-a))<p^a*((t+1)*2^(m-n)):=by nlinarith
    exact (Nat.mul_lt_mul_left hpa).1 hh
  have h2:t*2^(m-n)<(t+1)*p^(b-a):=by
    have h':=Nat.mul_le_mul_right (2^(m-n)) hna
    have hh:p^a*(t*2^(m-n))<p^a*((t+1)*p^(b-a)):=by nlinarith
    exact (Nat.mul_lt_mul_left hpa).1 hh
  change 100*p^(b-a)<101*2^(m-n) ∧ 100*2^(m-n)<101*p^(b-a)
  constructor
  · by_contra! h
    have hz:2^(m-n)≤p^(b-a):=by omega
    have hh:=Nat.mul_le_mul_left (t-100) hz
    have he:t=100+(t-100):=by omega
    nlinarith
  · by_contra! h
    have hz:p^(b-a)≤2^(m-n):=by omega
    have hh:=Nat.mul_le_mul_left (t-100) hz
    have he:t=100+(t-100):=by omega
    nlinarith
#print axioms phase_props
#print axioms phase_ratio
end CompactWideRecurrence
