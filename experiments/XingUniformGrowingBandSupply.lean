import XingCofactorBandPNTSites
open scoped BigOperators Topology
open Filter
namespace Erdos287
open Classical
noncomputable section

/-- A uniform construction of arbitrarily many prime bands, using
the PNT at individual rescaled endpoints, rather than one threshold
for every possible band count. The explicit size conditions allow
the band count to grow with M. -/
theorem xing_uniform_growing_band_supply :
    ∃ B:ℕ,∀ M N:ℕ,∀ K a:ℕ,
      0<a→2*a≤M→
      (∀ i<N, B≤4*(M/(16*2^i)))→
      (∀ i<N, 144*2^i≤M)→
      (∀ i<N, ∀ p:ℕ,p.Prime→3*(M/(16*2^i))<p→p≤4*(M/(16*2^i))→
        ¬p∣K∧M/p≤8*2^N∧7*((8*2^N:ℕ):ℝ)<Real.log (p:ℝ)∧8*2^N<p)→
      ∃ F⊆Finset.Icc a M,
        (N:ℝ)*(M:ℝ)/64≤(F.card:ℝ)*Real.log M ∧
        (∀ n∈F,∃ p e:ℕ,p.Prime∧0<e∧M/p^e≤8*2^N∧0<8*2^N∧
          7*((8*2^N:ℕ):ℝ)<Real.log (p:ℝ)∧¬p^e∣K∧p^e∣n) := by
  obtain ⟨B,hB⟩:=eventually_prime_count_band (3/4) 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨max B 2,?_⟩
  intro M N K a ha haM hBsize hsize hrow
  let I:=Finset.range N
  let d:=fun i:ℕ=>2^i
  let W:=fun i:ℕ=>M/(16*d i)
  let C:=fun i:ℕ=>Finset.Icc (3*d i) (4*d i)
  have hD:∀ i,0<d i:=fun _=>pow_pos (by decide) _
  have hW:∀ i∈I,8≤W i:=by
    intro i hi
    apply (Nat.le_div_iff_mul_le (by dsimp [d];positivity :0<16*d i)).mpr
    have hh:=hsize i (Finset.mem_range.mp hi)
    dsimp [d] at *
    omega
  have hcount:∀ i∈I,∃ Q:Finset ℕ,
      (W i:ℝ)/2≤(Q.card:ℝ)*Real.log (4*(W i:ℝ))∧
      ∀ p∈Q,p.Prime∧3*W i<p∧p≤4*W i:=by
    intro i hi
    obtain ⟨Q,hc,hq⟩:=hB (4*W i) ((le_max_left _ _).trans (hBsize i (Finset.mem_range.mp hi)))
    push_cast at hc
    norm_num at hc
    refine ⟨Q,by linarith,?_⟩
    intro p hp
    obtain ⟨hpr,hlo,hup⟩:=hq p hp
    push_cast at hlo hup
    exact ⟨hpr,by exact_mod_cast (show (3:ℝ)*W i<p by linarith),by exact_mod_cast (show (p:ℝ)≤4*W i by linarith)⟩
  let Q:=fun i:ℕ=>if h:i∈I then Classical.choose (hcount i h) else ∅
  have hQ:∀ i∈I,(W i:ℝ)/2≤((Q i).card:ℝ)*Real.log (4*(W i:ℝ))∧
      ∀ p∈Q i,p.Prime∧3*W i<p∧p≤4*W i:=by
    intro i hi
    simpa [Q,hi] using Classical.choose_spec (hcount i hi)
  have hgeo:∀ i∈I,∀ p∈Q i,∀ j∈C i,j*p∈Finset.Icc a M:=by
    intro i hi p hp j hj
    obtain ⟨_,hpl,hpu⟩:=(hQ i hi).2 p hp
    obtain ⟨hjl,hju⟩:=Finset.mem_Icc.mp hj
    have hWlo: M<16*d i*(W i+1):=by
      have h:=Nat.mod_lt M (show 0<16*d i by positivity)
      have he:=Nat.div_add_mod M (16*d i)
      change 16*d i*W i+M%(16*d i)=M at he
      nlinarith
    have hWhi:16*d i*W i≤M:=by
      have h:=Nat.div_mul_le_self M (16*d i)
      simpa [W,Nat.mul_comm] using h
    have hh:8≤W i:=hW i hi
    have h1:9*d i*W i≤j*p:=by
      nlinarith [Nat.mul_le_mul hjl hpl.le]
    have h2:j*p≤16*d i*W i:=by nlinarith [Nat.mul_le_mul hju hpu]
    have hlo:M≤2*j*p:=by
      have h3:=Nat.mul_le_mul_left (2*d i) hh
      nlinarith
    exact Finset.mem_Icc.mpr ⟨by nlinarith,h2.trans hWhi⟩
  have hq:∀ i∈I,∀ p∈Q i,p.Prime∧¬p∣K∧M/p≤8*2^N∧
      7*((8*2^N:ℕ):ℝ)<Real.log (p:ℝ)∧8*2^N<p:=by
    intro i hi p hp
    obtain ⟨hpr,hl,hu⟩:=(hQ i hi).2 p hp
    exact ⟨hpr,hrow i (Finset.mem_range.mp hi) p hpr hl hu⟩
  have hC:∀ i∈I,∀ j∈C i,0<j∧j≤8*2^N:=by
    intro i hi j hj
    have hd:d i≤2^N:=Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp hi).le
    obtain ⟨hjl,hju⟩:=Finset.mem_Icc.mp hj
    exact ⟨by have :=hD i;omega,by omega⟩
  have hdj:(↑I:Set ℕ).PairwiseDisjoint Q:=by
    intro i hi j hj hne
    have hhalf (i j:ℕ) (hh:i<j):2*W j≤W i:=by
      have hd:2*d i≤d j:=by
        dsimp [d]
        rw [←pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have h1:16*d j*W j≤M:=by
        have h:=Nat.div_mul_le_self M (16*d j)
        simpa [W,Nat.mul_comm] using h
      apply (Nat.le_div_iff_mul_le (by dsimp [d];positivity :0<16*d i)).mpr
      nlinarith [Nat.mul_le_mul_right (16*W j) hd]
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨_,h1,h2⟩:=(hQ i hi).2 p hp
    obtain ⟨_,h3,h4⟩:=(hQ j hj).2 p hq
    rcases lt_or_gt_of_ne hne with h|h
    · have :=hhalf i j h
      omega
    · have :=hhalf j i h
      omega
  let F:=I.biUnion (fun i=>(Q i×ˢC i).image (fun v=>v.2*v.1))
  have hinj (i:ℕ) (hi:i∈I):Set.InjOn (fun v:ℕ×ℕ=>v.2*v.1) (↑(Q i×ˢC i):Set (ℕ×ℕ)):=by
    intro v hv w hw he
    change v.2*v.1=w.2*w.1 at he
    obtain ⟨hvQ,hvC⟩:=Finset.mem_product.mp hv
    obtain ⟨hwQ,hwC⟩:=Finset.mem_product.mp hw
    have hp:v.1.Prime:=(hq i hi _ hvQ).1
    have hdiv:v.1∣w.2*w.1:=by rw [←he];exact dvd_mul_left _ _
    have hnot:¬v.1∣w.2:=fun h=>(not_le_of_gt ((hC i hi _ hwC).2.trans_lt (hq i hi _ hvQ).2.2.2.2)) (Nat.le_of_dvd (hC i hi _ hwC).1 h)
    have hpw:v.1∣w.1:=(hp.dvd_mul.mp hdiv).resolve_left hnot
    have heq:v.1=w.1:=((hq i hi _ hwQ).1.eq_one_or_self_of_dvd _ hpw).resolve_left hp.ne_one
    have h2:v.2=w.2:=by rw [heq] at he;exact Nat.eq_of_mul_eq_mul_right (hq i hi _ hwQ).1.pos he
    exact Prod.ext heq h2
  have hum:(↑I:Set ℕ).PairwiseDisjoint (fun i=>(Q i×ˢC i).image (fun v=>v.2*v.1)):=by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro n hn hm
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨w,hw,he⟩:=Finset.mem_image.mp hm
    obtain ⟨hvQ,hvC⟩:=Finset.mem_product.mp hv
    obtain ⟨hwQ,hwC⟩:=Finset.mem_product.mp hw
    have hp:v.1.Prime:=(hq i hi _ hvQ).1
    have hdiv:v.1∣w.2*w.1:=by rw [he];exact dvd_mul_left _ _
    have hnot:¬v.1∣w.2:=fun h=>(not_le_of_gt ((hC j hj _ hwC).2.trans_lt (hq i hi _ hvQ).2.2.2.2)) (Nat.le_of_dvd (hC j hj _ hwC).1 h)
    have hpw:v.1∣w.1:=(hp.dvd_mul.mp hdiv).resolve_left hnot
    have heq:v.1=w.1:=((hq j hj _ hwQ).1.eq_one_or_self_of_dvd _ hpw).resolve_left hp.ne_one
    exact Finset.disjoint_left.mp (hdj hi hj hne) hvQ (by rwa [heq])
  have hcard:F.card=∑ i∈I,(Q i).card*(C i).card:=by
    rw [Finset.card_biUnion hum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.card_image_of_injOn (hinj i hi),Finset.card_product]
  have hbandcount:∀ i∈I,(M:ℝ)/64≤((Q i).card:ℝ)*(C i).card*Real.log M:=by
    intro i hi
    have hcc:(C i).card=d i+1:=by dsimp [C];rw [Nat.card_Icc];omega
    have hWpos:0<W i:=by have h:=hW i hi;omega
    have hWle:4*W i≤M:=by
      have h:=Nat.div_mul_le_self M (16*d i)
      change W i*(16*d i)≤M at h
      have hd:=hD i
      nlinarith
    have hWler:(4:ℝ)*(W i:ℝ)≤M:=by exact_mod_cast hWle
    have hlog:=Real.log_le_log (show (0:ℝ)<4*(W i:ℝ) by positivity) hWler
    have hc: (W i:ℝ)/2≤((Q i).card:ℝ)*Real.log M:=(hQ i hi).1.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    have hWlo:M<16*d i*(W i+1):=by
      have h:=Nat.mod_lt M (show 0<16*d i by positivity)
      have he:=Nat.div_add_mod M (16*d i)
      change 16*d i*W i+M%(16*d i)=M at he
      nlinarith
    have hWr:(M:ℝ)<16*(d i:ℝ)*(W i+1):=by exact_mod_cast hWlo
    have hW8:(8:ℝ)≤W i:=by exact_mod_cast hW i hi
    have hdc:(0:ℝ)<d i:=by exact_mod_cast hD i
    rw [hcc,Nat.cast_add,Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_right hc (show (0:ℝ)≤d i+1 by positivity),mul_le_mul_of_nonneg_left hW8 hdc.le]
  refine ⟨F,?_,?_,?_⟩
  · intro n hn
    obtain ⟨i,hi,hn⟩:=Finset.mem_biUnion.mp hn
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hvQ,hvC⟩:=Finset.mem_product.mp hv
    exact hgeo i hi _ hvQ _ hvC
  · rw [hcard];push_cast
    rw [Finset.sum_mul]
    have h:=Finset.sum_le_sum hbandcount
    simpa [I,div_eq_mul_inv,mul_assoc] using h
  · intro n hn
    obtain ⟨i,hi,hn⟩:=Finset.mem_biUnion.mp hn
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hvQ,hvC⟩:=Finset.mem_product.mp hv
    obtain ⟨hp,hk,hh,hl,_⟩:=hq i hi _ hvQ
    exact ⟨v.1,1,hp,by decide,by simpa using hh,by positivity,hl,by simpa using hk,by simp⟩
#print axioms xing_uniform_growing_band_supply
end
end Erdos287
