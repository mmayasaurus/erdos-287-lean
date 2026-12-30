import CompactPolynomialTrimDepth
open scoped BigOperators
namespace Erdos287.FreeLayerLift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem trim_power_upper (p T:ℕ) (hT:0<T):
    p^(Nat.log p T+2)≤p^2*T:=by
  rw [pow_add]
  calc
    p^Nat.log p T*p^2≤T*p^2:=Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ hT.ne')
    _=p^2*T:=Nat.mul_comm _ _

theorem uniform_tag_bound (C x L V:ℕ) (hx:1≤x) (hL:L+1≤4*x) (hV:V≤8*x):
    2*(C+160000*(L+1)^2+2*V+1000)+3≤(2*C+5123000)*x^2 := by
  have hL2: (L+1)^2≤(4*x)^2:=Nat.pow_le_pow_left hL _
  have hx2:1≤x^2:=Nat.one_le_pow _ _ (by omega)
  have hxx:x≤x^2:=by nlinarith
  have hc:=Nat.mul_le_mul_left (2*C) hx2
  nlinarith only [hL2,hV,hx2,hxx,hc]

theorem uniform_low_tag_bound (D x A L V:ℕ) (hx:1≤x) (hL:L+1≤2*(A+1)*x^5) (hV:V≤8*x):
    2*(D+160000*(L+1)^2+2*V+1000)+3≤(2*D+1280000*(A+1)^2+3000)*x^10 := by
  have hL2:(L+1)^2≤(2*(A+1)*x^5)^2:=Nat.pow_le_pow_left hL _
  have hx10:1≤x^10:=Nat.one_le_pow _ _ (by omega)
  have hxx:x≤x^10:=by simpa using Nat.pow_le_pow_right (show 0<x by omega) (show 1≤10 by decide)
  have hc:=Nat.mul_le_mul_left (2*D) hx10
  nlinarith only [hL2,hV,hx10,hxx,hc]

theorem uniform_trim_final_bound (x H A E M T':ℕ) (hx:1≤x) (hH:H≤x) (hH8:H+8≤9*x)
    (hM:M≤A*x^4) (hT':T'≤E*x^10):
    1000+M*((H+8)*H*H)+T'*(H*M)≤(1000+9*A+E*A)*x^15 := by
  have ha:M*((H+8)*H*H)≤9*A*x^7:=by
    calc
      _≤(A*x^4)*(9*x*x*x):=Nat.mul_le_mul hM (Nat.mul_le_mul (Nat.mul_le_mul hH8 hH) hH)
      _=9*A*x^7:=by ring
  have hb:T'*(H*M)≤E*A*x^15:=by
    calc
      _≤(E*x^10)*(x*(A*x^4)):=Nat.mul_le_mul hT' (Nat.mul_le_mul hH hM)
      _=E*A*x^15:=by ring
  have hc:9*A*x^7≤9*A*x^15:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have hd:1000≤1000*x^15:=by simpa using Nat.mul_le_mul_left 1000 (Nat.one_le_pow 15 x (by omega))
  calc
    _≤1000*x^15+9*A*x^15+E*A*x^15:=Nat.add_le_add (Nat.add_le_add hd (ha.trans hc)) hb
    _=(1000+9*A+E*A)*x^15:=by ring

theorem polynomial_trim_growth (C D H:ℕ) (I:Finset ℕ)
    (hH:3≤H) (hI:∀ p∈I,p.Prime∧p≤H):
    let L:=2*I.card+1
    let T:=2*(C+160000*(L+1)^2+2*max H 8+1000)+3
    let R:=fun p:ℕ=>Nat.log p T+2
    let M:=I.sup (fun q=>q^R q)
    let Z:=∑ q∈I,q^R q
    let L':=2*Z+1
    let T':=2*(D+160000*(L'+1)^2+2*max H 8+1000)+3
    let Bmin:=1000+M*((H+8)*H*H)+T'*(H*M)
    let A:=2*C+5123000
    let E:=2*D+1280000*(A+1)^2+3000
    T≤A*(H+1)^2 ∧ M≤A*(H+1)^4 ∧ Z≤A*(H+1)^5 ∧
       T'≤E*(H+1)^10 ∧ Bmin≤(1000+9*A+E*A)*(H+1)^15 := by
  intro L T R M Z L' T' Bmin A E
  let x:=H+1
  have hx:1≤x:=by dsimp [x];omega
  have hcard:I.card≤x:=by
    have hs:I⊆Finset.range (H+1):=fun p hp=>Finset.mem_range.mpr (by have :=(hI p hp).2;omega)
    simpa [x] using Finset.card_le_card hs
  have hL:L+1≤4*x:=by dsimp [L];omega
  have hmax:max H 8≤8*x:=by dsimp [x];omega
  have hT:T≤A*x^2:=uniform_tag_bound C x L (max H 8) hx hL hmax
  have hpw:∀ p∈I,p^R p≤A*x^4:=by
    intro p hp
    have hpx:p≤x:=by dsimp [x];have :=(hI p hp).2;omega
    calc
      p^R p≤p^2*T:=trim_power_upper p T (by dsimp [T];omega)
      _≤x^2*(A*x^2):=Nat.mul_le_mul (Nat.pow_le_pow_left hpx _) hT
      _=A*x^4:=by ring
  have hM:M≤A*x^4:=Finset.sup_le hpw
  have hZ:Z≤A*x^5:=by
    calc
      Z≤∑ p∈I,A*x^4:=Finset.sum_le_sum hpw
      _=I.card*(A*x^4):=by simp
      _≤x*(A*x^4):=Nat.mul_le_mul_right _ hcard
      _=A*x^5:=by ring
  have hx5:1≤x^5:=Nat.one_le_pow _ _ (by omega)
  have hL':L'+1≤2*(A+1)*x^5:=by
    dsimp [L']
    nlinarith only [hZ,hx5]
  have hT':T'≤E*x^10:=uniform_low_tag_bound D x A L' (max H 8) hx hL' hmax
  have hHx:H≤x:=by dsimp [x];omega
  have hH8:H+8≤9*x:=by dsimp [x];omega
  exact ⟨hT,hM,hZ,hT',uniform_trim_final_bound x H A E M T' hx hHx hH8 hM hT'⟩
#print axioms polynomial_trim_growth
end Erdos287.FreeLayerLift
