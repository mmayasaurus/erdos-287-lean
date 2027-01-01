import XingSmoothCofactorCount
import SelbergOddSquarefree
open scoped BigOperators
namespace Erdos287
set_option maxHeartbeats 500000

/-- Explicit squarefree odd cofactor supply in a relative interval.
The square-root error is retained rather than hidden in an asymptotic. -/
theorem xing_odd_squarefree_interval (u v q:ℕ) (hu:0<u) (huv:u≤v)
    (hq:q.Prime) (hq3:3≤q) :
    ((13:ℝ)/60)*((v-u)/2:ℕ) ≤
      (((Finset.Icc u v).filter fun n=>Odd n∧Squarefree n∧¬q∣n).card:ℝ)+v.sqrt+2 := by
  classical
  let H:ℕ:=(v-u)/2
  let a:ℕ:=u+(1-u%2)
  have ha:Odd a:=⟨a/2,by dsimp [a]; omega⟩
  have ha0:0<a:=by dsimp [a]; omega
  have hva:∀ i<H,a+2*i≤v:=by
    intro i hi
    dsimp [a,H] at *
    omega
  have h:=odd_squarefree_two_prime_density H a v q 5 ha ha0 hva hq (by decide) hq3 (by decide)
  let G:Finset ℕ:=(Finset.range H).filter (fun i=>Squarefree (a+2*i)∧¬q∣a+2*i∧¬5∣a+2*i)
  let S:Finset ℕ:=(Finset.Icc u v).filter fun n=>Odd n∧Squarefree n∧¬q∣n
  have hsub:G.image (fun i=>a+2*i)⊆S:=by
    intro n hn
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hn
    obtain ⟨hi,hs,hq',_⟩:=Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_,hva i (Finset.mem_range.mp hi)⟩,?_,hs,hq'⟩
    · dsimp [a]; omega
    · obtain ⟨k,hk⟩:=ha
      exact ⟨k+i,by omega⟩
  have hc:G.card≤S.card:=by
    rw [←Finset.card_image_of_injective G (show Function.Injective (fun i:ℕ=>a+2*i) by intro i j h; change a+2*i=a+2*j at h; omega)]
    exact Finset.card_le_card hsub
  have hcr:(G.card:ℝ)≤S.card:=by exact_mod_cast hc
  change ((13:ℝ)/60)*H≤(G.card:ℝ)+v.sqrt+2 at h
  change ((13:ℝ)/60)*H≤(S.card:ℝ)+v.sqrt+2
  linarith

#print axioms xing_odd_squarefree_interval
end Erdos287
