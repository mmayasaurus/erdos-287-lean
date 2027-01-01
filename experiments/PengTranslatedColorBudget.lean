import PengHeightBarrier
import PengFiniteEdgeCRTExact
open scoped BigOperators
namespace Erdos287
/-- A translated edge system inherits the dyadic coloring
obstruction. With a genuine clique, no reduction in the CRT
period bypasses the exponential lower bound on label height. -/
theorem peng_translated_clique_height (A:Finset ℕ) (u H:ℕ)
    (hu:0<u) (hmax:∀ a∈A,a≤H) (hn:A.Nonempty)
    (hdiv:∀ a∈A,∀ b∈A,a<b→b-a∣u+a):
    2^(A.card-1)≤u+H := by
  let B:=A.image (fun a=>u+a)
  have hcard:B.card=A.card:=Finset.card_image_of_injective _ (fun a b h=>Nat.add_left_cancel h)
  have hBpos:∀ b∈B,0<b:=by
    intro b hb
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
    omega
  have hBmax:∀ b∈B,b≤u+H:=by
    intro b hb
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
    exact Nat.add_le_add_left (hmax a ha) u
  have hBdiv:∀ a∈B,∀ b∈B,a<b→b-a∣a:=by
    intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hb
    have he:u+y-(u+x)=y-x:=by omega
    rw [he]
    exact hdiv x hx y hy (by omega)
  have hh:=peng_height_exponential B (u+H) hBpos hBmax hBdiv (hn.image _)
  rwa [hcard] at hh
#print axioms peng_translated_clique_height
end Erdos287
