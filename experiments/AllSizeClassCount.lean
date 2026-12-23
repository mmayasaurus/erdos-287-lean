module
public import SizeLiftSound
@[expose] public section
namespace Erdos287
/-- Exact cardinality-class counts from a single packed computation
with a certified zero carry budget. -/
theorem lifted_adaptive_count (p q b t : Nat) (L : Nat→Nat) (ws : List Nat)
    (hc : p.Coprime q) (hp : 0<p) (hq : 0<q) (ht : t<p*q)
    (h1 : ∀ w∈ws,L w%p=w%p) (h2 : ∀ w∈ws,L w%q=1%q)
    (hbudget : packedDigitSum (p*q) b
      (modCountPackedAux (p*q) b (digitMask b (p*q)) (ws.map L))=2^(ws.map L).length) :
    (((modCountPackedAux (p*q) b (digitMask b (p*q)) (ws.map L))
        >>> ((b+1)*t)) &&& (2^(b+1)-1)) =
    ((subsetSumSize ws).filter (fun x=>x.1%p==t%p && x.2%q==t%q)).length := by
  rw [adaptive_packed_exact (p*q) b (Nat.mul_pos hp hq) (ws.map L) hbudget t ht,
    sizeLift_count p q t L ws hc hp hq ht h1 h2]
#print axioms lifted_adaptive_count
end Erdos287
