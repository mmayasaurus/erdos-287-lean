module
public import FourRowEdgeCore
@[expose] public section
namespace Erdos287
theorem four_row_edge_weight_conflict (b : Nat→Bool)
    (h47 : 47∣((if b 188 then 6930 else 0)+(if b 235 then 5544 else 0)+(if b 282 then 4620 else 0)+(if b 329 then 3960 else 0)+(if b 376 then 3465 else 0)+(if b 423 then 3080 else 0)+(if b 470 then 2772 else 0)+(if b 517 then 2520 else 0) : Nat))
    (h53 : 53∣((if b 212 then 630 else 0)+(if b 265 then 504 else 0)+(if b 318 then 420 else 0)+(if b 371 then 360 else 0)+(if b 424 then 315 else 0)+(if b 477 then 280 else 0) : Nat))
    (h59 : 59∣((if b 177 then 280 else 0)+(if b 236 then 210 else 0)+(if b 295 then 168 else 0)+(if b 354 then 140 else 0)+(if b 413 then 120 else 0)+(if b 472 then 105 else 0) : Nat))
    (h67 : 67∣((if b 201 then 140 else 0)+(if b 268 then 105 else 0)+(if b 335 then 84 else 0)+(if b 402 then 70 else 0)+(if b 469 then 60 else 0) : Nat))
    (hgap235 : b 235=true ∨ b 236=true)
    (hgap423 : b 423=true ∨ b 424=true)
    (hgap469 : b 469=true ∨ b 470=true) : False := by
  apply four_row_three_edges b _ _ _ _ hgap235 hgap423 hgap469
  · exact edge_row47_patterns _ _ _ _ _ _ _ _ h47
  · exact edge_row53_patterns _ _ _ _ _ _ h53
  · exact edge_row59_patterns _ _ _ _ _ _ h59
  · exact edge_row67_patterns _ _ _ _ _ h67
#print axioms four_row_edge_weight_conflict
end Erdos287
