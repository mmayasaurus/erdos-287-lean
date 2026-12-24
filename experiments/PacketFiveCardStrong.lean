module
public import PacketFiveCardinality
public import UniformPatternOmission
@[expose] public section
namespace Erdos287
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def strongForcedSites : List Nat := [196, 200, 202, 213, 218, 220, 235, 237, 248, 250, 268, 270, 283, 285, 291, 293, 295, 330, 332, 335, 352, 354, 355, 364, 366, 401, 403, 412, 414, 415, 425, 427, 438, 469, 472, 497, 499, 511, 513, 530, 532, 536, 537, 539, 567, 569, 581, 584, 587]
def strongGapEdges : List Nat := [197, 203, 205, 207, 209, 211, 214, 216, 221, 223, 225, 227, 229, 231, 233, 238, 240, 242, 244, 246, 251, 253, 255, 257, 259, 261, 263, 265, 271, 273, 275, 277, 279, 281, 286, 288, 296, 298, 300, 302, 304, 306, 308, 310, 312, 314, 316, 318, 320, 322, 324, 326, 328, 333, 336, 338, 340, 342, 344, 346, 348, 350, 356, 358, 360, 362, 367, 369, 371, 373, 375, 377, 379, 381, 383, 385, 387, 389, 391, 393, 395, 397, 399, 404, 406, 408, 410, 416, 418, 420, 422, 428, 430, 432, 434, 436, 439, 441, 443, 445, 447, 449, 451, 453, 455, 457, 459, 461, 463, 465, 467, 470, 473, 475, 477, 479, 481, 483, 485, 487, 489, 491, 493, 495, 500, 502, 504, 506, 508, 514, 516, 518, 520, 522, 524, 526, 528, 533, 540, 542, 544, 546, 548, 550, 552, 554, 556, 558, 560, 562, 564, 570, 572, 574, 576, 578, 582, 585]

theorem strong_forced_sites (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587)
    (hl : 196∈xs) (hr : 587∈xs) :
    ∀ d∈strongForcedSites,d∈xs := by
  have hf := five_packet_sites_forced xs hg hpos he hlo hhi
    ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩
  have hp59 := row59_five_pattern xs hg hpos he hlo hhi
  have hp67 := row67_five_pattern xs hg hpos he hlo hhi
  have hp71 := row71_five_pattern xs hg hpos he hlo hhi
  have hp73 := row73_five_pattern xs hg hpos he hlo hhi
  have hp83 := row83_five_pattern xs hg hpos he hlo hhi
  have hz236 : 236∉xs := pattern_family_omission xs 59 4 [[],[5, 6, 8]] (by decide) hp59 (by decide +kernel)
  have hz413 : 413∉xs := pattern_family_omission xs 59 7 [[],[5, 6, 8]] (by decide) hp59 (by decide +kernel)
  have hz531 : 531∉xs := pattern_family_omission xs 59 9 [[],[5, 6, 8]] (by decide) hp59 (by decide +kernel)
  have hz201 : 201∉xs := pattern_family_omission xs 67 3 [[],[4, 5, 7, 8]] (by decide) hp67 (by decide +kernel)
  have hz402 : 402∉xs := pattern_family_omission xs 67 6 [[],[4, 5, 7, 8]] (by decide) hp67 (by decide +kernel)
  have hz284 : 284∉xs := pattern_family_omission xs 71 4 [[],[3, 5, 7]] (by decide) hp71 (by decide +kernel)
  have hz426 : 426∉xs := pattern_family_omission xs 71 6 [[],[3, 5, 7]] (by decide) hp71 (by decide +kernel)
  have hz568 : 568∉xs := pattern_family_omission xs 71 8 [[],[3, 5, 7]] (by decide) hp71 (by decide +kernel)
  have hz219 : 219∉xs := pattern_family_omission xs 73 3 [[],[6, 7, 8]] (by decide) hp73 (by decide +kernel)
  have hz292 : 292∉xs := pattern_family_omission xs 73 4 [[],[6, 7, 8]] (by decide) hp73 (by decide +kernel)
  have hz365 : 365∉xs := pattern_family_omission xs 73 5 [[],[6, 7, 8]] (by decide) hp73 (by decide +kernel)
  have hz249 : 249∉xs := pattern_family_omission xs 83 3 [[],[4, 5, 7]] (by decide) hp83 (by decide +kernel)
  have hz498 : 498∉xs := pattern_family_omission xs 83 6 [[],[4, 5, 7]] (by decide) hp83 (by decide +kernel)
  have ha269 := absent_of_bounded_multiples 269 0 2 2 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 269)).mp hr with h|h <;> omega)
    (smallGaps_nodup _ hg) hpos he
    (by intro d hd; have := hhi d hd; norm_num; omega) (by decide) (by decide)
  have hz269 : 269∉xs := fun h=>ha269 _ h (by decide)
  have hz538 : 538∉xs := fun h=>ha269 _ h (by decide)
  have ha331 := absent_of_bounded_multiples 331 0 1 1 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 331)).mp hr with h|h <;> omega)
    (smallGaps_nodup _ hg) hpos he
    (by intro d hd; have := hhi d hd; norm_num; omega) (by decide) (by decide)
  have hz331 : 331∉xs := fun h=>ha331 _ h (by decide)
  have ha353 := absent_of_bounded_multiples 353 0 1 1 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 353)).mp hr with h|h <;> omega)
    (smallGaps_nodup _ hg) hpos he
    (by intro d hd; have := hhi d hd; norm_num; omega) (by decide) (by decide)
  have hz353 : 353∉xs := fun h=>ha353 _ h (by decide)
  have ha2 := absent_of_bounded_multiples 2 8 1 1 xs (by decide)
    (by intro r hr h1 h2; rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hr with h|h <;> omega)
    (smallGaps_nodup _ hg) hpos he
    (by intro d hd; have := hhi d hd; norm_num; omega) (by decide) (by decide)
  have hz512 : 512∉xs := fun h=>ha2 _ h (by decide)
  have hs196 := hl
  have hs200 := (interior_pair_present xs 200 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right hz201
  have hs202 : 202∈xs := (interior_pair_present xs 201 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_left hz201
  have hs213 : 213∈xs := hf 213 (by decide)
  have hs218 := (interior_pair_present xs 218 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right hz219
  have hs220 : 220∈xs := (interior_pair_present xs 219 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_left hz219
  have hs235 := (interior_pair_present xs 235 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right hz236
  have hs237 : 237∈xs := (interior_pair_present xs 236 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_left hz236
  have hs248 := (interior_pair_present xs 248 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right hz249
  have hs250 : 250∈xs := (interior_pair_present xs 249 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_left hz249
  have hs268 : 268∈xs := hf 268 (by decide)
  have hs270 : 270∈xs := (interior_pair_present xs 269 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_left hz269
  have hs283 := (interior_pair_present xs 283 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right hz284
  have hs285 : 285∈xs := (interior_pair_present xs 284 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_left hz284
  have hs291 := (interior_pair_present xs 291 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right hz292
  have hs293 : 293∈xs := (interior_pair_present xs 292 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_left hz292
  have hs295 : 295∈xs := hf 295 (by decide)
  have hs330 := (interior_pair_present xs 330 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right hz331
  have hs332 : 332∈xs := hf 332 (by decide)
  have hs335 : 335∈xs := hf 335 (by decide)
  have hs352 := (interior_pair_present xs 352 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right hz353
  have hs354 : 354∈xs := hf 354 (by decide)
  have hs355 : 355∈xs := hf 355 (by decide)
  have hs364 := (interior_pair_present xs 364 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right hz365
  have hs366 : 366∈xs := (interior_pair_present xs 365 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_left hz365
  have hs401 := (interior_pair_present xs 401 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right hz402
  have hs403 : 403∈xs := (interior_pair_present xs 402 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_left hz402
  have hs412 := (interior_pair_present xs 412 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right hz413
  have hs414 : 414∈xs := (interior_pair_present xs 413 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_left hz413
  have hs415 : 415∈xs := hf 415 (by decide)
  have hs425 := (interior_pair_present xs 425 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right hz426
  have hs427 : 427∈xs := (interior_pair_present xs 426 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_left hz426
  have hs438 : 438∈xs := hf 438 (by decide)
  have hs469 : 469∈xs := hf 469 (by decide)
  have hs472 : 472∈xs := hf 472 (by decide)
  have hs497 : 497∈xs := hf 497 (by decide)
  have hs499 : 499∈xs := (interior_pair_present xs 498 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_left hz498
  have hs511 : 511∈xs := hf 511 (by decide)
  have hs513 : 513∈xs := (interior_pair_present xs 512 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_left hz512
  have hs530 := (interior_pair_present xs 530 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right hz531
  have hs532 : 532∈xs := (interior_pair_present xs 531 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_left hz531
  have hs536 : 536∈xs := hf 536 (by decide)
  have hs537 := (interior_pair_present xs 537 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right hz538
  have hs539 : 539∈xs := (interior_pair_present xs 538 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_left hz538
  have hs567 := (interior_pair_present xs 567 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_right hz568
  have hs569 : 569∈xs := (interior_pair_present xs 568 hg ⟨196,hl,by decide⟩ ⟨587,hr,by decide⟩).resolve_left hz568
  have hs581 : 581∈xs := hf 581 (by decide)
  have hs584 : 584∈xs := hf 584 (by decide)
  have hs587 := hr
  intro d hd
  simp [strongForcedSites] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem strong_five_packet_cardinality (xs : List Nat)
    (hg : smallGaps xs) (hpos : ∀ d∈xs,0<d) (he : numer xs=denom xs)
    (hlo : ∀ d∈xs,196≤d) (hhi : ∀ d∈xs,d≤587)
    (hl : 196∈xs) (hr : 587∈xs) : 207≤xs.length := by
  have hsites := strong_forced_sites xs hg hpos he hlo hhi hl hr
  have hcard := gap_disjoint_edge_card xs strongForcedSites strongGapEdges
    (smallGaps_nodup _ hg) (by decide +kernel) (by decide +kernel) hsites
    (by intro n hn
        have he : 196≤n ∧ n+1≤587 := (show ∀ n∈strongGapEdges,196≤n ∧ n+1≤587 by decide +kernel) n hn
        exact interior_pair_present xs n hg ⟨196,hl,he.1⟩ ⟨587,hr,he.2⟩)
    (by decide +kernel) (by decide +kernel)
  exact hcard
#print axioms strong_forced_sites
#print axioms strong_five_packet_cardinality
end Erdos287
