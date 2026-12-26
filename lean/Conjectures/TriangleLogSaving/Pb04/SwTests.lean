import Conjectures.TriangleLogSaving.Pb04.SwBase
namespace F.Switch
open Finset Cup Cup.PB06
def demands (i : ℕ) : List ℕ :=

  if i = 630 then [175, 20, 21, 183] else
  if i = 43 then [395, 45, 94, 99, 367] else
  if i = 441 then [466, 37, 391, 393] else
  if i = 4690 then [211, 33, 140] else
  if i = 4117 then [474, 78, 487, 488, 501] else
  if i = 2672 then [260, 738, 51, 263, 269] else
  if i = 849 then [325, 50, 56, 300, 301, 304, 308, 534] else
  if i = 1856 then [447, 35, 427, 430, 432] else
  if i = 4226 then [763, 538] else
  if i = 3090 then [725, 726] else
  if i = 2297 then [678, 677] else
  []
def omissions (i : ℕ) : List ℕ :=
  if i = 630 then [4, 5, 6, 20, 21, 22, 23, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210] else
  if i = 43 then [45, 71, 72, 73, 74, 75, 76, 77, 94, 95, 96, 97, 98, 99, 100, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424] else
  if i = 441 then [37, 86, 87, 126, 381, 382, 387, 390, 391, 392, 393, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470] else
  if i = 4690 then [0, 26, 27, 28, 29, 30, 31, 33, 34, 40, 41, 62, 63, 65, 67, 130, 131, 132, 133, 134, 135, 136, 137, 138, 140, 143, 144, 146, 150, 151, 152, 154, 155, 159, 160, 161, 162, 163, 164, 165, 167, 169, 171, 172, 173, 174, 211, 212, 213, 214, 215, 216, 217, 219, 221, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 241, 243, 246, 248, 249, 252, 254, 255, 256, 257, 258, 357, 358, 359, 360, 361, 362, 363, 364] else
  if i = 4117 then [2, 3, 24, 25, 48, 49, 78, 79, 80, 81, 82, 83, 85, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750, 751, 752, 753, 755, 756, 757, 758, 759, 760, 761, 765, 766, 767, 768, 769, 770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783] else
  if i = 2672 then [6, 51, 52, 53, 54, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 718, 730, 738] else
  if i = 849 then [50, 56, 57, 58, 59, 60, 61, 110, 113, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 537, 539, 540, 541, 542, 543, 544, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560, 561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579, 580, 581, 582] else
  if i = 1856 then [35, 69, 70, 118, 425, 426, 427, 428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 450, 451, 452, 453, 454, 594, 595, 596, 597, 606, 607, 608, 609, 610, 611, 612, 613, 618, 619, 620, 621, 622, 623, 624, 625, 631, 632, 633, 634, 635, 636, 637, 638, 641, 642, 643, 644, 645, 646, 647, 655, 656, 657, 658, 682, 689, 693, 697] else
  if i = 4226 then [538, 763] else
  if i = 3090 then [725, 726] else
  if i = 2297 then [639, 677, 678] else
  []

def covered (p : Move) : Bool := (omissions p.1).all fun t => mt t p.2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 320000000 in
theorem holes :
    ∀ i ∈ masterIx, misses (masterIx.erase i) = (omissions i).toFinset := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 40000000 in
theorem testLists :
    (∀ i ∈ masterIx, ∀ t ∈ demands i, t ∈ omissions i) ∧
    (∀ p ∈ winners, covered p = true) ∧
    (∀ i ∈ masterIx, 0 < ((masterIx.erase i).filter fun j => mt 6 j).card) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem mustMeet {i a : ℕ} (hi : i ∈ masterIx) (ok : misses (pick (i,a)) = ∅) :
    (demands i).all (fun t => mt t a) = true := by
  apply List.all_eq_true.mpr
  intro t ht
  have miss : t ∈ misses (masterIx.erase i) := by
    rw [holes _ hi]
    exact List.mem_toFinset.mpr (testLists.1 _ hi t ht)
  obtain ⟨hr,hc⟩ := mem_filter.mp miss
  by_contra hm
  apply eq_empty_iff_forall_notMem.mp ok t
  apply mem_filter.mpr
  refine ⟨hr,?_⟩
  simpa only [pick,filter_insert,ite_eq_right hm] using hc

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
theorem enough {p : Move} (hp : p ∈ winners) : misses (pick p) = ∅ := by
  obtain ⟨hi,ha,_⟩ := alphabet_test.2.2.2.2.1 p hp
  apply eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hu,hs⟩ := mem_filter.mp ht
  have incl : masterIx.erase p.1 ⊆ pick p := subset_insert _ _
  have miss : t ∈ misses (masterIx.erase p.1) :=
    mem_filter.mpr ⟨hu,lt_of_le_of_lt (card_le_card (filter_subset_filter _ incl)) hs⟩
  rw [holes _ hi] at miss
  have h := List.all_eq_true.mp (testLists.2.1 p hp) t (List.mem_toFinset.mp miss)
  have ne : p.2 ∉ (masterIx.erase p.1).filter (fun j => mt t j) :=
    fun h => ha (mem_erase.mp (mem_filter.mp h).1).2
  simp only [pick, filter_insert, ite_eq_left h, card_insert_of_notMem ne] at hs
  by_cases e : t = 6
  · subst t
    have hb := testLists.2.2 _ hi
    simp only [ite_true] at hs
    omega
  rw [ite_eq_right e] at hs
  omega
end F.Switch
