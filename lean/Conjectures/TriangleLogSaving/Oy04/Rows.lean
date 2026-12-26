import Conjectures.TriangleLogSaving.Oy04.Frame

open Finset

private def ouRidx (i : ℕ) : ℕ :=
  if i < 30 then i else if i < 36 then i+1 else if i < 45 then i+2 else
  if i < 100 then i+3 else if i < 117 then i+4 else if i < 168 then i+5 else i+6

private def ouRinv (k : ℕ) : ℕ :=
  if k < 30 then k else if k < 37 then k-1 else if k < 47 then k-2 else
  if k < 103 then k-3 else if k < 121 then k-4 else if k < 173 then k-5 else k-6

private theorem ouRforw (i : ℕ) (hi : i < 169) : ouRidx i ∈ range 175 \ ouL := by
  simp only [ouL,mem_sdiff,mem_range,mem_insert,mem_singleton]
  unfold ouRidx
  split_ifs <;> omega

private theorem ouRback (k : ℕ) (hk : k ∈ range 175 \ ouL) :
    ouRinv k < 169 ∧ ouRidx (ouRinv k) = k := by
  simp only [ouL,mem_sdiff,mem_range,mem_insert,mem_singleton] at hk
  unfold ouRinv
  split_ifs <;> unfold ouRidx <;> split_ifs <;> omega

private def ouRcol (x : ℕ) : Bool :=
  let slots := (List.range 6).map fun j => (ouTape / 2^(8*(6*x+j))) % 256
  (List.range 169).all fun i => (ouRM i).testBit x == slots.contains (ouRidx i + 1)

set_option maxRecDepth 4096 in
private theorem ouRcolumns : (List.range 171).all ouRcol = true := by
  decide +kernel

private theorem ouRmatch (r : ℕ → Finset ℕ)
    (hr : ∀ i x, x ∈ r i ↔ x ∈ range 171 ∧
      ∃ j ∈ range 6, (ouTape / 2^(8*(6*x+j))) % 256 = i+1)
    (i : ℕ) (hi : i < 169) : ouRow i = r (ouRidx i) := by
  ext x
  rw [ouRow,mem_filter,hr]
  refine and_congr_right fun hx => ?_
  have hc := List.all_eq_true.mp ouRcolumns x (List.mem_range.mpr (mem_range.mp hx))
  unfold ouRcol at hc
  have he := beq_iff_eq.mp (List.all_eq_true.mp hc i (List.mem_range.mpr hi))
  rw [he]
  simp only [List.contains_iff_mem, List.mem_map, List.mem_range, mem_range]

private def owRtest (i : ℕ) (L : List ℕ) : Bool :=
  (L.all fun x => x < 171) &&
    ((List.range 171).all fun x => (ouRM i).testBit x == L.contains x)

private theorem owRspec (i : ℕ) (L : List ℕ) (ht : owRtest i L = true) :
    ouRow i = L.toFinset := by
  simp only [owRtest,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    beq_iff_eq,decide_eq_true_eq] at ht
  ext x
  simp only [ouRow,mem_filter,mem_range,List.mem_toFinset]
  refine ⟨fun h => List.contains_iff_mem.mp ((ht.2 x h.1).symm.trans h.2), fun h => ?_⟩
  exact ⟨ht.1 x h, (ht.2 x (ht.1 x h)).trans (List.contains_iff_mem.mpr h)⟩

set_option maxRecDepth 8192 in
private theorem owRow169 : ouRow 169 = {12,142} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 169 [12,142] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow170 : ouRow 170 = {80,86,90} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 170 [80,86,90] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow171 : ouRow 171 = {83,119,132} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 171 [83,119,132] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow172 : ouRow 172 = {0,17,30,63,135,141} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 172 [0,17,30,63,135,141] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow173 : ouRow 173 = {124,126,169} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 173 [124,126,169] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow174 : ouRow 174 = {46,121,131,164} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 174 [46,121,131,164] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow175 : ouRow 175 = {55,134,148} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 175 [55,134,148] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow176 : ouRow 176 = {83,91,135,139,158} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 176 [83,91,135,139,158] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow177 : ouRow 177 = {0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 177 [0,4,6,8,11,14,16,17,30,35,50,63,64,72,73,74,76,81,87,88,90,95,97,99,103,104,109,110,112,116,117,118,121,122,124,125,126,129,133,135,136,140,141,142,148,149,150,151,153,155,157,158,162,164,168,170] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow178 : ouRow 178 = {164,165} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 178 [164,165] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow179 : ouRow 179 = {21,34,35,63,67,76,78,85,89,99,158,160} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 179 [21,34,35,63,67,76,78,85,89,99,158,160] (by decide +kernel)

set_option maxRecDepth 8192 in
private theorem owRow180 : ouRow 180 = {37,43} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 180 [37,43] (by decide +kernel)

set_option maxRecDepth 8192 in
theorem owRow181 : ouRow 181 = {20,29,31} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 181 [20,29,31] (by decide +kernel)

set_option maxRecDepth 8192 in
theorem owRow182 : ouRow 182 = {29,50} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 182 [29,50] (by decide +kernel)

set_option maxRecDepth 8192 in
theorem owRow183 : ouRow 183 = {37,53} := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    owRspec 183 [37,53] (by decide +kernel)

set_option maxRecDepth 4096 in
theorem owRows (r : ℕ → Finset ℕ)
    (hr : ∀ i x, x ∈ r i ↔ x ∈ range 171 ∧
      ∃ j ∈ range 6, (ouTape / 2^(8*(6*x+j))) % 256 = i+1) :
    (range 181).image ouRow = ((range 175 \ ouL).image r) ∪ owH₀ := by
  have hB : (range 169).image ouRow = (range 175 \ ouL).image r := by
    ext C
    constructor
    · intro hC
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hC
      exact mem_image.mpr ⟨ouRidx i,ouRforw i (mem_range.mp hi),
        (ouRmatch r hr i (mem_range.mp hi)).symm⟩
    · intro hC
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hC
      obtain ⟨hi,he⟩ := ouRback k hk
      exact mem_image.mpr ⟨ouRinv k, mem_range.mpr hi, (ouRmatch r hr _ hi).trans (congrArg r he)⟩
  have hs : range 181 = range 169 ∪ {169,170,171,172,173,174,175,176,177,178,179,180} := by
    ext i
    simp only [mem_union,mem_range,mem_insert,mem_singleton]
    omega
  rw [hs,image_union,hB]
  simp only [image_insert,image_singleton,owH₀,owRow169,owRow170,owRow171,owRow172,
    owRow173,owRow174,owRow175,owRow176,owRow177,owRow178,owRow179,owRow180]

theorem owRows184 :
    (range 184).image ouRow = (range 181).image ouRow ∪ owThree := by
  have hs : range 184 = range 181 ∪ {181,182,183} := by
    ext i
    simp only [mem_union,mem_range,mem_insert,mem_singleton]
    omega
  rw [hs,image_union]
  simp only [image_insert,image_singleton,owThree,owRow181,owRow182,owRow183]
