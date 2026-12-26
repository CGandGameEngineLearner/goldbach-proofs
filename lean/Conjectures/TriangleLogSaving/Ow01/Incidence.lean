import Conjectures.TriangleLogSaving.Ow01.Frame
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Nat.Even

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

private def ouVslots (x : ℕ) : List ℕ :=
  ((((List.range 6).map fun j => (ouTape / 2^(8*(6*x+j))) % 256).filter
    fun t => t != 0).map fun t => t - 1)

private theorem ouVmem (i x : ℕ) : i ∈ ouVslots x ↔
    ∃ j ∈ range 6, (ouTape / 2^(8*(6*x+j))) % 256 = i+1 := by
  simp only [ouVslots, List.mem_map, List.mem_filter, List.mem_range, mem_range, bne_iff_ne]
  constructor
  · rintro ⟨t,⟨⟨j,hj,rfl⟩,ht⟩,he⟩
    exact ⟨j,hj,by omega⟩
  · rintro ⟨j,hj,he⟩
    exact ⟨i+1,⟨⟨j,hj,he⟩,by omega⟩,by omega⟩

set_option maxRecDepth 4096 in
private theorem ouVslotsChecked :
    (List.range 171).all (fun x =>
      decide (ouVslots x).Nodup && (ouVslots x).all (fun i => decide (i < 175))) = true := by
  decide +kernel

private def ouVbit (q i : ℕ) : ℕ := q / 2^i % 2

private def ouVsum (q x : ℕ) : ℕ := ((ouVslots x).map (ouVbit q)).sum

private theorem ouVcount (C W : Finset ℕ) :
    (C ∩ W).card = ∑ x ∈ W, if x ∈ C then 1 else 0 := by
  have h : W.filter (fun x => x ∈ C) = C ∩ W := by ext; simp [and_comm]
  rw [← h, ← sum_filter]
  simp

private theorem ouVrow
    (r : ℕ → Finset ℕ)
    (hr : ∀ i x, x ∈ range 171 → (x ∈ r i ↔ i ∈ ouVslots x))
    (q x : ℕ) (hx : x ∈ range 171) :
    ouVsum q x = ∑ i ∈ range 175, if x ∈ r i then ouVbit q i else 0 := by
  have ht := List.all_eq_true.mp ouVslotsChecked x (List.mem_range.mpr (mem_range.mp hx))
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
  have eq : (range 175).filter (fun i => x ∈ r i) = (ouVslots x).toFinset := by
    ext i
    simp only [mem_filter, mem_range, hr i x hx, List.mem_toFinset]
    exact ⟨And.right,fun h => ⟨ht.2 i h,h⟩⟩
  rw [← sum_filter, eq, List.sum_toFinset _ ht.1]
  rfl

private theorem ouVlaw (r : ℕ → Finset ℕ)
    (hr : ∀ i x, x ∈ range 171 → (x ∈ r i ↔ i ∈ ouVslots x))
    (q : ℕ) (hq : ∀ i ∈ ouL, ouVbit q i = 0)
    (C : Finset ℕ)
    (hp : ∀ x ∈ range 171, ouVsum q x % 2 = if x ∈ C then 1 else 0)
    (W : Finset ℕ) (hw : W ⊆ range 171)
    (hl : ∀ U ∈ ((range 175 \ ouL).image r), Even (U ∩ W).card) :
    Even (C ∩ W).card := by
  have hs : (∑ x ∈ W, ouVsum q x) =
      ∑ i ∈ range 175, ouVbit q i * (r i ∩ W).card := by
    calc
      _ = ∑ x ∈ W, ∑ i ∈ range 175, if x ∈ r i then ouVbit q i else 0 :=
        sum_congr rfl fun x hx => ouVrow r hr q x (hw hx)
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [ouVcount, mul_sum]
        simp
  rw [Nat.even_iff, ouVcount, ← sum_congr (s₁ := W) rfl (fun x hx => hp x (hw hx)),
    ← sum_nat_mod, hs, sum_nat_mod]
  have hz : (∑ i ∈ range 175, (ouVbit q i * (r i ∩ W).card) % 2) = 0 := by
    apply sum_eq_zero
    intro i hi
    by_cases h : i ∈ ouL
    · simp [hq i h]
    · have he := hl (r i) (mem_image_of_mem r (mem_sdiff.mpr ⟨hi,h⟩))
      rw [Nat.mul_mod, Nat.even_iff.mp he, mul_zero, Nat.zero_mod]
  rw [hz, Nat.zero_mod]

private def owVtest (L : List ℕ) (q : ℕ) : Bool :=
  (L.all fun x => decide (x < 171)) &&
  [30,37,47,103,121,173].all (fun i => ouVbit q i == 0) &&
  ((List.range 181).all fun i => (List.range 171).any fun x =>
    (ouRM i).testBit x != L.contains x) &&
  ((List.range 171).all fun x => ouVsum q x % 2 == if L.contains x then 1 else 0)

private theorem owVrow (r : ℕ → Finset ℕ)
    (hr : ∀ i x, x ∈ r i ↔ x ∈ range 171 ∧
      ∃ j ∈ range 6, (ouTape / 2^(8*(6*x+j))) % 256 = i+1)
    (C : Finset ℕ) (L : List ℕ) (q : ℕ) (heq : C = L.toFinset)
    (hcard : C.card ≤ 85) (ht : owVtest L q = true) :
    (C ⊆ range 171 ∧ C ∉ ((range 175 \ ouL).image r) ∧ C.card ≤ 85) ∧
    (∀ W ∈ ((range 171).powerset.filter fun W => Even W.card ∧
      ∀ U ∈ ((range 175 \ ouL).image r), Even (U ∩ W).card), Even (C ∩ W).card) ∧
    C ∉ ((range 175 \ ouL).image r ∪ owH₀) := by
  simp only [owVtest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    List.any_eq_true,bne_iff_ne,List.mem_range,beq_iff_eq] at ht
  obtain ⟨⟨⟨hd,hq⟩,hdiff⟩,hp⟩ := ht
  subst C
  have hn : L.toFinset ∉ ((range 175 \ ouL).image r ∪ owH₀) := by
    rw [← owRows r hr]
    intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    obtain ⟨x,hx,hne⟩ := hdiff i (mem_range.mp hi)
    apply hne
    have hm : x ∈ ouRow i ↔ x ∈ L.toFinset := by rw [he]
    simp only [ouRow,mem_filter,mem_range,hx,true_and,List.mem_toFinset] at hm
    exact Bool.eq_iff_iff.mpr (hm.trans List.contains_iff_mem.symm)
  refine ⟨⟨fun x hx => mem_range.mpr (hd x (List.mem_toFinset.mp hx)),
    fun h => hn (mem_union_left _ h),hcard⟩,?_,hn⟩
  intro W hW
  obtain ⟨hw,_,hl⟩ := mem_filter.mp hW
  have h : ∀ i x, x ∈ range 171 → (x ∈ r i ↔ i ∈ ouVslots x) :=
    fun i x hx => (hr i x).trans ((and_iff_right hx).trans (ouVmem i x).symm)
  apply ouVlaw r h q _ _ _ W (mem_powerset.mp hw) hl
  · intro i hi
    exact hq i (by simpa [ouL] using hi)
  · intro x hx
    simpa only [List.contains_iff_mem,List.mem_toFinset] using hp x (mem_range.mp hx)

set_option maxRecDepth 8192 in
theorem owValid (r : ℕ → Finset ℕ)
    (hr : ∀ i x, x ∈ r i ↔ x ∈ range 171 ∧
      ∃ j ∈ range 6, (ouTape / 2^(8*(6*x+j))) % 256 = i+1) :
    ∀ C ∈ owThree, (C ⊆ range 171 ∧ C ∉ ((range 175 \ ouL).image r) ∧ C.card ≤ 85) ∧
    (∀ W ∈ ((range 171).powerset.filter fun W => Even W.card ∧
      ∀ U ∈ ((range 175 \ ouL).image r), Even (U ∩ W).card), Even (C ∩ W).card) ∧
    C ∉ ((range 175 \ ouL).image r ∪ owH₀) := by
  intro C hc
  simp only [owThree,mem_insert,mem_singleton] at hc
  rcases hc with rfl|rfl|rfl
  · exact owVrow r hr _ [20,29,31] 4702002681666102387678063566171262743776230547260775 (by simp) (by decide +kernel) (by decide +kernel)
  · exact owVrow r hr _ [29,50] 502456519125676427291199365061624520193903504174615 (by simp) (by decide +kernel) (by decide +kernel)
  · exact owVrow r hr _ [37,53] 241457951512446707793308634740884320372231951506853 (by simp) (by decide +kernel) (by decide +kernel)
