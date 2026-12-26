import Conjectures.TriangleLogSaving.Ox04.Setup
namespace OX4
open F F.Entry Finset
open scoped Classical
noncomputable section

def pool (k : ℕ) : Finset ℕ :=
  if k = 0 then p0 else if k = 10 then p10 else if k = 17 then p17 else
  if k = 21 then p21 else if k = 22 then p22 else if k = 23 then p23 else
  if k = 25 then p25 else if k = 26 then p26 else ∅

private def roof (j : ℕ) : ℕ :=
  if j = 4690 then 0x40409080800000080000000f80000000000036f9a00 else
  if j = 2672 then 0x40000080000f000000000000004000000331c4 else
  if j = 1848 then 0x1000000000800000040000000000c00000000940128 else
  if j = 1856 then 0x1000000000801000040000080000c00000000f4012b else
  if j = 849 then 0x40000800000000000003000001000020271 else
  if j = 2294 then 0x70000000000000000000020130 else
  if j = 2295 then 0x8280040014807001010000000000000002bdfb else
  if j = 2296 then 0x109020048800170004000000000400000031ff7 else
  if j = 2297 then 0x18b82044894817001410000000040000003bfff else
  if j = 2298 then 0x20400a11100007004000000000000401002bb7f else
  if j = 2299 then 0x28680a51114807005010000000000401002bfff else
  if j = 2300 then 0x30d02a15980017004400000000040401003bfff else
  if j = 2301 then 0x38f82a55994817005410000000040401003bfff else
  if j = 2302 then 0x20441200480071000000004000040000032ffd else
  if j = 2303 then 0xa2c416005c807101010000400004000003bfff else
  if j = 2304 then 0x129461248c80171004000004000440000033fff else
  if j = 2305 then 0x1abc61648dc817101410000400044000003bfff else
  if j = 2306 then 0x22444b31148007104000000400004401003bfff else
  if j = 2307 then 0x2a6c4b7115c807105010000400004401003bfff else
  if j = 2308 then 0x32d46b359c8017104400000400044401003bfff else
  if j = 2309 then 0x3afc6b759dc817105410000400044401003bfff else
  if j = 2310 then 0x41008408420427010000000800000000403bbff else
  if j = 2311 then 0x49288448434c27011010000800000000403bfff else
  if j = 2312 then 0x5190a40cca0437010400000800040000403bfff else
  if j = 2313 then 0x59b8a44ccb4c37011410000800040000403bfff else
  if j = 2314 then 0x61408e19520427014000000800000401403bbff else
  if j = 2315 then 0x69688e59534c27015010000800000401403bfff else
  if j = 2316 then 0x71d0ae1dda0437014400000800040401403bfff else
  if j = 2317 then 0x79f8ae5ddb4c37015410000800040401403bfff else
  if j = 2318 then 0x4304c528468427110000000c00004000403bfff else
  if j = 2319 then 0x4b2cc56847cc27111010000c00004000403bfff else
  if j = 2320 then 0x5394e52cce8437110400000c00044000403bfff else
  if j = 2321 then 0x5bbce56ccfcc37111410000c00044000403bfff else
  if j = 2322 then 0x6344cf39568427114000000c00004401403bfff else
  if j = 2323 then 0x6b6ccf7957cc27115010000c00004401403bfff else
  if j = 2324 then 0x73d4ef3dde8437114400000c00044401403bfff else
  if j = 2733 then 0x7fffffffdffcc7115510400f40104401403bfff else
  if j = 3085 then 0x7bfffffddfcc37555454000f14055501403bfff else
  if j = 3095 then 0x7fffffffdffcc7555554400c54115501403bfff else
  if j = 3090 then 0x700000480041 else
  if j = 3091 then 0x8000004000000000002000000007000004c404d else
  if j = 3092 then 0x4000001000000000000000000000780000cc0149 else
  if j = 3093 then 0x4800001400000000000200000000780000cc414d else
  if j = 3096 then 0x10000000100000000000000000007080004c40c3 else
  if j = 3097 then 0x18000004100000000002000000007080004c40cf else
  if j = 3098 then 0x5000001010000000000000000000788000cc41cb else
  if j = 3099 then 0x5800001410000000000200000000788000cc41cf else
  if j = 3419 then 0x5ffdf800007ffdf4656f0fa8a9152300420a83fc01ef else
  if j = 3516 then 0x8000000004000000000000000000700008cc0053 else
  if j = 3517 then 0x8800000404000000000200000000700008cc405f else
  if j = 3518 then 0xc000001004000000000000000000780008cc015b else
  if j = 3519 then 0xc800001404000000000200000000780008cc415f else
  if j = 3522 then 0x9000000014000000000000000000708008cc40d3 else
  if j = 3523 then 0x9800000414000000000200000000708008cc40df else
  if j = 3524 then 0xd000001014000000000000000000788008cc41db else
  if j = 4470 then 0x1400d80000341400000000000040000f78000bfc01df else
  if j = 4471 then 0x5ffdf800007ffdd0055f33002050130f480a03fc01df else
  if j = 4472 then 0x1413d8000035fc0140000020084040ff78002bfc01df else
  if j = 4473 then 0x5ffff800007ffdd1455f3320285053ff480a23fc01df else
  if j = 4474 then 0x5cfff800007f9df01000fc08810000c37a000bfc01df else
  if j = 4475 then 0x5ffff800007ffdf0155fcf08a11013c34a0a03fc01df else
  if j = 4476 then 0x5cfff800007ffdf15000fc28890040337a002bfc01df else
  if j = 4477 then 0x5ffff800007ffdf1555fcf28a91053334a0a23fc01df else
  if j = 4478 then 0x5ffff800007ffdf1656fcf28a91063334a0a23fc01ef else
  if j = 4219 then 0x5fffffffff800008020200ccce880a202313bffffe00 else
  if j = 4220 then 0x5fffffffff80000a020228f3fe8a8222231c8ffffe00 else
  if j = 4221 then 0x5fffffffff8000080a0a803fce280aa80f13bffffe00 else
  if j = 4222 then 0x5fffffffff80000a0a0aa800fe2a82aa0f1c8ffffe00 else
  if j = 4223 then 0x5fffffffff800000000020ccce820a0020d3bffffe00 else
  if j = 4224 then 0x5fffffffff800002000008f3fe80820220dc8ffffe00 else
  if j = 4225 then 0x5fffffffff8000000808a03fce220a880cd3bffffe00 else
  if j = 4226 then 0x5fffffefff80000208088800fe20828a0cdc8ffffe00 else
  if j = 4117 then 0x8000000000010000000c00000000000000081600122 else
  0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
lemma tileInfo : ∀ j ∈ allIds, j < 4777 ∧ smallCode j < 2^171 ∧ alive j = false ∧
    ∀ i ∈ allIds, smallCode i = smallCode j → i = j := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 200000000 in
theorem tile_checked : ∀ j ∈ allIds,
    lawWt (smallCode j) ≤ 85 ∧
    (∀ m ∈ lawMasks, lawWt (smallCode j &&& m) % 2 = 0) ∧
    Shield.tri (roof j) = false ∧
    (∀ i ∈ I \ L, F.code i ≠ smallCode j ∧ F.code i ≠ (smallCode j ^^^ full) ∧
      ((roof j).testBit i = true ∨ Shield.cut (F.code i) (smallCode j) = false)) := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem tile_absent {j : ℕ} (hj : j ∈ allIds) (h : ∀ i ∈ I \ L, F.code i ≠ smallCode j ∧
    F.code i ≠ (smallCode j ^^^ full)) :
    tile j ∉ B ∧ D \ tile j ∉ B := by
  have he (i : ℕ) (u : ℕ) (hu : ∀ x, 171 ≤ x → u.testBit x = false)
      (ha : r i = paint u) : F.code i = u := by
    apply Nat.eq_of_testBit_eq
    intro x
    by_cases hx : x < 171
    · have hh : x ∈ r i ↔ x ∈ paint u := by rw [ha]
      have hd : x ∈ D := mem_range.mpr hx
      exact Bool.eq_iff_iff.mpr (by simpa [r,paint,hd] using hh)
    · rw [hu x (by omega),F.code,Nat.testBit_mod_two_pow]
      simp [hx]
  have hz : ∀ x, 171 ≤ x → (smallCode j).testBit x = false := by
    intro x hx
    exact Nat.testBit_eq_false_of_lt ((tileInfo j hj).2.1.trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) hx))
  constructor
  · intro hm0
    obtain ⟨i,hi,hb⟩ := mem_image.mp hm0
    exact (h i hi).1 (he i _ hz hb)
  · intro hm0
    obtain ⟨i,hi,hb⟩ := mem_image.mp hm0
    apply (h i hi).2
    apply he
    · intro x hx
      rw [Nat.testBit_xor,hz x hx,full,Nat.testBit_two_pow_sub_one]
      simp [show ¬ x < 171 by omega]
    · rw [hb]
      ext x
      by_cases hd : x ∈ D
      · have ht : full.testBit x = true := by
          rw [full,Nat.testBit_two_pow_sub_one]
          exact decide_eq_true (mem_range.mp hd)
        simp [paint,tile,Nat.testBit_xor,ht,hd]
      · simp [paint,tile,hd]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem tile_ready (j : ℕ) (hj : j ∈ allIds) :
    small (tile j) ∧ ok (tile j) ∧ ¬ risk (tile j) := by
  obtain ⟨hc,hp,ht,hr⟩ := tile_checked j hj
  obtain ⟨hb,hco⟩ := tile_absent hj (by
    intro i hi
    exact ⟨(hr i hi).1,(hr i hi).2.1⟩)
  have hd : tile j ⊆ D := filter_subset _ _
  refine ⟨⟨hd,hb,?_⟩,?_,roof_clear _ _ hd hb hco ht ?_⟩
  · rw [tile,lawWt_eq]
    exact hc
  · rw [ok_iff_masks]
    intro m hm
    rw [tile,lawMeet,Nat.even_iff]
    exact hp m hm
  · intro i hi h
    exact (hr i hi).2.2.resolve_right (by simp [Shield.mix_cut h])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
theorem tile_E : ∀ j ∈ allIds, tile j ∈ E := by
  intro j hj
  obtain ⟨hs,ho,hn⟩ := tile_ready j hj
  exact mem_filter.mpr ⟨mem_powerset.mpr hs.1,hs,ho,(free_iff hs).mpr hn⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
lemma tileAxis {j : ℕ} (hj : j ∈ allIds) : Axis (tile j) j := by
  refine ⟨(tileInfo j hj).1,?_⟩
  unfold tile smallCode
  split
  · right
    ext x
    by_cases hx : x ∈ D
    · have hb : F.full.testBit x = true := by
        rw [F.full,Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (mem_range.mp hx)
      simp [paint,Nat.testBit_xor,hb,hx]
    · simp [paint,hx]
  · exact .inl rfl

lemma tile_inert {j : ℕ} (hj : j ∈ allIds) : ¬live (tile j) := by
  rw [live_axis (tileAxis hj),(tileInfo j hj).2.2.1]
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
lemma tile_inj : Set.InjOn tile (↑allIds : Set ℕ) := by
  intro i hi j hj e
  apply (tileInfo j hj).2.2.2 i hi
  apply Nat.eq_of_testBit_eq
  intro x
  by_cases hx : x ∈ D
  · have h : x ∈ tile i ↔ x ∈ tile j := by rw [e]
    exact Bool.eq_iff_iff.mpr (by simpa only [tile,paint,mem_filter,hx,true_and] using h)
  · have h : 171 ≤ x := le_of_not_gt (mt mem_range.mpr hx)
    have z (k : ℕ) (hk : k ∈ allIds) : (smallCode k).testBit x = false :=
      Nat.testBit_eq_false_of_lt ((tileInfo k hk).2.1.trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) h))
    rw [z i hi,z j hj]

def pick (q : State) (k : ℕ) : ℕ :=
  if k = 0 then 4690 else if k = 10 then 2672 else if k = 17 then q.1.1 else
  if k = 21 then 849 else if k = 22 then q.1.2 else if k = 23 then q.2.1 else
  if k = 25 then q.2.2 else 4117

lemma ids_eq (q : State) : ids q = keys.toFinset.image (pick q) := by
  simp [keys,ids,pick]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma pickPool {q : State} (hq : q ∈ stocks) {k : ℕ} (hk : k ∈ keys) : pick q k ∈ pool k := by
  simp only [stocks,mem_product,mem_filter] at hq
  obtain ⟨⟨⟨a,b⟩,_⟩,c,d⟩ := hq
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact mem_singleton_self _
  · exact mem_singleton_self _
  · exact a
  · exact mem_singleton_self _
  · exact b
  · exact c
  · exact d
  · exact mem_singleton_self _

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
lemma poolFacts : ∀ k ∈ keys, ∀ i ∈ pool k, i ∈ allIds ∧ color i = k := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
lemma ids_sub {q : State} (hq : q ∈ stocks) : ids q ⊆ allIds := by
  rw [ids_eq]
  intro i hi
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  have h := List.mem_toFinset.mp hk
  exact (poolFacts k h (pick q k) (pickPool (q := q) (k := k) hq h)).1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
lemma pick_color {q : State} (hq : q ∈ stocks) {k : ℕ} (hk : k ∈ keys.toFinset) :
    color (pick q k) = k := by
  have h := List.mem_toFinset.mp hk
  exact (poolFacts k h (pick q k) (pickPool (q := q) (k := k) hq h)).2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
lemma dry_card {q : State} (hq : q ∈ stocks) : (dry q).card = 8 := by
  have hi : Set.InjOn tile (↑(ids q) : Set ℕ) :=
    fun a ha b hb e => tile_inj (x₁ := a) (x₂ := b) (ids_sub (q := q) hq ha) (ids_sub (q := q) hq hb) e
  have hp : Set.InjOn (pick q) (↑keys.toFinset : Set ℕ) := by
    intro a ha b hb e
    exact (pick_color hq ha).symm.trans ((congrArg color e).trans (pick_color hq hb))
  rw [dry,card_image_of_injOn hi,ids_eq,card_image_of_injOn hp]
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
lemma dry_inj : Set.InjOn dry (↑stocks : Set State) := by
  intro p hp q hq e
  have hi (k : ℕ) (hk : k ∈ keys.toFinset) : pick p k = pick q k := by
    have hx : pick p k ∈ ids p := by rw [ids_eq]; exact mem_image_of_mem _ hk
    have ht : tile (pick p k) ∈ dry q := e ▸ (show tile (pick p k) ∈ dry p from mem_image_of_mem _ hx)
    obtain ⟨j,hj,he⟩ := mem_image.mp ht
    have hje := tile_inj (ids_sub hq hj) (ids_sub hp hx) he
    rw [ids_eq] at hj
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
    have le : l = k := (pick_color hq hl).symm.trans
      ((congrArg color hje).trans (pick_color hp hk))
    subst l
    exact hje.symm
  exact Prod.ext (Prod.ext (hi 17 (by decide)) (hi 22 (by decide)))
    (Prod.ext (hi 23 (by decide)) (hi 25 (by decide)))
end
end OX4
