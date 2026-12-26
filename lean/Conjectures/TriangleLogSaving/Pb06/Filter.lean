import Conjectures.TriangleLogSaving.Ow05.Choose

namespace F.Cup.PB06
open Finset

/-- Remaining deficiencies, indexed by the permutation of the 784 base tests.
    The base has no hit at index 6 and one hit at each of the other indices. -/
def misses (S : Finset ℕ) := (range 784).filter fun t =>
  (S.filter fun i => mt t i).card < (if t = 6 then 2 else 1)

open scoped Classical

noncomputable def gapsOf (M : Finset (Finset ℕ)) := tests.filter fun q => count M q < 2

variable {H : Finset (Finset ℕ)} {a : Finset ℕ → ℕ} {t : ℕ}

theorem encode_of_subset (h : H ⊆ E) : ∃ a, Encodes H a := by
  choose! a ha using fun C (hc : C ∈ H) => F.listed C (h hc)
  refine ⟨a, ?_, ha⟩
  intro C hc U hu eq
  exact F.axis_unique (h hc) (h hu) (ha _ hc) (eq.symm ▸ ha _ hu)

theorem encode_image {S : Finset ℕ} {u : ℕ → Finset ℕ}
    (hj : Set.InjOn u (↑S : Set ℕ)) (hx : ∀ i ∈ S, Axis (u i) i) :
    ∃ a, Encodes (S.image u) a ∧ (S.image u).image a = S := by
  let b := Function.invFunOn u (↑S : Set ℕ)
  have hb (i : ℕ) (hi : i ∈ S) : b (u i) = i := hj.leftInvOn_invFunOn hi
  refine ⟨b, ⟨?_, ?_⟩, ?_⟩
  · intro C hc U hu e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    rw [hb i hi, hb j hj] at e
    exact congrArg u e
  · intro C hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    rw [hb i hi]
    exact hx i hi
  · ext i
    constructor
    · intro hi
      obtain ⟨C,hC,rfl⟩ := mem_image.mp hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hC
      rwa [hb j hj]
    · intro hi
      exact mem_image.mpr ⟨u i, mem_image_of_mem _ hi, hb i hi⟩

/-- A left inverse certificate for the column ordering used by 'probe'. -/
private def invXi (j : ℕ) := (0x204801fc7e1f47c1ec7a1e4781dc761d4741cc721c4701bc6e1b46c1ac6a1a46819c661946418c621846017c5e1745c16c5a1645815c561545414c521445013c4e1344c12c4a1244811c461144410c42104400fc3e0f43c0ec3a0e4380dc360d4340cc320c4300bc2e0b42c0ac2a0a42809c260942408c220842007c1e0741c06c1a0641805c160541401813048110400f0380d0300b02809020070140400c0200400c3f0ec370cc2f0ac2708c1f06c1704c0f02c0700bfefebf6fcbeefabe6f8bdef6bd6f4bcef2bc6f0bbeeebb6ecbaeeaba6e8b9ee6b96e4b8ee2b86e0b7edeb76dcb6edab66d8b5ed6b56d4b4ed2b46d0b3eceb36ccb2ecab26c8b1ec6b16c4b0ec2b06c0afebeaf6bcaeebaae6b8adeb6ad6b4aceb2ac6b0abeaeab6acaaeaaaa6a8a9ea6a96a4a8ea2a86a0a7e9ea769ca6e9aa6698a5e96a5694a4e92a4690a3e8ea368ca2e8aa2688a1e86a1684a0e82a06809fe7e9f67c9ee7a9e6789de769d6749ce729c6709be6e9b66c9ae6a9a66899e669966498e629866097e5e9765c96e5a9665895e569565494e529465093e4e9364c92e4a9264891e469164490e42906408fe3e8f63c8ee3a8e6388de368d6348ce328c6308be2e8b62c8ae2a8a62889e268962488e228862087e1e8761c86e1a8661885e168561484e128461083e0e8360c82e0a8260881e068160480e02806007fdfe7f5fc7edfa7e5f87ddf67d5f47cdf27c5f07bdee7b5ec7adea7a5e879de6795e478de2785e077dde775dc76dda765d875dd6755d474dd2745d073dce735cc72dca725c871dc6715c470dc2705c06fdbe6f5bc6edba6e5b86ddb66d5b46cdb26c5b06bdae6b5ac6adaa6a5a869da6695a468da2685a067d9e6759c66d9a6659865d966559464d926459063d8e6358c62d8a6258861d866158460d82605805fd7e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a56859d665956458d625856057d5e5755c56d5a5655855d565555454d525455053d4e5354c52d4a5254851d465154450d42505404fd3e4f53c4ed3a4e5384dd364d5344cd324c5304bd2e4b52c4ad2a4a52849d264952448d224852047d1e4751c46d1a4651845d164551444d124451043d0e4350c42d0a4250841d064150440d02405003fcfe3f4fc3ecfa3e4f83dcf63d4f43ccf23c4f03bcee3b4ec3acea3a4e839ce6394e438ce2384e037cde374dc36cda364d835cd6354d434cd2344d033cce334cc32cca324c831cc6314c430cc2304c02fcbe2f4bc2ecba2e4b82dcb62d4b42ccb22c4b02bcae2b4ac2acaa2a4a829ca6294a428ca2284a027c9e2749c26c9a2649825c962549424c922449023c8e2348c22c8a2248821c862148420c82 >>> (10*j)) % 1024

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem invXi_spec : ∀ t ∈ List.range 784, invXi (xi t) = t := by decide +kernel

private theorem xi_mem (ht : t ∈ range 784) : xi t ∈ range 784 :=
  mem_range.mpr (boundedXi t (List.mem_range.mpr (mem_range.mp ht)))

theorem probe_inj : Set.InjOn probe (↑(range 784) : Set ℕ) := by
  intro i hi j hj h
  have e := Separation.bad_inj (xi_mem hi) (xi_mem hj) h
  exact (invXi_spec i (List.mem_range.mpr (mem_range.mp hi))).symm.trans
    ((congrArg invXi e).trans (invXi_spec j (List.mem_range.mpr (mem_range.mp hj))))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem probe_gap (ht : t < 784) : probe t ∈ F.gaps :=
  (Separation.Petal.listed (xi_mem (mem_range.mpr ht))).1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem probes_eq : (range 784).image probe = F.gaps := by
  apply eq_of_subset_of_card_le
  · intro q hq
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
    exact probe_gap (mem_range.mp ht)
  · rw [Separation.gaps_card, card_image_of_injOn probe_inj, card_range]

theorem probe6 : probe 6 = (12,46,92,118) := by decide +kernel

theorem probe678 : probe 678 = (158,112,158,139) := by decide +kernel

theorem probe725 : probe 725 = (164,99,164,121) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem hit_iff_mt {i : ℕ} {C : Finset ℕ} (ax : Axis C i)
    (ht : t < 784) : hit C (probe t) ↔ mt t i = true := by
  have hp := (mem_filter.mp (probe_gap ht)).1
  refine ⟨to_mt ax hp, ?_⟩
  intro h
  unfold mt at h
  generalize probe t = q at hp h ⊢
  obtain ⟨x,y,z,w⟩ := q
  have hx := (mem_filter.mp hp).1
  simp only [mem_product] at hx
  obtain ⟨hx,hy,hz,hw⟩ := hx
  rcases ax.2 with rfl | rfl <;>
    by_cases e : x = z <;>
    simp [hit,paint,e,hx,hy,hz,hw] at h ⊢ <;>
    grind

theorem count_eq (ha : Encodes H a) (ht : t < 784) :
    count H (probe t) = ((H.image a).filter fun i => mt t i).card := by
  have he : (H.filter fun C => hit C (probe t)) = H.filter fun C => mt t (a C) :=
    filter_congr fun C hC => hit_iff_mt (ha.2 C hC) ht
  unfold count
  rw [he, filter_image, card_image_of_injOn (ha.1.mono (filter_subset _ H))]

theorem count_union (h : H ⊆ E) (q : ℕ × ℕ × ℕ × ℕ) :
    count (B ∪ H) q = count B q + count H q := by
  have hd : Disjoint B H := disjoint_left.mpr fun _ hc hC => (mem_filter.mp (h hC)).2.1.2.1 hc
  have ds : Disjoint (B.filter fun C => hit C q) (H.filter fun C => hit C q) :=
    Disjoint.mono (filter_subset _ B) (filter_subset _ H) hd
  unfold count
  rw [filter_union, card_union_of_disjoint ds]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem probe_mem_iff (h : H ⊆ E) (ha : Encodes H a) (ht : t < 784) :
    probe t ∈ gapsOf (B ∪ H) ↔ t ∈ misses (H.image a) := by
  have hg := probe_gap ht
  have hz : probe t = (12,46,92,118) ↔ t = 6 := by
    rw [← probe6]
    exact ⟨fun he => probe_inj (mem_range.mpr ht) (mem_range.mpr (by decide : 6 < 784)) he,
      congrArg probe⟩
  rw [gapsOf, misses, mem_filter, mem_filter, mem_range, count_union h,
    Separation.gaps_one _ hg, count_eq ha ht, if_congr hz rfl rfl]
  simp only [(mem_filter.mp hg).1, ht, true_and]
  split <;> omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem gaps_eq_image (h : H ⊆ E) (ha : Encodes H a) :
    gapsOf (B ∪ H) = (misses (H.image a)).image probe := by
  ext q
  constructor
  · intro hq
    obtain ⟨ht,hc⟩ := mem_filter.mp hq
    rw [count_union h] at hc
    have hg : q ∈ F.gaps := mem_filter.mpr ⟨ht, lt_of_le_of_lt (Nat.le_add_right _ _) hc⟩
    rw [← probes_eq] at hg
    obtain ⟨t,ht784,rfl⟩ := mem_image.mp hg
    exact mem_image_of_mem probe ((probe_mem_iff h ha (t := t) (mem_range.mp ht784)).mp hq)
  · intro hq
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hq
    exact (probe_mem_iff h ha (mem_range.mp (mem_filter.mp ht).1)).mpr ht

theorem gaps_card (h : H ⊆ E) (ha : Encodes H a) :
    (gapsOf (B ∪ H)).card = (misses (H.image a)).card := by
  rw [gaps_eq_image h ha]
  exact card_image_of_injOn (probe_inj.mono (filter_subset _ _))

theorem one_gap_iff (h : H ⊆ E) (ha : Encodes H a) :
    (gapsOf (B ∪ H)).card = 1 ↔ ∃ k, misses (H.image a) = {k} := by
  rw [gaps_card h ha, card_eq_one]

end F.Cup.PB06
