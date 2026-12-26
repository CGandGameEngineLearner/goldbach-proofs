import Mathlib
import Conjectures.TriangleLogSaving.Os04.Bound
import Conjectures.TriangleLogSaving.Os04.Geometry
import Conjectures.TriangleLogSaving.Os04.Law
import Conjectures.TriangleLogSaving.Os04.Witness

namespace F
open Finset
open scoped Classical

def patchCode (j : ℕ) := (0x104000000000000000004000000020010000dbc8080842301b5c3a047e023633db1154ce2054caea38fdf3e774ece2d3dd8f042e1300080010800692a2b8e04182114061a484061e503997aaec4daff72929171c080042280434908080ca0520954d81b094052002000000000050000000000000000000000000000000080bc6657310c1468347036a128808191663a2442800c00000000000000000000000000000000000000000080000000401000000000000000000200000000000001400000000800400a022050088000000c0028040000280000000000000100440a011000000180040000000500000000000000000000000000000000000000000020000440000000000404000000000000000000000004000080000000000080000000000000000000000000002000800000000000000000010000000000000000000010040020000000020000000000000000040000000002008004000000000800000000000000000000000000400000000000044100000000000000001000000000080000000000000120000000000000000000000000010000000000000000000000000000000040000000000008004000000224800000000000000000000000000001000800000044000000000000000001000000000000200100000000020000000000000000200000000000000000000001120000000000000000040000000000000000000000220800000000000000000000000000000000000000000900000000000000001000 >>> (171*j)) % (2^171)
def patch (j : ℕ) := paint (patchCode j)
def patchSlot (k j : ℕ) := (0xcda928b98b51736a4a2e62cc5cda928b98b28f36a4a2e62ca4cde928c18b41737a4a3062ce4cde928b9ab20336a4a2e6aca0cda928b9ab28b38ad22f6ac62cd6938bdab50735a4e2f6ad22 >>> (5*(10*k+j))) % 32
def patchRoof (j : ℕ) : ℕ := (0x202048404000000400000007c000000000001b7cd005ffff800007ffdf0155fcf08a11013c34a0a03fc01dfbfffffffff00001414155001fc5505541e391ffffc017ffffffffe000020282a00ff38a02aa03c4efffff802fffffffffc0000401010066674405101189dfffff0008000000000010000000c00000000000000081600122bffbf00000fffbe8cade1f51522a4600841507f803de00000000000000000000000000000001c0000120010400000200000400007800000000000002000000198e20000038f82a55994817005410000000040401003bfff000003170408912902e0028200000000800000077ffe000000000000000001c00000000000000000000804c008000000004008000200000400006000000007a009581000000000800000040000000000c00000000940128000000000800010000000000000060000020000404e2000000100402043c00400001000000000000000e2b54000008000800007900800000000000000000000c9780000010410108003200000000080004000000000dd6c000002000000020640000000800000000000000520c2000000100002000c0000000000000000000000022110000008008880086100800002040002000000001abdc800000041110800c0010000000800040000000014f9c00000208020100184020000000000000000000023568000000104042040000000001020001000000000934340000080080800001000000000400020000000002a9400000104000081002000000040000000000000021825 >>> (175*j)) % (2^175)

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 8192 in
theorem patch_checked : ∀ j ∈ List.range 26,
    lawWt (patchCode j) ≤ 85 ∧
    (∀ m ∈ lawMasks, lawWt (patchCode j &&& m) % 2 = 0) ∧
    Shield.tri (patchRoof j) = false ∧
    (∀ i ∈ I \ L, code i ≠ patchCode j ∧ code i ≠ (patchCode j ^^^ full) ∧
      ((patchRoof j).testBit i = true ∨ Shield.cut (code i) (patchCode j) = false)) := by
  decide +kernel

theorem patch_absent {j : ℕ} (h : ∀ i ∈ I \ L, code i ≠ patchCode j ∧
    code i ≠ (patchCode j ^^^ full)) :
    patch j ∉ B ∧ D \ patch j ∉ B := by
  have he (i : ℕ) (u : ℕ) (hu : ∀ x, 171 ≤ x → u.testBit x = false)
      (ha : r i = paint u) : code i = u := by
    apply Nat.eq_of_testBit_eq
    intro x
    by_cases hx : x < 171
    · have hh : x ∈ r i ↔ x ∈ paint u := by rw [ha]
      have hd : x ∈ D := mem_range.mpr hx
      exact Bool.eq_iff_iff.mpr (by simpa [r,paint,hd] using hh)
    · rw [hu x (by omega),code,Nat.testBit_mod_two_pow]
      simp [hx]
  have hz : ∀ x, 171 ≤ x → (patchCode j).testBit x = false := by
    intro x hx
    rw [patchCode,Nat.testBit_mod_two_pow]
    simp [show ¬ x < 171 by omega]
  constructor
  · intro hb
    obtain ⟨i,hi,hb⟩ := mem_image.mp hb
    exact (h i hi).1 (he i _ hz hb)
  · intro hb
    obtain ⟨i,hi,hb⟩ := mem_image.mp hb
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
        simp [paint,patch,Nat.testBit_xor,ht,hd]
      · simp [paint,patch,hd]

theorem patch_ready (j : ℕ) (hj : j < 26) :
    small (patch j) ∧ ok (patch j) ∧ ¬ risk (patch j) := by
  obtain ⟨hc,hp,ht,hr⟩ := patch_checked j (List.mem_range.mpr hj)
  obtain ⟨hb,hco⟩ := patch_absent (j := j) (by
    intro i hi
    exact ⟨(hr i hi).1,(hr i hi).2.1⟩)
  have hd : patch j ⊆ D := filter_subset _ _
  refine ⟨⟨hd,hb,?_⟩,?_,roof_clear _ _ hd hb hco ht ?_⟩
  · rw [patch,lawWt_eq]
    exact hc
  · rw [ok_iff_masks]
    intro m hm
    rw [patch,lawMeet,Nat.even_iff]
    exact hp m hm
  · intro i hi h
    exact (hr i hi).2.2.resolve_right (by simp [Shield.mix_cut h])

theorem patch_E : ∀ j < 26, patch j ∈ E := by
  intro j hj
  obtain ⟨hs,ho,hn⟩ := patch_ready j hj
  exact mem_filter.mpr ⟨mem_powerset.mpr hs.1,hs,ho,(free_iff hs).mpr hn⟩

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 16384 in
theorem slots : ∀ k ∈ List.range 12, ∀ j ∈ List.range 10,
    patchSlot k j < 26 ∧ word k j = patchCode (patchSlot k j) := by decide +kernel

theorem sample_sub {k : ℕ} (hk : k < 12) : sample k ⊆ E := by
  intro C hC
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hC
  have t := slots k (List.mem_range.mpr hk) j (List.mem_range.mpr (mem_range.mp hj))
  rw [showrow,t.2]
  exact patch_E _ t.1
end F
