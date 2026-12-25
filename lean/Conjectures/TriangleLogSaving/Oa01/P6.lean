import Conjectures.TriangleLogSaving.Oa01.P1
import Conjectures.TriangleLogSaving.Oa01.P3
import Conjectures.TriangleLogSaving.Oa01.P4
import Conjectures.TriangleLogSaving.Oa01.P5

open Finset

namespace WOa01

def triProp (c : Finset ℕ × Finset ℕ × Finset ℕ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ u ∈ D, x ≠ y → x ≠ u → y ≠ u →
    2 ≤ (I.filter fun i => sep (tab c i) x y ∧ sep (tab c i) x u).card

def quadProp (c : Finset ℕ × Finset ℕ × Finset ℕ) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ u ∈ D, ∀ v ∈ D,
    x ≠ y → x ≠ u → x ≠ v → y ≠ u → y ≠ v → u ≠ v →
    2 ≤ (I.filter fun i => sep (tab c i) x y ∧ ¬ sep (tab c i) u v).card

lemma mem_toFinsetSet {L : List (List ℕ)} {U : Finset ℕ} (h : U ∈ toFinsetSet L) :
    ∃ l ∈ L, l.toFinset = U := by
  simp only [toFinsetSet, List.mem_toFinset, List.mem_map] at h; exact h

lemma tri_nec_one {U1 U2 U3 : List ℕ} (h1 : U1 ∈ S1L) (h2 : U2 ∈ S2L) (h3 : U3 ∈ S3L)
    (ht : triProp (U1.toFinset, U2.toFinset, U3.toFinset))
    (coord a b x y u : ℕ) (hw : (coord, a, b, x, y, u) ∈ triWits) :
    (coord = 1 → sep U1.toFinset a b) ∧
    (coord = 2 → sep U2.toFinset a b) ∧
    (coord = 3 → sep U3.toFinset a b) := by
  obtain ⟨hx, hy, hu, hxy, hxu, hyu, hlt⟩ := triWitsOK (coord, a, b, x, y, u) hw
  dsimp only at hx hy hu hxy hxu hyu hlt
  have hge := ht x hx y hy u hu hxy hxu hyu
  have heq_f : (I.filter fun i => sep (tab (U1.toFinset, U2.toFinset, U3.toFinset) i) x y ∧
      sep (tab (U1.toFinset, U2.toFinset, U3.toFinset) i) x u) =
      I.filter fun i => sep (tab (U1.toFinset, U2.toFinset, U3.toFinset) i) x y ∧
      ¬ sep (tab (U1.toFinset, U2.toFinset, U3.toFinset) i) y u :=
    filter_congr fun i _ => by unfold sep; tauto
  rw [heq_f, count_total_eq hx hy U1 U2 U3] at hge
  have hcontra
      (h1p : (if coord == 1 then fun U => !sepL U a b else fun _ => true) U1 = true)
      (h2p : (if coord == 2 then fun U => !sepL U a b else fun _ => true) U2 = true)
      (h3p : (if coord == 3 then fun U => !sepL U a b else fun _ => true) U3 = true) : False := by
    have m1 := le_maxPair H1L S1L (if coord == 1 then fun U => !sepL U a b else fun _ => true) x y y u h1 h1p (S_sub_H.1 U1 h1)
    have m2 := le_maxPair H2L S2L (if coord == 2 then fun U => !sepL U a b else fun _ => true) x y y u h2 h2p (S_sub_H.2.1 U2 h2)
    have m3 := le_maxPair H3L S3L (if coord == 3 then fun U => !sepL U a b else fun _ => true) x y y u h3 h3p (S_sub_H.2.2 U3 h3)
    dsimp only [witMax] at hlt; omega
  refine ⟨?_, ?_, ?_⟩
  · intro hc; subst hc; by_contra hns
    have hb : !sepL U1 a b = true := by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact fun h => hns ((sepL_iff U1 a b).mp h)
    exact hcontra (by simpa using hb) (by simp) (by simp)
  · intro hc; subst hc; by_contra hns
    have hb : !sepL U2 a b = true := by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact fun h => hns ((sepL_iff U2 a b).mp h)
    exact hcontra (by simp) (by simpa using hb) (by simp)
  · intro hc; subst hc; by_contra hns
    have hb : !sepL U3 a b = true := by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact fun h => hns ((sepL_iff U3 a b).mp h)
    exact hcontra (by simp) (by simp) (by simpa using hb)

lemma quad_nec_one {U1 U2 U3 : List ℕ} (h1 : U1 ∈ S1L) (h2 : U2 ∈ S2L) (h3 : U3 ∈ S3L)
    (hq : quadProp (U1.toFinset, U2.toFinset, U3.toFinset))
    (coord a b x y u v : ℕ) (hw : (coord, a, b, x, y, u, v) ∈ quadWits) :
    (coord = 1 → sep U1.toFinset a b) ∧ (coord = 3 → sep U3.toFinset a b) := by
  obtain ⟨hx, hy, hu, hv, hxy, hxu, hxv, hyu, hyv, huv, hlt⟩ := quadWitsOK (coord, a, b, x, y, u, v) hw
  dsimp only at hx hy hu hv hxy hxu hxv hyu hyv huv hlt
  have hge := hq x hx y hy u hu v hv hxy hxu hxv hyu hyv huv
  rw [count_total_eq hx hy U1 U2 U3] at hge
  have hcontra
      (h1p : (if coord == 1 then fun U => !sepL U a b else fun _ => true) U1 = true)
      (h2p : (if coord == 2 then fun U => !sepL U a b else fun _ => true) U2 = true)
      (h3p : (if coord == 3 then fun U => !sepL U a b else fun _ => true) U3 = true) : False := by
    have m1 := le_maxPair H1L S1L (if coord == 1 then fun U => !sepL U a b else fun _ => true) x y u v h1 h1p (S_sub_H.1 U1 h1)
    have m2 := le_maxPair H2L S2L (if coord == 2 then fun U => !sepL U a b else fun _ => true) x y u v h2 h2p (S_sub_H.2.1 U2 h2)
    have m3 := le_maxPair H3L S3L (if coord == 3 then fun U => !sepL U a b else fun _ => true) x y u v h3 h3p (S_sub_H.2.2 U3 h3)
    dsimp only [witMax] at hlt; omega
  refine ⟨?_, ?_⟩
  · intro hc; subst hc; by_contra hns
    have hb : !sepL U1 a b = true := by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact fun h => hns ((sepL_iff U1 a b).mp h)
    exact hcontra (by simpa using hb) (by simp) (by simp)
  · intro hc; subst hc; by_contra hns
    have hb : !sepL U3 a b = true := by rw [Bool.not_eq_true', Bool.eq_false_iff]; exact fun h => hns ((sepL_iff U3 a b).mp h)
    exact hcontra (by simp) (by simp) (by simpa using hb)

lemma sep_xy_xu_iff (U : Finset ℕ) (x y u : ℕ) :
    (sep U x y ∧ sep U x u) ↔ (sep U x y ∧ ¬ sep U y u) := by
  unfold sep; tauto

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
lemma tri_iff {c : Finset ℕ × Finset ℕ × Finset ℕ}
    (hc : c ∈ S1F ×ˢ (S2F ×ˢ S3F)) :
    triProp c ↔ tri1 c.1 ∧ tri2 c.2.1 ∧ tri3 c.2.2 := by
  rcases c with ⟨c1, c2, c3⟩
  obtain ⟨h1F, h23F⟩ := mem_product.mp hc
  obtain ⟨h2F, h3F⟩ := mem_product.mp h23F
  obtain ⟨U1, hU1, rfl⟩ := mem_toFinsetSet h1F
  obtain ⟨U2, hU2, rfl⟩ := mem_toFinsetSet h2F
  obtain ⟨U3, hU3, rfl⟩ := mem_toFinsetSet h3F
  constructor
  · intro ht
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · exact (tri_nec_one hU1 hU2 hU3 ht 1 19 103 19 73 103 (by decide)).1 rfl
    · exact (tri_nec_one hU1 hU2 hU3 ht 1 21 106 21 20 106 (by decide)).1 rfl
    · exact (tri_nec_one hU1 hU2 hU3 ht 1 22 110 22 20 110 (by decide)).1 rfl
    · exact (tri_nec_one hU1 hU2 hU3 ht 1 46 112 46 44 112 (by decide)).1 rfl
    · exact (tri_nec_one hU1 hU2 hU3 ht 2 24 150 24 54 150 (by decide)).2.1 rfl
    · exact (tri_nec_one hU1 hU2 hU3 ht 2 52 134 52 14 134 (by decide)).2.1 rfl
    · exact (tri_nec_one hU1 hU2 hU3 ht 2 93 111 93 48 111 (by decide)).2.1 rfl
    · exact (tri_nec_one hU1 hU2 hU3 ht 3 7 89 7 5 89 (by decide)).2.2 rfl
    · exact (tri_nec_one hU1 hU2 hU3 ht 3 7 108 7 30 108 (by decide)).2.2 rfl
    · exact (tri_nec_one hU1 hU2 hU3 ht 3 34 128 34 32 128 (by decide)).2.2 rfl
    · exact (tri_nec_one hU1 hU2 hU3 ht 3 42 169 42 41 169 (by decide)).2.2 rfl
  · rintro ⟨ht1, ht2, ht3⟩
    have hU1t : U1.toFinset ∈ S1TriF := by rw [← filter_eqs.1]; exact mem_filter.mpr ⟨h1F, ht1⟩
    have hU2t : U2.toFinset ∈ S2TriF := by rw [← filter_eqs.2.1]; exact mem_filter.mpr ⟨h2F, ht2⟩
    have hU3t : U3.toFinset ∈ S3TriF := by rw [← filter_eqs.2.2.1]; exact mem_filter.mpr ⟨h3F, ht3⟩
    obtain ⟨V1, hV1, hV1eq⟩ := mem_toFinsetSet hU1t
    obtain ⟨V2, hV2, hV2eq⟩ := mem_toFinsetSet hU2t
    obtain ⟨V3, hV3, hV3eq⟩ := mem_toFinsetSet hU3t
    rw [← hV1eq, ← hV2eq, ← hV3eq]
    intro x hx y hy u hu hxy hxu hyu
    have hrew : (I.filter fun i => sep (tab (V1.toFinset, V2.toFinset, V3.toFinset) i) x y ∧
        sep (tab (V1.toFinset, V2.toFinset, V3.toFinset) i) x u) =
        I.filter fun i => sep (tab (V1.toFinset, V2.toFinset, V3.toFinset) i) x y ∧
        ¬ sep (tab (V1.toFinset, V2.toFinset, V3.toFinset) i) y u :=
      filter_congr fun i _ => sep_xy_xu_iff _ x y u
    rw [hrew]
    have hmain (a b : ℕ) (ha : a ∈ D) (hb : b ∈ D) (hab : a < b)
        (z w : ℕ) (hz : z ∈ D) (hw : w ∈ D)
        (hne1 : ¬(a = z ∧ b = w)) (hne2 : ¬(b = z ∧ a = w))
        (hmeet : z = a ∨ z = b ∨ w = a ∨ w = b) :
        2 ≤ (I.filter fun i => sep (tab (V1.toFinset, V2.toFinset, V3.toFinset) i) a b ∧
            ¬ sep (tab (V1.toFinset, V2.toFinset, V3.toFinset) i) z w).card := by
      have hcase (p q : ℕ) (hpq : (p, q) ∈ excList a b)
          (hm : p = a ∨ p = b ∨ q = a ∨ q = b) :
          2 ≤ (I.filter fun i => sep (tab (V1.toFinset, V2.toFinset, V3.toFinset) i) a b ∧
              ¬ sep (tab (V1.toFinset, V2.toFinset, V3.toFinset) i) p q).card := by
        rw [count_total_eq ha hb V1 V2 V3]
        unfold excList at hpq
        cases hf : (excRow a).find? (fun r => r.1 == b) with
        | none => rw [hf] at hpq; cases hpq
        | some e =>
          rw [hf] at hpq
          have hemem := List.mem_of_find?_eq_some hf
          have heb : e.1 = b := by simpa using List.find?_some hf
          subst heb
          have hok := triExcOK a ha e hemem (p, q) hpq hm
          dsimp only at hok
          have m1 := minPair_le H1L S1TriL a e.1 p q hV1
          have m2 := minPair_le H2L S2TriL a e.1 p q hV2
          have m3 := minPair_le H3L S3TriL a e.1 p q hV3
          omega
      by_cases hex1 : (z, w) ∈ excList a b
      · exact hcase z w hex1 hmeet
      · by_cases hex2 : (w, z) ∈ excList a b
        · have hsw : (I.filter fun i => sep (tab (V1.toFinset, V2.toFinset, V3.toFinset) i) a b ∧
              ¬ sep (tab (V1.toFinset, V2.toFinset, V3.toFinset) i) z w) =
              I.filter fun i => sep (tab (V1.toFinset, V2.toFinset, V3.toFinset) i) a b ∧
              ¬ sep (tab (V1.toFinset, V2.toFinset, V3.toFinset) i) w z :=
            filter_congr fun i _ => and_congr_right' (not_congr (sep_symm _ _ _))
          rw [hsw]
          apply hcase w z hex2
          rcases hmeet with h | h | h | h
          · exact .inr (.inr (.inl h))
          · exact .inr (.inr (.inr h))
          · exact .inl h
          · exact .inr (.inl h)
        · exact fix_two_of_not_exc hab ha hb hz hw hne1 hne2 hex1 hex2 _
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hmain x y hx hy hlt y u hy hu (fun h => hxy h.1) (fun h => hxu h.2) (.inr (.inl rfl))
    · have hsym : (I.filter fun i => sep (tab (V1.toFinset, V2.toFinset, V3.toFinset) i) x y ∧
          ¬ sep (tab (V1.toFinset, V2.toFinset, V3.toFinset) i) y u) =
          I.filter fun i => sep (tab (V1.toFinset, V2.toFinset, V3.toFinset) i) y x ∧
          ¬ sep (tab (V1.toFinset, V2.toFinset, V3.toFinset) i) y u :=
        filter_congr fun i _ => and_congr_left' (sep_symm _ _ _)
      rw [hsym]
      exact hmain y x hy hx hgt y u hy hu (fun h => hxu h.2) (fun h => hxy h.1) (.inl rfl)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 32768 in
lemma quad_iff {c : Finset ℕ × Finset ℕ × Finset ℕ}
    (hc : c ∈ S1F ×ˢ (S2F ×ˢ S3F)) :
    quadProp c ↔ quad1 c.1 ∧ quad3 c.2.2 := by
  rcases c with ⟨c1, c2, c3⟩
  obtain ⟨h1F, h23F⟩ := mem_product.mp hc
  obtain ⟨h2F, h3F⟩ := mem_product.mp h23F
  obtain ⟨U1, hU1, rfl⟩ := mem_toFinsetSet h1F
  obtain ⟨U2, hU2, rfl⟩ := mem_toFinsetSet h2F
  obtain ⟨U3, hU3, rfl⟩ := mem_toFinsetSet h3F
  constructor
  · intro hq
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · exact (quad_nec_one hU1 hU2 hU3 hq 1 19 46 17 19 46 16 (by decide)).1 rfl
    · exact (quad_nec_one hU1 hU2 hU3 hq 1 21 22 20 21 0 22 (by decide)).1 rfl
    · exact (quad_nec_one hU1 hU2 hU3 hq 1 106 110 106 110 84 145 (by decide)).1 rfl
    · exact (quad_nec_one hU1 hU2 hU3 hq 3 141 169 141 162 142 169 (by decide)).2 rfl
  · rintro ⟨hq1, hq3⟩
    have hU1q : U1.toFinset ∈ S1QuadF := by rw [← filter_eqs.2.2.2.1]; exact mem_filter.mpr ⟨h1F, hq1⟩
    have hU3q : U3.toFinset ∈ S3QuadF := by rw [← filter_eqs.2.2.2.2.1]; exact mem_filter.mpr ⟨h3F, hq3⟩
    obtain ⟨V1, hV1, hV1eq⟩ := mem_toFinsetSet hU1q
    obtain ⟨V3, hV3, hV3eq⟩ := mem_toFinsetSet hU3q
    rw [← hV1eq, ← hV3eq]
    intro x hx y hy u hu v hv hxy hxu hxv hyu hyv huv
    have hmain (a b : ℕ) (ha : a ∈ D) (hb : b ∈ D) (hab : a < b)
        (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) :
        2 ≤ (I.filter fun i => sep (tab (V1.toFinset, U2.toFinset, V3.toFinset) i) a b ∧
            ¬ sep (tab (V1.toFinset, U2.toFinset, V3.toFinset) i) u v).card := by
      have hcase (p q : ℕ) (hpq : (p, q) ∈ excList a b)
          (hm : p ≠ a ∧ p ≠ b ∧ q ≠ a ∧ q ≠ b) :
          2 ≤ (I.filter fun i => sep (tab (V1.toFinset, U2.toFinset, V3.toFinset) i) a b ∧
              ¬ sep (tab (V1.toFinset, U2.toFinset, V3.toFinset) i) p q).card := by
        rw [count_total_eq ha hb V1 U2 V3]
        unfold excList at hpq
        cases hf : (excRow a).find? (fun r => r.1 == b) with
        | none => rw [hf] at hpq; cases hpq
        | some e =>
          rw [hf] at hpq
          have hemem := List.mem_of_find?_eq_some hf
          have heb : e.1 = b := by simpa using List.find?_some hf
          subst heb
          have hok := quadExcOK a ha e hemem (p, q) hpq hm
          dsimp only at hok
          have m1 := minPair_le H1L S1QuadL a e.1 p q hV1
          have m2 := minPair_le H2L S2L a e.1 p q hU2
          have m3 := minPair_le H3L S3QuadL a e.1 p q hV3
          omega
      by_cases hex1 : (u, v) ∈ excList a b
      · exact hcase u v hex1 ⟨hau.symm, hbu.symm, hav.symm, hbv.symm⟩
      · by_cases hex2 : (v, u) ∈ excList a b
        · have hsw : (I.filter fun i => sep (tab (V1.toFinset, U2.toFinset, V3.toFinset) i) a b ∧
              ¬ sep (tab (V1.toFinset, U2.toFinset, V3.toFinset) i) u v) =
              I.filter fun i => sep (tab (V1.toFinset, U2.toFinset, V3.toFinset) i) a b ∧
              ¬ sep (tab (V1.toFinset, U2.toFinset, V3.toFinset) i) v u :=
            filter_congr fun i _ => and_congr_right' (not_congr (sep_symm _ _ _))
          rw [hsw]; exact hcase v u hex2 ⟨hav.symm, hbv.symm, hau.symm, hbu.symm⟩
        · exact fix_two_of_not_exc hab ha hb hu hv (fun h => hau h.1) (fun h => hbu h.1) hex1 hex2 _
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hmain x y hx hy hlt hxu hxv hyu hyv
    · have hsym : (I.filter fun i => sep (tab (V1.toFinset, U2.toFinset, V3.toFinset) i) x y ∧
          ¬ sep (tab (V1.toFinset, U2.toFinset, V3.toFinset) i) u v) =
          I.filter fun i => sep (tab (V1.toFinset, U2.toFinset, V3.toFinset) i) y x ∧
          ¬ sep (tab (V1.toFinset, U2.toFinset, V3.toFinset) i) u v :=
        filter_congr fun i _ => and_congr_left' (sep_symm _ _ _)
      rw [hsym]
      exact hmain y x hy hx hgt hyu hyv hxu hxv

/-! ### Part 5: Rank certificates (3 z-independent restore masks + 15 left-kernel vectors) -/

end WOa01
