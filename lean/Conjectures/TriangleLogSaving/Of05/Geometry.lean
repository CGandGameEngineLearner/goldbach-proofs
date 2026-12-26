import Conjectures.TriangleLogSaving.Of05.Tests
import Conjectures.TriangleLogSaving.Of01.Classify
import Conjectures.TriangleLogSaving.Of02

namespace OF05
open OA07Frame Finset OF02Frame
open scoped Classical
noncomputable section

def key (p : Pattern) := (p.er, p.flips.toFinset)
set_option maxRecDepth 8192 in
lemma catalogue : OF01Proof.P20 = (patterns.map key).toFinset := by decide +kernel

def RowsAgree (e : ℕ) (w v : ℕ → ℝ) :=
  ∀ i ∈ I.erase e, score w i ^ 2 = score v i ^ 2

def Flipped (e : ℕ) (w v : ℕ → ℝ) :=
  (I.erase e).filter fun i => score w i ≠ score v i

def bad (C : Finset ℕ) := I.filter fun e =>
  ¬ injS goodS (insert C ((I.erase e).image R))

lemma mem_bad {C : Finset ℕ} {e : ℕ} :
    e ∈ bad C ↔ e ∈ I ∧ ∃ w v, goodS w ∧ goodS v ∧ ¬ eqDS w v ∧
      RowsAgree e w v ∧ (linS C w)^2 = (linS C v)^2 := by
  rw [bad, mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    unfold injS at h
    push Not at h
    obtain ⟨w,v,hw,hv,hs,hn⟩ := h
    refine ⟨w,v,hw,hv,hn,?_,hs C (mem_insert_self ..)⟩
    intro i hi
    rw [← readout, ← readout]
    exact hs _ (mem_insert_of_mem (mem_image_of_mem R hi))
  · rintro ⟨w,v,hw,hv,hn,hs,hc⟩ h
    apply hn (h w v hw hv ?_)
    intro U hU
    rcases mem_insert.mp hU with rfl | hm
    · exact hc
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
    rw [linS, linS, readout, readout]
    exact hs i hi

lemma match_pattern {e : ℕ} (he : e ∈ I) {w v : ℕ → ℝ}
    (hw : goodS w) (hv : goodS v) (hn : ¬ eqDS w v) (hs : RowsAgree e w v) :
    ∃ p ∈ patterns, (p.er = e ∨ p.er = 179) ∧ RowsAgree p.er w v ∧
      Flipped p.er w v = p.flips.toFinset := by
  let r := if score w e = score v e then 179 else e
  have hr : r = e ∨ r = 179 := by unfold r; split <;> simp
  have hr' : r < 180 := by have : e < 179 := mem_range.mp he; omega
  have hdiff : r = 179 ∨ score w r ≠ score v r := by unfold r; split <;> simp_all
  have hs' : RowsAgree r w v := by
    intro i hi
    by_cases h : i = e
    · subst i
      have hne := (mem_erase.mp hi).1
      have heq : score w e = score v e := by
        by_contra h'
        exact hne (ite_eq_right h').symm
      rw [heq]
    exact hs i (mem_erase.mpr ⟨h, (mem_erase.mp hi).2⟩)
  have hmem : (r, Flipped r w v) ∈ OF01Proof.P20 :=
    OF01Proof.mem_P20_of_good hr' hw hv hn hs' rfl hdiff
  rw [catalogue, List.mem_toFinset, List.mem_map] at hmem
  obtain ⟨p,hp,h⟩ := hmem
  change (p.er, p.flips.toFinset) = _ at h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  exact ⟨p,hp,h1.symm ▸ hr,h1.symm ▸ hs',by rw [h1,h2]⟩

lemma active_eq {p : Pattern} {w v : ℕ → ℝ}
    (hf : Flipped p.er w v = p.flips.toFinset) :
    OF01Proof.active p.er (w-v) = p.flips.toFinset := by
  have hd (i : ℕ) : score (w-v) i = score w i - score v i := by
    simp only [score, Pi.sub_apply, sum_sub_distrib]
    ring
  rw [← hf]
  ext i
  simp only [OF01Proof.active, Flipped, mem_filter, hd, sub_ne_zero]

lemma scaled {p : Pattern} (hp : p ∈ patterns) {w v : ℕ → ℝ}
    (hn : ¬ eqDS w v) (hf : Flipped p.er w v = p.flips.toFinset) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x ∈ D, (w-v) x = c * realVec p.d x := by
  apply direction (verified_mem hp)
  · intro i hi he hn'
    by_contra hne
    have hm : i ∈ OF01Proof.active p.er (w-v) :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨he,hi⟩,hne⟩
    rw [active_eq hf, List.mem_toFinset] at hm
    exact hn' hm
  · exact fun h => hn fun i hi => sub_eq_zero.mp (h i hi)

lemma pair_sub {a b : ℕ} (ha : a ∈ D) (hb : b ∈ D) : ({a,b} : Finset ℕ) ⊆ D := by
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl <;> assumption

lemma pair_delta {p : Pattern} (hp : Verified p) {a b : ℕ}
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b)
    {w v : ℕ → ℝ} {c : ℝ} (hd : ∀ x ∈ D, (w-v) x = c * realVec p.d x) :
    linS {a,b} w - linS {a,b} v = -2 * c * ((p.d a + p.d b : ℤ) : ℝ) := by
  have ht : (∑ x ∈ D, w x) - ∑ x ∈ D, v x = 0 := by
    rw [← sum_sub_distrib]
    change ∑ x ∈ D, (w-v) x = 0
    rw [sum_congr rfl hd, ← mul_sum, real_sum, hp.1, Int.cast_zero, mul_zero]
  have ha' : w a - v a = c * (p.d a : ℝ) := hd a ha
  have hb' : w b - v b = c * (p.d b : ℝ) := hd b hb
  rw [linS, linS, lin_eq_score_gen _ (pair_sub ha hb), lin_eq_score_gen _ (pair_sub ha hb),
    sum_pair hab, sum_pair hab, Int.cast_add]
  linear_combination ht - 2 * ha' - 2 * hb'

set_option maxRecDepth 8192 in
lemma rules_out {p : Pattern} (hp : p ∈ patterns) {a b : ℕ}
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≠ b) (hpass : passes p a b = true)
    {w v : ℕ → ℝ} (hw : goodS w) (hv : goodS v) (hn : ¬ eqDS w v)
    (hs : RowsAgree p.er w v) (hf : Flipped p.er w v = p.flips.toFinset)
    (hc : (linS {a,b} w)^2 = (linS {a,b} v)^2) : False := by
  have h := verified_mem hp
  obtain ⟨c, hc0, hd⟩ := scaled hp hn hf
  obtain ⟨hnz,hbl⟩ := Bool.and_eq_true_iff.mp hpass
  have hne : linS {a,b} w - linS {a,b} v ≠ 0 := by
    rw [pair_delta h ha hb hab hd]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hc0) (Int.cast_ne_zero.mpr (bne_iff_ne.mp hnz))
  have hh : OF01Proof.Half (w+v) {a,b} := by
    have he := (sq_eq_sq_iff_eq_or_eq_neg.mp hc).resolve_left (sub_ne_zero.mp hne)
    rw [linS,linS,lin_eq_score_gen _ (pair_sub ha hb),lin_eq_score_gen _ (pair_sub ha hb)] at he
    simp only [OF01Proof.Half, Pi.add_apply, sum_add_distrib]
    linarith only [he]
  have scene := OF01Proof.make_scene hw.1 hv.1 hw.2 hs
  have alive {x : ℕ} (hx : x ∈ D) (hnx : p.d x ≠ 0) : x ∈ OF01Proof.live (w+v) := by
    apply scene.incl
    exact mem_filter.mpr ⟨hx, by rw [hd _ hx]; exact mul_ne_zero hc0 (Int.cast_ne_zero.mpr hnx)⟩
  obtain ⟨i,hi,ht⟩ := List.any_eq_true.mp hbl
  have hiI : i ∈ I := mem_range.mpr (h.2.1 i hi)
  have hh' := scene.bal i (by rw [active_eq hf, List.mem_toFinset]; exact hi)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    bne_iff_ne] at ht
  rcases ht with ⟨ha0,hb0⟩ | ⟨⟨ha1,hb1⟩,x,hx,⟨hxa,hxb⟩,hx0⟩
  · have hdis : Disjoint ({a,b} : Finset ℕ) (R i) := by
      apply disjoint_left.mpr
      intro x hx hx'
      have hbit := (bit hiI _).mpr hx'
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Bool.false_ne_true (ha0.symm.trans hbit)
      · exact Bool.false_ne_true (hb0.symm.trans hbit)
    have hsub := OF01Proof.full scene (pair_sub ha hb) (inside i) hh hh' hdis
    obtain ⟨⟨hnd,hlen⟩,hsp⟩ := h.2.2.2.2.2
    have hcard : p.spare.toFinset ⊆ ({a,b} : Finset ℕ) := by
      intro x hx
      obtain ⟨h1,h2,h3⟩ := hsp x (List.mem_toFinset.mp hx)
      apply (mem_union.mp (hsub (alive (mem_range.mpr h1) h2))).resolve_right
      rw [← bit hiI, h3 i hi]
      decide
    have hle := card_le_card hcard
    rw [List.toFinset_card_of_nodup hnd, card_pair hab] at hle
    omega
  · have hsub : ({a,b} : Finset ℕ) ⊆ R i := by
      intro y hy
      simp only [mem_insert,mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact (bit hiI _).mp ha1
      · exact (bit hiI _).mp hb1
    have hxi : x ∈ R i := by rw [← tab hiI, List.mem_toFinset]; exact hx
    have hx' := OF01Proof.vanish scene hsub (inside i)
      (by unfold OF01Proof.Half at hh hh'; linarith only [hh,hh']) (alive (inside i hxi) hx0) hxi
    simp [hxa,hxb] at hx'

end
end OF05
