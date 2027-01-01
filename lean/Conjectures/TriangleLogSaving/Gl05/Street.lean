import Conjectures.TriangleLogSaving.Gl05.Board

-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 Street.

-- Adapted from our GQ05 Street, based on our GL06 Street.
-- Arena and least factor estimates adapted from our Gr05 Shape, Loss and Guarded.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace PeakGL
open Crown

private lemma roughStreet {n z : ℕ} (hn : 81 ≤ n) (hle : n < 2*z) (hz : z.Prime) :
    √(log n) < log z.minFac := by
  have hl : (4:ℝ) ≤ log n := by
    rw [le_log_iff_exp_le (by positivity)]
    calc
      _ = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
      _ ≤ (3:ℝ)^4 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
      _ ≤ _ := by norm_num; exact_mod_cast hn
  rw [hz.minFac_eq]
  have hsq : n < z^2 := hle.trans_le (by nlinarith [hz.two_le])
  have ht := Real.log_lt_log (by positivity : 0 < (n:ℝ))
    (show (n:ℝ) < (z:ℝ)^2 by exact_mod_cast hsq)
  rw [Real.log_pow, Nat.cast_ofNat] at ht
  have hs : √(log n) ≤ log n / 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith
  linarith

private lemma noFive {n : ℕ} (hn : 81 ≤ n) {e : ℕ} (he : e ∈ Uset n) :
    ((n:ℤ)-e) % 5 ≠ 0 := by
  obtain ⟨ha,hw⟩ := mem_filter.mp he
  have hh := (mem_filter.mp ha).2.2
  have hl : (4:ℝ) ≤ log n := by
    rw [le_log_iff_exp_le (by positivity)]
    calc
      _ = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
      _ ≤ (3:ℝ)^4 := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_three.le _
      _ ≤ _ := by norm_num; exact_mod_cast hn
  have ht : log 5 ≤ √(log n) := by
    have hs := sqrt_le_sqrt hl
    rw [show √(4:ℝ) = 2 by norm_num] at hs
    refine le_trans ?_ hs
    rw [log_le_iff_le_exp (by norm_num)]
    rw [show (2 : ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [exp_one_gt_d9]
  intro h
  have hd : 5 ∣ n-e := by omega
  have hm := Nat.minFac_le_of_dvd (by decide : 2 ≤ 5) hd
  have hp : (0:ℝ) < (n-e).minFac := by exact_mod_cast Nat.minFac_pos _
  exact hw.not_ge ((log_le_log hp (by exact_mod_cast hm)).trans ht)

private lemma streetOnly {N m : ℕ} {v : V} {U : USet} {t0 : Picks} (h : Ready N m v U t0)
    {n : ℕ} (hn : (n:ℤ) = H v + S v) {E : Finset ℕ} (eb : E ⊆ Bset n)
    (ef : E ⊆ free n (front n (S v) (board v U t0)) (front n (-S v) (board v U t0))) :
    ∀ t : ℤ, (∀ x ∈ core v U t0, x+t ∈ mirror n E) → t ∈ arms v := by
  have := h.hh
  have := h.ss
  intro t ht
  have hx (x : ℕ) (hx : x ∈ U 0) : (x:ℤ) ∈ core v U t0 :=
    mem_union_left _ (by simp [mainSet,show ∃ i, x ∈ U i from ⟨0,hx⟩])
  have hh := h.only t (by
    intro x hxu
    obtain ⟨e,he,heq⟩ := ht _ (hx x hxu)
    obtain ⟨ha,hw⟩ := mem_filter.mp (eb he)
    have hh := (mem_filter.mp ha).2.2
    refine ⟨by omega, by omega, ?_⟩
    rw [show ((x:ℤ)+t).toNat = n-e by omega]
    exact hw)
  obtain ⟨x,hxU⟩ := card_pos.mp (show 0 < (U 0).card by rw [h.size]; have := h.large; omega)
  have hb : (x:ℤ) ∈ board v U t0 := mem_insert_of_mem (hx x hxU)
  obtain ⟨e,he,heq⟩ := ht _ (hx x hxU)
  have hex := (mem_sdiff.mp (ef he)).2
  simp only [rest,mem_insert] at hh
  rcases hh with rfl|rfl|h'
  · exact (hex (mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨(x:ℤ),hb,by unfold face; omega⟩)))).elim
  · exact (hex (mem_union_right _ (mem_image.mpr ⟨(x:ℤ),hb,by unfold face; omega⟩))).elim
  · exact h'


theorem street {N m : ℕ} {v : V} {U : USet} {t0 : Picks} (h : Ready N m v U t0)
   (ha : ∀ x ∈ board v U t0, ∀ d ∈ arms v, x+d-S v ∉ board v U t0 ∧ x+d+S v ∉ board v U t0) :
   let n := spanN v
   let Z := board v U t0
   let P := front n (S v) Z
   let Q := front n (-S v) Z
   let E := ((Z ×ˢ arms v).image fun p => face n (p.1+p.2))
   (∀ x ∈ Z, 1 ≤ x - S v ∧ x + S v < n) ∧
   P.card = Z.card ∧ P ⊆ Aset n ∧ P ∪ Q ∪ E ⊆ Bset n ∧ Disjoint (Aset n) (Q ∪ E) ∧
   Disjoint Q E ∧ E ⊆ free n P Q ∧
   (∀ x ∈ Z, ∀ d ∈ arms v, x+d ∈ mirror n E) ∧
   (∀ x ∈ mirror n E, x % 5 ≠ 0) ∧
   ∀ t : ℤ, (∀ x ∈ core v U t0, x+t ∈ mirror n E) → t ∈ arms v := by
  intro n Z P Q E
  have hz (x) (hx : x ∈ Z) := (h.centers x hx).1
  have hs := h.ss
  have hh := h.hh
  have hg := h.big
  have hn : (n:ℤ) = H v + S v := Int.toNat_of_nonneg (by omega)
  have hc (x : ℤ) (hx : x ∈ Z) (a : ℤ) (hb : -S v ≤ a ∧ a ≤ S v) :
      (face n (x+a):ℤ) = n-(x+a) ∧ 19 < face n (x+a) ∧
      face n (x+a) ∈ arena n ∧ n-face n (x+a) = (x+a).toNat ∧ 2 ≤ (x+a).toNat := by
    have hx' := hz x hx
    simp only [face,arena,mem_filter,mem_Icc]
    omega
  have plus (x : ℤ) (hx : x ∈ Z) := hc x hx (S v) (by omega)
  have minus (x : ℤ) (hx : x ∈ Z) := hc x hx (-S v) (by omega)
  have hd (d : ℤ) (hd : d ∈ arms v) : -S v ≤ d ∧ d ≤ S v := by
    have ds := h.ds
    rcases mem_union.mp hd with he|he <;> obtain ⟨i,_,rfl⟩ := mem_image.mp he <;>
      fin_cases i <;> norm_num [D,S] <;> omega
  have good (x : ℤ) (hx : x ∈ Z) (d : ℤ) (hd' : d ∈ arms v) :
      face n (x+d) ∈ free n P Q := by
    obtain ⟨he,hl,har,heq,hl'⟩ := hc x hx d (hd d hd')
    obtain ⟨_,_,hdiv,_,_,_,hclean⟩ := h.centers x hx
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨har,?_⟩,?_⟩
    · rw [heq]
      have := hz x hx
      have := hd d hd'
      exact roughStreet (by omega) (by omega) (hclean d hd')
    · intro hm
      rcases mem_union.mp hm with h₁|h₁
      · rcases mem_union.mp h₁ with h₂|h₂
        · have hpr := (mem_filter.mp h₂).2
          rw [face,hn] at hpr
          exact hdiv d hd' hpr
        · obtain ⟨y,hy,hy'⟩ := mem_image.mp h₂
          have := (plus y hy).1
          exact (ha x hx d hd').1 (by rw [show x+d-S v = y by omega]; exact hy)
      · obtain ⟨y,hy,hy'⟩ := mem_image.mp h₁
        have := (minus y hy).1
        exact (ha x hx d hd').2 (by rw [show x+d+S v = y by omega]; exact hy)
  have ef : E ⊆ free n P Q := by
    intro e he
    obtain ⟨⟨x,d⟩,hm,rfl⟩ := mem_image.mp he
    exact good x (mem_product.mp hm).1 d (mem_product.mp hm).2
  have eb : E ⊆ Bset n := by
    intro e he
    obtain ⟨⟨x,d⟩,hm,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hda⟩ := mem_product.mp hm
    obtain ⟨_,_,har,heq,_⟩ := hc x hx d (hd d hda)
    refine mem_filter.mpr ⟨har,?_⟩
    rw [heq]
    exact (h.centers x hx).2.2.2.2.2.2 d hda
  refine ⟨?_,?_,?_,?_,?_,?_,ef,?_,?_,streetOnly h hn eb ef⟩
  · intro x hx
    have := hz x hx
    omega
  · apply card_image_of_injOn
    intro x hx y hy he
    change face n (x+S v) = face n (y+S v) at he
    have hx' := (plus x hx).1
    have hy' := (plus y hy).1
    omega
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    refine mem_filter.mpr ⟨(plus x hx).2.2.1,?_⟩
    rw [face,hn,show H v + S v - (x+S v) = H v - x by ring]
    exact (h.centers x hx).2.2.2.1
  · intro p hp
    rcases mem_union.mp hp with hp|hp
    case inr => exact eb hp
    rcases mem_union.mp hp with hp|hp <;> obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    · refine mem_filter.mpr ⟨(plus x hx).2.2.1,?_⟩
      rw [(plus x hx).2.2.2.1]
      exact (h.centers x hx).2.2.2.2.1
    · refine mem_filter.mpr ⟨(minus x hx).2.2.1,?_⟩
      rw [(minus x hx).2.2.2.1,← sub_eq_add_neg]
      exact (h.centers x hx).2.2.2.2.2.1
  · apply disjoint_left.mpr
    intro q hq' hmem
    rcases mem_union.mp hmem with hq|he
    case inr => exact (mem_sdiff.mp (ef he)).2 (mem_union_left _ (mem_union_left _ hq'))
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    have hp := (mem_filter.mp hq').2
    rw [face,hn,show H v + S v - (x + -S v) = H v + 2*S v - x by ring] at hp
    exact (h.centers x hx).2.1 hp
  · exact disjoint_left.mpr fun _ hq he =>
      (mem_sdiff.mp (ef he)).2 (mem_union_right _ hq)
  · intro x hx d hd'
    have he := (hc x hx d (hd d hd')).1
    exact ⟨face n (x+d),mem_image.mpr ⟨(x,d),mem_product.mpr ⟨hx,hd'⟩,rfl⟩,
      by rw [he]; ring⟩
  · rintro x ⟨e,he,rfl⟩
    exact noFive (by omega) (mem_sdiff.mp (ef he)).1

end PeakGL
