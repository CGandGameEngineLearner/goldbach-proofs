import Conjectures.Bsd.ClosureExportRadcomStServices
import Conjectures.Bsd.ClosureStFinishService.PNT

/-
Band and box geometry, partitions, period existence, depth lemmas,
binary cells, localization, and prime crossing windows.
Ported from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C04/Slot/{BoxBasic,BoxPartition,DepthBasic,Window}, C07/A/{Cell,CellAnalysis}.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureStFinishService.SlotAux

open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC07
open Conjectures.Bsd.ClosureStFinishService.PNT
open Filter Topology Set

/-! ### Elementary Band and Box lemmas -/

lemma exp_logPrime (p : Nat.Primes) : Real.exp (logPrime p) = p.val := by
  rw [logPrime, Real.exp_log (by exact_mod_cast p.property.pos)]

lemma band_le_def {I J : Band} : I ≤ J ↔ J.lo ≤ I.lo ∧ I.hi ≤ J.hi := Iff.rfl

lemma band_lo_le_lo {I J : Band} (h : I ≤ J) : J.lo ≤ I.lo := h.1
lemma band_hi_le_hi {I J : Band} (h : I ≤ J) : I.hi ≤ J.hi := h.2
lemma band_ell_le_ell {I J : Band} (h : I ≤ J) : I.ell ≤ J.ell := sub_le_sub h.2 h.1
lemma band_nuHi_le_nuHi {I J : Band} (h : I ≤ J) : I.nuHi ≤ J.nuHi := Real.exp_le_exp.mpr h.2
lemma band_dNu_le_dNu {I J : Band} (h : I ≤ J) : I.dNu ≤ J.dNu :=
  sub_le_sub (band_nuHi_le_nuHi h) (Band.nuLo_le_nuLo h)

lemma band_ext {I J : Band} (hlo : I.lo = J.lo) (hhi : I.hi = J.hi) : I = J := by
  cases I; cases J; simp_all

lemma band_hi_mem_oc (I : Band) : I.hi ∈ I.oc := ⟨I.lo_lt_hi, le_rfl⟩

lemma band_oc_subset_oc {I J : Band} : I.oc ⊆ J.oc ↔ I ≤ J :=
  (Set.Ioc_subset_Ioc_iff I.lo_lt_hi).trans and_comm

lemma band_disjoint_carrier {I J : Band} : Disjoint I.carrier J.carrier ↔ I.Disj J := by
  rw [Band.carrier, Band.carrier, Set.Ioo_disjoint_Ioo, min_le_iff, le_max_iff, le_max_iff]
  simp [not_le.mpr I.lo_lt_hi, not_le.mpr J.lo_lt_hi, Band.Disj]

lemma band_disjoint_oc {I J : Band} : Disjoint I.oc J.oc ↔ I.Disj J := by
  rw [Band.oc, Band.oc, Set.Ioc_disjoint_Ioc, ← Set.Ioo_disjoint_Ioo]
  exact band_disjoint_carrier

lemma band_disj_symm {I J : Band} (h : I.Disj J) : J.Disj I := Or.symm h

lemma band_disj_oc {I J : Band} (h : I.Disj J) : Disjoint I.oc J.oc :=
  band_disjoint_oc.mpr h

lemma band_disj_mono_left {I J K : Band} (h : I.Disj J) (g : K ≤ I) : K.Disj J :=
  band_disjoint_oc.mp ((band_disj_oc h).mono_left (band_oc_subset_oc.mpr g))

lemma band_disj_mono_right {I J K : Band} (h : I.Disj J) (g : K ≤ J) : I.Disj K :=
  band_disj_symm (band_disj_mono_left (band_disj_symm h) g)

lemma band_disj_mono {I J I' J' : Band} (h : I.Disj J) (g : I' ≤ I) (g' : J' ≤ J) :
    I'.Disj J' :=
  band_disj_mono_right (band_disj_mono_left h g) g'

lemma band_not_disj {I J : Band} : ¬ I.Disj J ↔ J.lo < I.hi ∧ I.lo < J.hi := by
  rw [Band.Disj, not_or, not_le, not_le]

lemma band_not_disj_self (I : Band) : ¬ I.Disj I :=
  band_not_disj.mpr ⟨I.lo_lt_hi, I.lo_lt_hi⟩

lemma band_disj_ne {I J : Band} (h : I.Disj J) : I ≠ J := by
  rintro rfl; exact band_not_disj_self I h

lemma band_le_or_disj {I J : Band} (lo : J.lo ∉ I.carrier) (hi : J.hi ∉ I.carrier) :
    I ≤ J ∨ I.Disj J := by
  rw [Band.carrier, Set.mem_Ioo, not_and_or, not_lt, not_lt] at lo hi
  rcases lo with h1 | h1
  · rcases hi with h2 | h2
    · exact Or.inr (Or.inr h2)
    · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl h1)

lemma band_lo_translate (I : Band) (t : ℝ) : (I.translate t).lo = I.lo + t := rfl
lemma band_hi_translate (I : Band) (t : ℝ) : (I.translate t).hi = I.hi + t := rfl
lemma band_ell_translate (I : Band) (t : ℝ) : (I.translate t).ell = I.ell := by
  simp [Band.ell, Band.translate]

lemma band_translate_zero (I : Band) : I.translate 0 = I :=
  band_ext (add_zero _) (add_zero _)

lemma band_translate_translate (I : Band) (s t : ℝ) :
    (I.translate s).translate t = I.translate (s + t) :=
  band_ext (add_assoc _ _ _) (add_assoc _ _ _)

lemma band_translate_le_translate_iff {I J : Band} (t : ℝ) :
    I.translate t ≤ J.translate t ↔ I ≤ J := by
  simp [band_le_def, Band.translate]

lemma band_translate_le_translate {I J : Band} (h : I ≤ J) (t : ℝ) :
    I.translate t ≤ J.translate t :=
  (band_translate_le_translate_iff t).mpr h

lemma band_disj_translate {I J : Band} (h : I.Disj J) (t : ℝ) :
    (I.translate t).Disj (J.translate t) := by
  rcases h with h | h
  · exact Or.inl (by change I.hi + t ≤ J.lo + t; linarith)
  · exact Or.inr (by change J.hi + t ≤ I.lo + t; linarith)

lemma band_add_mem_translate_oc {I : Band} {x : ℝ} (t : ℝ) :
    x + t ∈ (I.translate t).oc ↔ x ∈ I.oc := by
  simp [Band.oc, Band.translate]

lemma band_mem_translate_oc {I : Band} {x : ℝ} (t : ℝ) :
    x ∈ (I.translate t).oc ↔ x - t ∈ I.oc := by
  rw [← band_add_mem_translate_oc (I := I) t, sub_add_cancel]

lemma band_lo_add_ell (I : Band) : I.lo + I.ell = I.hi := by simp [Band.ell]
lemma band_hi_sub_ell (I : Band) : I.hi - I.ell = I.lo := by simp [Band.ell]
lemma band_ell_lt_one (I : Band) : I.ell < 1 := I.small.trans_lt (by norm_num)

lemma band_nuHi_eq (I : Band) : I.nuHi = I.nuLo * Real.exp I.ell := by
  rw [Band.nuLo, ← Real.exp_add, band_lo_add_ell]; rfl

lemma band_nuLo_eq (I : Band) : I.nuLo = I.nuHi * Real.exp (-I.ell) := by
  rw [Band.nuHi, ← Real.exp_add, ← sub_eq_add_neg, band_hi_sub_ell]; rfl

lemma band_dNu_eq (I : Band) : I.dNu = I.nuLo * (Real.exp I.ell - 1) := by
  rw [mul_sub, mul_one, ← band_nuHi_eq, Band.dNu]

lemma band_nuLo_mul_ell_lt_dNu (I : Band) : I.nuLo * I.ell < I.dNu := by
  rw [band_dNu_eq, mul_lt_mul_iff_right₀ I.nuLo_pos, lt_sub_iff_add_lt]
  exact Real.add_one_lt_exp I.ell_pos.ne'

lemma band_dNu_lt_nuHi_mul_ell (I : Band) : I.dNu < I.nuHi * I.ell := by
  rw [Band.dNu, band_nuLo_eq, ← mul_one_sub, mul_lt_mul_iff_right₀ I.nuHi_pos]
  linarith only [Real.add_one_lt_exp (neg_ne_zero.mpr I.ell_pos.ne')]

lemma band_nuHi_lt_two_mul_nuLo (I : Band) : I.nuHi < 2 * I.nuLo := by
  rw [band_nuHi_eq, mul_comm 2, mul_lt_mul_iff_right₀ I.nuLo_pos]
  exact Band.exp_lt_two I.small

lemma band_nuHi_lt (I : Band) : I.nuHi < I.nuLo * (1 + 2 * I.ell) := by
  have h : I.dNu < 2 * I.nuLo * I.ell :=
    (band_dNu_lt_nuHi_mul_ell I).trans
      (mul_lt_mul_of_pos_right (band_nuHi_lt_two_mul_nuLo I) I.ell_pos)
  rw [Band.dNu] at h
  linarith only [h]

lemma band_nuHi_translate (I : Band) (t : ℝ) :
    (I.translate t).nuHi = I.nuHi * Real.exp t := Real.exp_add _ _

lemma band_ell_ofEll (x e : ℝ) (he : 0 < e) (hes : e ≤ 0.54) :
    (Band.ofEll x e he hes).ell = e := by simp [Band.ell, Band.ofEll]

lemma band_h_box (I : Band) (t : ℝ) : (I.box t).h = max t 0 := rfl
lemma band_box_eq (I : Band) (t : ℝ) : (I.box t).band = I := rfl
lemma band_h_box_of_nonneg (I : Band) {t : ℝ} (ht : 0 ≤ t) : (I.box t).h = t := max_eq_left ht

lemma box_ext {A B : Box} (hb : A.band = B.band) (hh : A.h = B.h) : A = B := by
  cases A; cases B; simp_all

lemma box_le_def {A B : Box} : A ≤ B ↔ A.band ≤ B.band ∧ A.h ≤ B.h := Iff.rfl

lemma box_box_h (B : Box) : B.band.box B.h = B := box_ext rfl (max_eq_left B.h_nonneg)

lemma box_withBand_le (B : Box) {I : Band} (h : I ≤ B.band) : B.withBand I ≤ B := ⟨h, le_rfl⟩

lemma box_translate_le_translate {A B : Box} (h : A ≤ B) (t : ℝ) :
    A.translate t ≤ B.translate t :=
  ⟨band_translate_le_translate h.1 t, h.2⟩

lemma box_translate_translate (A : Box) (s t : ℝ) :
    (A.translate s).translate t = A.translate (s + t) :=
  box_ext (band_translate_translate A.band s t) rfl

lemma box_translate_zero (A : Box) : A.translate 0 = A :=
  box_ext (band_translate_zero A.band) rfl

lemma box_le_box {I J : Band} {t u : ℝ} (h : I ≤ J) (g : t ≤ u) :
    I.box t ≤ J.box u := ⟨h, max_le_max g le_rfl⟩

lemma box_band_box_le {B : Box} {t : ℝ} (g : t ≤ B.h) : B.band.box t ≤ B :=
  ⟨le_rfl, max_le g B.h_nonneg⟩

lemma box_mass_nonneg (B : Box) : 0 ≤ B.mass := mul_nonneg B.h_nonneg B.ell_pos.le
lemma box_vol_nonneg (B : Box) : 0 ≤ B.vol := mul_nonneg B.h_nonneg B.dNu_pos.le

lemma box_mass_pos {B : Box} : 0 < B.mass ↔ 0 < B.h :=
  mul_pos_iff_of_pos_right B.ell_pos

lemma box_vol_le_two_mul (B : Box) : B.vol ≤ 2 * B.nuLo * B.mass := by
  have h1 : B.dNu ≤ 2 * B.nuLo * B.ell := by
    have := (band_dNu_lt_nuHi_mul_ell B.band).trans
      (mul_lt_mul_of_pos_right (band_nuHi_lt_two_mul_nuLo B.band) B.ell_pos)
    exact this.le
  calc B.vol = B.h * B.dNu := rfl
    _ ≤ B.h * (2 * B.nuLo * B.ell) := mul_le_mul_of_nonneg_left h1 B.h_nonneg
    _ = 2 * B.nuLo * B.mass := by unfold Box.mass; ring

/-! ### Band Partitions and Subdivisions -/

section Partitions
variable {a b c : ℝ} {ι κ : Type*} {f : ι → Band} {g : κ → Band} {I : Band}

lemma part_mem_iff (p : Band.Partition a b f) {x : ℝ} :
    x ∈ Ioc a b ↔ ∃ i, x ∈ (f i).oc := by
  rw [← p.union_oc, mem_iUnion]

lemma part_cover (p : Band.Partition a b f) {x : ℝ} (h : x ∈ Ioc a b) :
    ∃ i, x ∈ (f i).oc := (part_mem_iff p).mp h

lemma part_subset (p : Band.Partition a b f) (i : ι) : (f i).oc ⊆ Ioc a b :=
  fun _ h => (part_mem_iff p).mpr ⟨i, h⟩

lemma part_nonempty (p : Band.Partition a b f) (hab : a < b) : Nonempty ι :=
  let ⟨i, _⟩ := part_cover p (x := b) ⟨hab, le_rfl⟩
  ⟨i⟩

lemma part_lo_ge (p : Band.Partition a b f) (i : ι) : a ≤ (f i).lo :=
  ((Ioc_subset_Ioc_iff (f i).lo_lt_hi).mp (part_subset p i)).2

lemma part_hi_le (p : Band.Partition a b f) (i : ι) : (f i).hi ≤ b :=
  (part_subset p i (band_hi_mem_oc (f i))).2

lemma part_translate (p : Band.Partition a b f) (t : ℝ) :
    Band.Partition (a + t) (b + t) (fun i => (f i).translate t) := by
  refine ⟨fun _ _ h => band_disj_translate (p.disj h) t, ?_⟩
  ext x
  simp only [mem_iUnion, band_mem_translate_oc, ← part_mem_iff p,
    mem_Ioc, lt_sub_iff_add_lt, sub_le_iff_le_add]

lemma part_append (p : Band.Partition a b f) (q : Band.Partition b c g)
    (hab : a ≤ b) (hbc : b ≤ c) :
    Band.Partition a c (Sum.elim f g) := by
  have d (i : ι) (j : κ) : (f i).Disj (g j) := Or.inl ((part_hi_le p i).trans (part_lo_ge q j))
  refine ⟨?_, ?_⟩
  · rintro (i | i) (j | j) h
    · exact p.disj (ne_of_apply_ne _ h)
    · exact d i j
    · exact band_disj_symm (d j i)
    · exact q.disj (ne_of_apply_ne _ h)
  · rw [iUnion_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, p.union_oc, q.union_oc]
    exact Ioc_union_Ioc_eq_Ioc hab hbc

lemma partition_empty [IsEmpty ι] (hab : b ≤ a) : Band.Partition a b f :=
  ⟨fun i => isEmptyElim i, by simp [hab]⟩

lemma subdivision_unique (I : Band) (ι : Type*) [Unique ι] :
    I.Subdivision (fun _ : ι => I) :=
  ⟨fun _ _ h => (h (Subsingleton.elim ..)).elim, by rw [iUnion_const]; rfl⟩

lemma subdiv_le (p : I.Subdivision f) (i : ι) : f i ≤ I :=
  ⟨part_lo_ge p i, part_hi_le p i⟩

lemma part_lo_notMem (p : Band.Partition a b f) (i j : ι) :
    (f i).lo ∉ (f j).carrier := by
  rw [Band.carrier, mem_Ioo]
  rcases eq_or_ne i j with rfl | h
  · simp
  · have hi := (f i).lo_lt_hi
    rcases p.disj h with h' | h' <;> rintro ⟨h1, h2⟩ <;> linarith

lemma part_endpoint_sum [Fintype ι] (p : Band.Partition a b f) {G : Type*} [AddCommMonoid G]
    (hab : a ≤ b) (u : ℝ → G) :
    u a + ∑ i, u (f i).hi = u b + ∑ i, u (f i).lo := by
  let r (j : Option ι) := j.elim a (fun i => (f i).hi)
  let l (j : Option ι) := j.elim b (fun i => (f i).lo)
  have ll (i : ι) : (f i).lo < b := (f i).lo_lt_hi.trans_le (part_hi_le p i)
  have il : Function.Injective l := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact ((ll j).ne h.symm).elim
    · exact ((ll i).ne h).elim
    · congr 1
      by_contra n
      change (f i).lo = (f j).lo at h
      exact (band_not_disj.mpr ⟨h ▸ (f i).lo_lt_hi, h.symm ▸ (f j).lo_lt_hi⟩) (p.disj n)
  have lr (j : Option ι) : ∃ k, r k = l j := by
    have lh : l j ∈ Icc a b := by
      cases j with
      | none => exact ⟨hab, le_rfl⟩
      | some i => exact ⟨part_lo_ge p i, (ll i).le⟩
    rcases lh.1.eq_or_lt with e | e
    · exact ⟨none, e⟩
    obtain ⟨k, g⟩ := part_cover p ⟨e, lh.2⟩
    refine ⟨some k, le_antisymm ?_ g.2⟩
    cases j with
    | none => exact part_hi_le p k
    | some i => exact le_of_not_gt fun lt => part_lo_notMem p i k ⟨g.1, lt⟩
  choose e he using lr
  have bij : Function.Bijective e :=
    Finite.injective_iff_bijective.mp (fun i j h => il (by rw [← he, ← he, h]))
  have h := bij.sum_comp (fun i => u (r i))
  simp only [he, Fintype.sum_option] at h
  exact h.symm

lemma part_sum_diff [Fintype ι] (p : Band.Partition a b f) {G : Type*} [AddCommGroup G]
    (hab : a ≤ b) (u : ℝ → G) :
    ∑ i, (u (f i).hi - u (f i).lo) = u b - u a := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, add_comm _ (u a)]
  exact part_endpoint_sum p hab u

lemma part_sum_ell [Fintype ι] (p : Band.Partition a b f) (hab : a ≤ b) :
    ∑ i, (f i).ell = b - a := part_sum_diff p hab id

lemma part_sum_dNu [Fintype ι] (p : Band.Partition a b f) (hab : a ≤ b) :
    ∑ i, (f i).dNu = Real.exp b - Real.exp a := part_sum_diff p hab Real.exp

lemma subdiv_sum_ell [Fintype ι] (p : I.Subdivision f) : ∑ i, (f i).ell = I.ell :=
  part_sum_ell p I.lo_lt_hi.le

lemma subdiv_sum_dNu [Fintype ι] (p : I.Subdivision f) : ∑ i, (f i).dNu = I.dNu :=
  part_sum_dNu p I.lo_lt_hi.le

lemma partition_chain {n : ℕ} (x : ℕ → ℝ) (hx : Monotone x) {f : Fin n → Band}
    (lo : ∀ i, (f i).lo = x i) (hi : ∀ i, (f i).hi = x (i.val + 1)) :
    Band.Partition (x 0) (x n) f := by
  constructor
  · intro i j h
    rw [Band.Disj, lo, lo, hi, hi]
    rcases lt_or_gt_of_ne h with h | h
    · exact Or.inl (hx h)
    · exact Or.inr (hx h)
  · refine Subset.antisymm (iUnion_subset fun i => ?_) ?_
    · rw [Band.oc, lo, hi]
      exact Ioc_subset_Ioc (hx (Nat.zero_le _)) (hx i.isLt)
    · refine (Ioc_subset_biUnion_Ioc n x).trans (iUnion₂_subset fun i hi' => ?_)
      let j : Fin n := ⟨i, Finset.mem_range.mp hi'⟩
      refine Subset.trans ?_ (subset_iUnion _ j)
      rw [Band.oc, lo, hi]

lemma partition_uniform (a : ℝ) (n : ℕ) {δ : ℝ} (d : 0 < δ) (s : δ ≤ 0.54) :
    Band.Partition a (a + n * δ) (fun i : Fin n => Band.ofEll (a + i.val * δ) δ d s) := by
  have mono : Monotone (fun i : ℕ => a + i * δ) := by
    intro i j h; dsimp; gcongr
  simpa using partition_chain (fun i : ℕ => a + i * δ) mono
    (f := fun i : Fin n => Band.ofEll (a + i.val * δ) δ d s)
    (fun _ => rfl) (fun _ => by simp [add_mul, add_assoc])

lemma exists_partition_uniform {δ : ℝ} (hab : δ ≤ b - a) (d : 0 < δ) (s : δ ≤ 0.54) :
    ∃ (n : ℕ) (f : Fin n → Band) (e : ℝ), Band.Partition a b f ∧
      δ / 2 < e ∧ e ≤ δ ∧ ∀ i, (f i).ell = e := by
  let n := ⌈(b - a) / δ⌉₊
  have hd : 0 < (b - a) / δ := div_pos (d.trans_le hab) d
  have hn : (0 : ℝ) < n := hd.trans_le (Nat.le_ceil _)
  let e := (b - a) / n
  have elo : δ / 2 < e := by
    have h : (n : ℝ) - 1 < (b - a) / δ := sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hd.le)
    rw [lt_div_iff₀ d] at h
    exact (lt_div_iff₀ hn).mpr (by linarith only [hab, h])
  have ehi : e ≤ δ :=
    (div_le_iff₀' hn).mpr ((div_le_iff₀ d).mp (Nat.le_ceil _))
  have eq : a + n * e = b := by
    rw [← eq_sub_iff_add_eq']
    exact mul_div_cancel₀ _ hn.ne'
  have p := partition_uniform a n ((half_pos d).trans elo) (ehi.trans s)
  rw [eq] at p
  exact ⟨n, _, e, p, elo, ehi, fun _ => band_ell_ofEll ..⟩

lemma exists_partition_fine (a b : ℝ) {δ : ℝ} (d : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Band), Band.Partition a b f ∧ ∀ i, (f i).ell ≤ δ := by
  rcases le_or_gt b a with h | h
  · exact ⟨Empty, inferInstance, Empty.elim, partition_empty h, fun i => i.elim⟩
  obtain ⟨n, f, _, p, _, ehi, fe⟩ :=
    exists_partition_uniform (a := a) (b := b)
      (δ := min (min δ 0.54) (b - a)) (min_le_right ..)
      (lt_min (lt_min d (by norm_num)) (sub_pos.mpr h))
      (min_le_of_left_le (min_le_right ..))
  exact ⟨_, inferInstance, f, p, fun i =>
    (fe i).trans_le (ehi.trans (min_le_of_left_le (min_le_left ..)))⟩

lemma exists_partition_cuts (a b : ℝ) {δ : ℝ} (d : 0 < δ) {s : Set ℝ} (hs : s.Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Band), Band.Partition a b f ∧
      (∀ i, (f i).ell ≤ δ) ∧ ∀ x ∈ s, ∀ i, x ∉ (f i).carrier := by
  induction s, hs using Set.Finite.induction_on generalizing a b with
  | empty =>
    obtain ⟨_, inst, _, p, m⟩ := exists_partition_fine a b d
    exact ⟨_, inst, _, p, m, fun _ h => h.elim⟩
  | @insert x s _ _ ih =>
    by_cases h : a < x ∧ x < b
    · obtain ⟨ι, ii, f, p, m, o⟩ := ih a x
      obtain ⟨κ, ik, g, q, n, o'⟩ := ih x b
      refine ⟨ι ⊕ κ, inferInstance, _, part_append p q h.1.le h.2.le, ?_, ?_⟩
      · rintro (i | i)
        · exact m i
        · exact n i
      · rintro y (rfl | hs) (i | i)
        · exact fun g => (part_hi_le p i).not_gt g.2
        · exact fun g => (part_lo_ge q i).not_gt g.1
        · exact o y hs i
        · exact o' y hs i
    · obtain ⟨_, inst, _, p, m, o⟩ := ih a b
      refine ⟨_, inst, _, p, m, ?_⟩
      rintro y (rfl | hs) i
      · exact fun g => h ⟨(part_lo_ge p i).trans_lt g.1, g.2.trans_le (part_hi_le p i)⟩
      · exact o y hs i

lemma exists_partition_compatible (a b : ℝ) {δ : ℝ} (d : 0 < δ) {s : Set Band} (hs : s.Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Band), Band.Partition a b f ∧
      (∀ i, (f i).ell ≤ δ) ∧ ∀ J ∈ s, ∀ i, f i ≤ J ∨ (f i).Disj J := by
  obtain ⟨_, inst, _, p, m, o⟩ :=
    exists_partition_cuts a b d ((hs.image Band.lo).union (hs.image Band.hi))
  exact ⟨_, inst, _, p, m, fun J h i =>
    band_le_or_disj (o _ (Or.inl ⟨_, h, rfl⟩) i) (o _ (Or.inr ⟨_, h, rfl⟩) i)⟩

lemma part_extend_fine [Finite ι] (disj : Pairwise fun i j => (f i).Disj (f j))
    (lo : ∀ i, a ≤ (f i).lo) (hi : ∀ i, (f i).hi ≤ b) {δ : ℝ} (d : 0 < δ) :
    ∃ (κ : Type) (_ : Fintype κ) (g : κ → Band),
      Band.Partition a b (Sum.elim f g) ∧ ∀ j, (g j).ell ≤ δ := by
  classical
  obtain ⟨τ, t, h, r, m, c⟩ := exists_partition_compatible a b d (Set.finite_range f)
  let s k := ∀ i, (h k).Disj (f i)
  refine ⟨Subtype s, inferInstance, fun k => h k, ⟨?_, ?_⟩, fun k => m k⟩
  · rintro (i | i) (j | j) ne
    · exact disj (ne_of_apply_ne _ ne)
    · exact band_disj_symm (j.property i)
    · exact i.property j
    · exact r.disj (Subtype.val_injective.ne (ne_of_apply_ne _ ne))
  · refine Subset.antisymm (iUnion_subset ?_) ?_
    · rintro (i | i)
      · exact Ioc_subset_Ioc (lo i) (hi i)
      · exact part_subset r i
    · intro x hx
      obtain ⟨k, hk⟩ := part_cover r hx
      rw [mem_iUnion]
      by_cases sk : s k
      · exact ⟨Sum.inr ⟨k, sk⟩, hk⟩
      · obtain ⟨i, nd⟩ := not_forall.mp sk
        exact ⟨Sum.inl i, band_oc_subset_oc.mpr ((c (f i) ⟨_, rfl⟩ k).resolve_right nd) hk⟩

lemma part_extend [Finite ι] (disj : Pairwise fun i j => (f i).Disj (f j))
    (lo : ∀ i, a ≤ (f i).lo) (hi : ∀ i, (f i).hi ≤ b) :
    ∃ (κ : Type) (_ : Fintype κ) (g : κ → Band), Band.Partition a b (Sum.elim f g) :=
  let ⟨_, inst, _, p, _⟩ := part_extend_fine disj lo hi zero_lt_one
  ⟨_, inst, _, p⟩

lemma exists_partition_mem (lo : a ≤ I.lo) (hi : I.hi ≤ b) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Band), Band.Partition a b f ∧ ∃ i, f i = I :=
  let ⟨_, _inst, _, p⟩ := part_extend (subdivision_unique I Unit).disj (fun _ => lo) (fun _ => hi)
  ⟨Unit ⊕ _, inferInstance, _, p, Sum.inl (), rfl⟩

lemma exists_subdivision_mem {J : Band} (h : J ≤ I) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → Band), I.Subdivision f ∧ ∃ i, f i = J :=
  exists_partition_mem h.1 h.2

lemma band_le_of_subdivision (I : Band) (C : ℝ) {x y : ℝ}
    (h : ∀ {κ : Type} [Fintype κ] (g : κ → Band), I.Subdivision g →
      x - y ≤ C * ∑ i, (g i).dNu * (g i).ell) : x ≤ y := by
  let c := max C 1
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  refine sub_nonpos.mp (le_of_forall_pos_le_add ?_)
  intro ε hε
  obtain ⟨κ, ik, g, p, m⟩ := exists_partition_fine I.lo I.hi (δ := ε / (c * I.dNu))
    (div_pos hε (mul_pos hc I.dNu_pos))
  rw [zero_add]
  calc x - y ≤ C * ∑ i, (g i).dNu * (g i).ell := h g p
    _ ≤ c * ∑ i, (g i).dNu * (ε / (c * I.dNu)) := by
      refine mul_le_mul (le_max_left ..)
        (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (m i) (g i).dNu_pos.le)
        (Finset.sum_nonneg fun i _ => mul_nonneg (g i).dNu_pos.le (g i).ell_pos.le) hc.le
    _ = ε := by
      rw [← Finset.sum_mul, subdiv_sum_dNu p, ← mul_assoc,
        mul_div_cancel₀ _ (mul_pos hc I.dNu_pos).ne']

lemma band_le_mul_dNu {C x : ℝ} (hc : 0 ≤ C)
    (h : ∀ {κ : Type} [Fintype κ] (g : κ → Band), I.Subdivision g →
      x ≤ C * ∑ i, (g i).nuHi * (g i).ell) : x ≤ C * I.dNu := by
  refine band_le_of_subdivision I C ?_
  intro κ ik g p
  refine (sub_le_sub (h g p) le_rfl).trans ?_
  rw [← mul_sub, ← subdiv_sum_dNu p, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hc
  simpa [Band.dNu, sub_mul] using (sub_le_sub_left (band_nuLo_mul_ell_lt_dNu (g i)).le
    ((g i).nuHi * (g i).ell))

lemma band_mul_dNu_le {C x : ℝ} (hc : 0 ≤ C)
    (h : ∀ {κ : Type} [Fintype κ] (g : κ → Band), I.Subdivision g →
      C * ∑ i, (g i).nuLo * (g i).ell ≤ x) : C * I.dNu ≤ x := by
  refine band_le_of_subdivision I C ?_
  intro κ ik g p
  refine (sub_le_sub le_rfl (h g p)).trans ?_
  rw [← mul_sub, ← subdiv_sum_dNu p, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hc
  simpa [Band.dNu, sub_mul] using (sub_le_sub_right (band_dNu_lt_nuHi_mul_ell (g i)).le
    ((g i).nuLo * (g i).ell))

end Partitions

/-! ### Depth, Split, Period, Cross helpers -/

lemma box_cross_of_le {B A : Box} {p : Nat.Primes} {d : ℝ} (h : A ≤ B) :
    Box.Cross p d B A :=
  ⟨0, by simpa [box_translate_zero] using h, fun h' => absurd rfl h'⟩

lemma box_cross_thick {B A : Box} {p : Nat.Primes} {d : ℝ} (h : Box.Cross p d B A) :
    A.h ≤ B.h := by
  obtain ⟨_, h, _⟩ := h; exact h.2

lemma box_cross_mono {B A : Box} {p : Nat.Primes} {d d' : ℝ}
    (h : Box.Cross p d B A) (hd : d' ≤ d) : Box.Cross p d' B A := by
  obtain ⟨n, h, k⟩ := h
  exact ⟨n, h, fun hn => hd.trans (k hn)⟩

lemma box_cross_right {B A C : Box} {p : Nat.Primes} {d : ℝ}
    (h : Box.Cross p d B A) (h' : C ≤ A) : Box.Cross p d B C := by
  have lp := SeedC04.logPrime_pos p
  have sub_nn : 0 ≤ B.h - A.h := sub_nonneg.mpr (box_cross_thick h)
  obtain ⟨n, hle, hd⟩ := h
  refine ⟨n, (box_translate_le_translate h' _).trans hle, fun hn => (hd hn).trans ?_⟩
  have h1 : A.nuLo ≤ C.nuLo := Band.nuLo_le_nuLo h'.1
  have h2 : (A.band.translate (n * logPrime p)).nuLo ≤
      (C.band.translate (n * logPrime p)).nuLo :=
    Band.nuLo_le_nuLo (band_translate_le_translate h'.1 _)
  have h3 : B.h - A.h ≤ B.h - C.h := sub_le_sub_left h'.2 B.h
  exact mul_le_mul (mul_le_mul_of_nonneg_left (min_le_min h1 h2) lp.le) h3
    sub_nn (mul_nonneg lp.le (le_min C.nuLo_pos.le (C.band.translate _).nuLo_pos.le))

lemma box_split_le {B : Box} {ι : Type*} {X : ι → Box} (h : B.Split X) (i : ι) :
    X i ≤ B := ⟨subdiv_le h.part i, (h.thick i).le⟩

lemma box_split_sum_mass {B : Box} {ι : Type*} [Fintype ι] {X : ι → Box} (h : B.Split X) :
    ∑ i, (X i).mass = B.mass := by
  simp only [Box.mass, h.thick, ← Finset.mul_sum, subdiv_sum_ell h.part]

lemma box_split_withBand (B : Box) {ι : Type*} {f : ι → Band} (q : B.band.Subdivision f) :
    B.Split (fun i => B.withBand (f i)) :=
  ⟨q, fun _ => rfl⟩

lemma box_period_box {p : Nat.Primes} {x t : ℝ} {ι : Type*} {f : ι → Band}
    (q : Band.Partition x (x + logPrime p) f) (ht : 0 ≤ t) :
    Box.Period p t (fun i => (f i).box t) :=
  ⟨⟨_, q⟩, fun _ => max_eq_left ht⟩

lemma box_exists_period_start (B : Box) (p : Nat.Primes) :
    ∃ (ι : Type) (_ : Fintype ι) (X : ι → Box), Box.Period p B.h X ∧
      (∃ i, X i = B) ∧ ∀ i, B.lo ≤ (X i).lo := by
  have h := B.ell_lt_logPrime p
  obtain ⟨ι, inst, f, q, i, e⟩ := exists_partition_mem (I := B.band) (a := B.lo)
    (b := B.lo + logPrime p) le_rfl (by dsimp [Band.ell] at h; linarith)
  exact ⟨ι, inst, fun j => (f j).box B.h, box_period_box q B.h_nonneg,
    ⟨i, box_ext e (max_eq_left B.h_nonneg)⟩, fun j => part_lo_ge q j⟩

lemma box_exists_period_mem (B : Box) (p : Nat.Primes) :
    ∃ (ι : Type) (_ : Fintype ι) (X : ι → Box), Box.Period p B.h X ∧ ∃ i, X i = B :=
  let ⟨ι, inst, X, q, i, _⟩ := box_exists_period_start B p
  ⟨ι, inst, X, q, i⟩

/-! ### Binary band splits and Band.patch -/

def bandCC (I : Band) : Set ℝ := Icc I.lo I.hi

lemma band_mem_cc {I : Band} {t : ℝ} : t ∈ bandCC I ↔ I.lo ≤ t ∧ t ≤ I.hi := Iff.rfl
lemma band_lo_mem_cc (I : Band) : I.lo ∈ bandCC I := ⟨le_rfl, I.lo_lt_hi.le⟩
lemma band_hi_mem_cc (I : Band) : I.hi ∈ bandCC I := ⟨I.lo_lt_hi.le, le_rfl⟩

structure BandBin (I L R : Band) : Prop where
  lo : L.lo = I.lo
  hi : R.hi = I.hi
  mid : L.hi = R.lo

lemma BandBin.left {I L R : Band} (s : BandBin I L R) : L ≤ I :=
  ⟨s.lo.ge, s.mid.le.trans (R.lo_lt_hi.le.trans s.hi.le)⟩

lemma BandBin.right {I L R : Band} (s : BandBin I L R) : R ≤ I :=
  ⟨s.lo.ge.trans (L.lo_lt_hi.le.trans s.mid.le), s.hi.le⟩

lemma BandBin.disj {I L R : Band} (s : BandBin I L R) : L.Disj R := Or.inl s.mid.le

lemma BandBin.subdivision {I L R : Band} (s : BandBin I L R) :
    I.Subdivision (fun i : Bool => cond i R L) where
  disj := by
    rintro (_ | _) (_ | _) h
    · contradiction
    · exact s.disj
    · exact band_disj_symm s.disj
    · contradiction
  union_oc := by
    have : (⋃ i : Bool, (cond i R L).oc) = L.oc ∪ R.oc :=
      Set.ext fun _ => mem_iUnion.trans Bool.exists_bool
    rw [this]
    unfold Band.oc
    rw [← s.lo, ← s.hi, s.mid,
      Ioc_union_Ioc_eq_Ioc ((le_of_lt L.lo_lt_hi).trans s.mid.le) R.lo_lt_hi.le]

structure BoxBin (B L R : Box) : Prop where
  band : BandBin B.band L.band R.band
  h_left : L.h = B.h
  h_right : R.h = B.h

lemma BoxBin.left {B L R : Box} (s : BoxBin B L R) : L ≤ B := ⟨s.band.left, s.h_left.le⟩
lemma BoxBin.right {B L R : Box} (s : BoxBin B L R) : R ≤ B := ⟨s.band.right, s.h_right.le⟩

lemma BoxBin.mass {B L R : Box} (s : BoxBin B L R) : B.mass = L.mass + R.mass := by
  unfold Box.mass Band.ell
  rw [s.h_left, s.h_right, s.band.lo, s.band.hi, s.band.mid]
  ring

lemma BoxBin.split {B L R : Box} (s : BoxBin B L R) :
    B.Split (fun i : Bool => cond i R L) where
  part := by
    convert s.band.subdivision using 1
    funext i; cases i <;> rfl
  thick := by
    rintro (_ | _)
    · exact s.h_left
    · exact s.h_right

private lemma real_patch {a b : ℝ} (hab : a ≤ b) {P : ℝ → ℝ → Prop}
    (split : ∀ ⦃x y z⦄, a ≤ x → x < y → y < z → z ≤ b → P x y → P y z → P x z)
    (small : ∀ t ∈ Icc a b, ∃ s ∈ 𝓝 t, ∀ ⦃x y⦄, a ≤ x → x ≤ t → t ≤ y → y ≤ b →
      Icc x y ⊆ s → P x y) :
    P a b := by
  let good := {x ∈ Icc a b | P a x}
  have ha : a ∈ good := by
    obtain ⟨s, hs, p⟩ := small a ⟨le_rfl, hab⟩
    exact ⟨⟨le_rfl, hab⟩, p le_rfl le_rfl le_rfl hab (by simpa using mem_of_mem_nhds hs)⟩
  let t := sSup good
  have lub : IsLUB good t := isLUB_csSup ⟨a, ha⟩ ⟨b, fun _ hx => hx.1.2⟩
  have ta := lub.1 ha
  have tb : t ≤ b := lub.2 fun _ hx => hx.1.2
  obtain ⟨s, hs, p⟩ := small t ⟨ta, tb⟩
  obtain ⟨l, r, ⟨hl, hr⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨x, hx, lx, xt⟩ := lub.exists_between hl
  have near {y} (ty : t ≤ y) (yr : y < r) (yb : y ≤ b) : y ∈ good := by
    refine ⟨⟨ta.trans ty, yb⟩, ?_⟩
    rcases (xt.trans ty).eq_or_lt with rfl | xy
    · exact hx.2
    have step := p hx.1.1 xt ty yb ((Icc_subset_Ioo lx yr).trans sub)
    rcases hx.1.1.eq_or_lt with eq | ax
    · simpa [← eq] using step
    exact split le_rfl ax xy yb hx.2 step
  rcases tb.eq_or_lt with eq | lt
  · exact (near tb (eq ▸ hr) le_rfl).2
  obtain ⟨y, ty, ym⟩ := exists_between (lt_min hr lt)
  exact absurd (lub.1 (near ty.le (lt_min_iff.mp ym).1 (lt_min_iff.mp ym).2.le)) (not_le.mpr ty)

lemma band_patch {I : Band} {P : Band → Prop}
    (split : ∀ ⦃J L R : Band⦄, J ≤ I → BandBin J L R → P L → P R → P J)
    (small : ∀ t ∈ bandCC I, ∃ s ∈ 𝓝 t, ∀ ⦃J : Band⦄, J ≤ I → t ∈ bandCC J → bandCC J ⊆ s → P J) :
    P I := by
  suffices h : ∀ J : Band, J.lo = I.lo → J.hi = I.hi → P J by exact h I rfl rfl
  apply real_patch I.lo_lt_hi.le (P := fun x y => ∀ J : Band, J.lo = x → J.hi = y → P J)
  · rintro x y z hx xy yz hz hL hR J rfl rfl
    let L : Band := ⟨J.lo, y, xy, (sub_le_sub yz.le le_rfl).trans J.small⟩
    let R : Band := ⟨y, J.hi, yz, (sub_le_sub le_rfl xy.le).trans J.small⟩
    exact @split J L R ⟨hx, hz⟩ ⟨rfl, rfl, rfl⟩ (hL L rfl rfl) (hR R rfl rfl)
  · intro t ht
    obtain ⟨s, hs, p⟩ := small t ht
    refine ⟨s, hs, ?_⟩
    rintro x y hx xt ty hy h J rfl rfl
    exact p ⟨hx, hy⟩ ⟨xt, ty⟩ h

/-! ### Prime crossing windows -/

def boxWindow (B A : Box) : Finset Nat.Primes :=
  logWindow (A.hi - B.hi) (Icc 0 (B.ell - A.ell))

def boxWindowDepth (B A : Box) (p : Nat.Primes) : ℝ :=
  A.nuLo * pWeight p * (B.h - A.h)

lemma mem_boxWindow {B A : Box} {p : Nat.Primes} :
    p ∈ boxWindow B A ↔ A.band.translate (-logPrime p) ≤ B.band := by
  rw [boxWindow, mem_logWindow bddAbove_Icc, mem_Icc, band_le_def]
  simp only [Band.ell, band_lo_translate, band_hi_translate]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

lemma boxWindowDepth_nonneg {B A : Box} (h : A.h ≤ B.h) (p : Nat.Primes) :
    0 ≤ boxWindowDepth B A p :=
  mul_nonneg (mul_nonneg A.nuLo_pos.le (pWeight_pos p).le) (sub_nonneg.mpr h)

lemma boxWindowDepth_eq (B A : Box) (p : Nat.Primes) :
    boxWindowDepth B A p =
      logPrime p * (A.band.translate (-logPrime p)).nuLo * (B.h - A.h) := by
  rw [boxWindowDepth, pWeight, Band.nuLo_translate, Real.exp_neg, exp_logPrime]
  ring

lemma cross_boxWindow {B A : Box} (h : A.h ≤ B.h) {p : Nat.Primes} (hp : p ∈ boxWindow B A) :
    Box.Cross p (boxWindowDepth B A p) B A := by
  refine ⟨-1, ?_⟩
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  refine ⟨⟨mem_boxWindow.mp hp, h⟩, fun _ => ?_⟩
  have hv : (A.band.translate (-logPrime p)).nuLo ≤ A.nuLo :=
    Real.exp_le_exp.mpr (by simp [(SeedC04.logPrime_pos p).le])
  rw [min_eq_right hv, boxWindowDepth_eq]

end Conjectures.Bsd.ClosureStFinishService.SlotAux
