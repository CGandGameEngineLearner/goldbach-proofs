import Conjectures.Bsd.ClosureC07KernelTheory.CohSat
import Conjectures.Bsd.ClosureC07KernelTheory.Engine
import Conjectures.Bsd.ClosureC07KernelTheory.PNT

/-!
Box/band geometry, local isomorphisms/epimorphisms, sharp isogenies,
crossings, period consequences, and `WeakRF.maxEval` for
`Conjectures.Bsd.ClosureC07KernelTheory`.

Ported from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0):
- `C04/Slot/{BoxBasic,BoxPartition,DepthBasic,Window,Rank,Tail,Local,Period,PeriodGeneric,Joint,Cross,Sharp,SharpCut,SharpLoss,Cost,Pay,MaxRank}.lean`
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC07KernelAux

open Filter Topology Set Real
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Table
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC07
open Conjectures.Bsd.RadcomProviders1
open Conjectures.Bsd.ClosureC07KernelAux.PNT

/-! ### Band & Box inequalities and period partitions -/

section BoxGeom

lemma exp_lt_two {e : ℝ} (h : e ≤ 0.54) : Real.exp e < 2 :=
  (Real.exp_le_exp.mpr h).trans_lt <|
    (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans_lt (by norm_num)

lemma band_lo_add_ell (I : Band) : I.lo + I.ell = I.hi := by simp [Band.ell]
lemma band_hi_sub_ell (I : Band) : I.hi - I.ell = I.lo := by simp [Band.ell]
lemma band_ell_lt_one (I : Band) : I.ell < 1 := I.ell_le.trans_lt (by norm_num)

lemma band_nuHi_eq (I : Band) : I.nuHi = I.nuLo * Real.exp I.ell := by
  rw [Band.nuLo, ← Real.exp_add, band_lo_add_ell]; rfl

lemma band_nuLo_eq (I : Band) : I.nuLo = I.nuHi * Real.exp (-I.ell) := by
  rw [Band.nuHi, ← Real.exp_add, ← sub_eq_add_neg, band_hi_sub_ell]; rfl

lemma band_dNu_lt_nuHi_mul_ell (I : Band) : I.dNu < I.nuHi * I.ell := by
  rw [Band.dNu, band_nuLo_eq, ← mul_one_sub, mul_lt_mul_iff_right₀ I.nuHi_pos]
  linarith only [Real.add_one_lt_exp (neg_ne_zero.mpr I.ell_pos.ne')]

lemma band_nuHi_lt_two_mul_nuLo (I : Band) : I.nuHi < 2 * I.nuLo := by
  rw [band_nuHi_eq, mul_comm 2, mul_lt_mul_iff_right₀ I.nuLo_pos]
  exact exp_lt_two I.ell_le

lemma band_dNu_lt (I : Band) : I.dNu < 2 * I.nuLo * I.ell :=
  (band_dNu_lt_nuHi_mul_ell I).trans
    (mul_lt_mul_of_pos_right (band_nuHi_lt_two_mul_nuLo I) I.ell_pos)

lemma band_nuHi_lt (I : Band) : I.nuHi < I.nuLo * (1 + 2 * I.ell) := by
  have h := band_dNu_lt I
  rw [Band.dNu] at h
  linarith only [h]

lemma band_nuLo_translate (I : Band) (t : ℝ) : (I.translate t).nuLo = I.nuLo * Real.exp t :=
  Real.exp_add _ _

lemma band_ell_lt_logPrime (I : Band) (p : Nat.Primes) : I.ell < logPrime p :=
  Real.exp_lt_exp.mp ((exp_lt_two I.ell_le).trans_le (by
    rw [logPrime, Real.exp_log (by exact_mod_cast p.property.pos)]
    exact_mod_cast p.property.two_le))

lemma band_one_lt_log (I : Band) : 1 < Real.log (2 / I.ell) := by
  rw [← Real.exp_lt_exp, Real.exp_log (by have := I.ell_pos; positivity)]
  refine (Real.exp_le_two_add_div_two_sub (by norm_num) (by norm_num)).trans_lt ?_
  rw [lt_div_iff₀ I.ell_pos]
  linarith [I.ell_le]

lemma band_disj_mono {I J I' J' : Band} (h : I.Disj J) (g : I' ≤ I) (g' : J' ≤ J) :
    I'.Disj J' := by
  rcases h with h | h
  · exact Or.inl (by linarith [g.2, g'.1])
  · exact Or.inr (by linarith [g'.2, g.1])

lemma band_disj_ne {I J : Band} (h : I.Disj J) : I ≠ J :=
  fun e => Band.not_disj_self I (e ▸ h)

lemma band_disj_oc {I J : Band} (h : I.Disj J) : Disjoint I.oc J.oc := by
  rcases h with h | h
  · exact Set.disjoint_left.mpr fun _ hx hy => by linarith [hx.2, hy.1]
  · exact Set.disjoint_left.mpr fun _ hx hy => by linarith [hx.1, hy.2]

lemma box_h_le_allowance (B : Box) : B.h ≤ B.allowance :=
  le_mul_of_one_le_right B.h_nonneg (band_one_lt_log B.band).le

lemma box_allowance_nonneg (B : Box) : 0 ≤ B.allowance :=
  B.h_nonneg.trans (box_h_le_allowance B)

lemma box_vol_le (B : Box) : B.vol ≤ B.nuHi * B.mass := by
  rw [Box.vol, Box.mass, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (band_dNu_lt_nuHi_mul_ell B.band).le B.h_nonneg

lemma box_vol_le_two_mul (B : Box) : B.vol ≤ 2 * B.nuLo * B.mass :=
  (box_vol_le B).trans
    (mul_le_mul_of_nonneg_right (band_nuHi_lt_two_mul_nuLo B.band).le B.mass_nonneg)

lemma box_translate_le_translate {A B : Box} (h : A ≤ B) (t : ℝ) :
    A.translate t ≤ B.translate t :=
  ⟨⟨by change B.lo + t ≤ A.lo + t; linarith [h.1.1],
    by change A.hi + t ≤ B.hi + t; linarith [h.1.2]⟩, h.2⟩

lemma box_cross_factor {p : Nat.Primes} {d : ℝ} {B A : Box} (h : Box.Cross p d B A) :
    A ≤ B ∨ ∃ C ≤ B, Box.Aligned p d C A := by
  obtain ⟨n, hle, hd⟩ := h
  by_cases hn : n = 0
  · refine .inl ?_
    have hz : A.translate ((n : ℝ) * logPrime p) = A := by
      simp [hn, Box.translate, Band.translate_zero]
    rwa [hz] at hle
  · exact .inr ⟨B.withBand (A.band.translate (n * logPrime p)), B.withBand_le hle.1,
      ⟨n, rfl⟩, hle.2, hd hn⟩

lemma exists_band_partition_Ioc {a b : ℝ} (hab : a ≤ b) :
    ∃ (n : ℕ) (f : Fin n → Band), Band.Partition a b f := by
  rcases hab.eq_or_lt with rfl | hlt
  · exact ⟨0, fun i => i.elim0, ⟨fun i => i.elim0, by simp⟩⟩
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    let n : ℕ := Nat.ceil ((b - a) / 0.54)
    have hn_pos : 0 < n := Nat.ceil_pos.mpr (div_pos hpos (by norm_num))
    have hδ_pos : 0 < (b - a) / n := div_pos hpos (by exact_mod_cast hn_pos)
    have hδ_le : (b - a) / n ≤ 0.54 := by
      have hceil : (b - a) / 0.54 ≤ (n : ℝ) := Nat.le_ceil _
      rw [div_le_iff₀ (by exact_mod_cast hn_pos)]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 0.54)] at hceil
      linarith
    let f (i : Fin n) : Band := Band.ofEll (a + i.val * ((b - a) / n)) ((b - a) / n) hδ_pos hδ_le
    refine ⟨n, f, ?_, ?_⟩
    · intro i j hij
      rw [Band.Disj]
      simp only [f, Band.lo_ofEll, Band.hi_ofEll]
      rcases lt_or_gt_of_ne hij with h | h
      · left
        have hstep : ((i.val + 1 : ℕ) : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast h
        rw [Nat.cast_add, Nat.cast_one] at hstep
        nlinarith
      · right
        have hstep : ((j.val + 1 : ℕ) : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast h
        rw [Nat.cast_add, Nat.cast_one] at hstep
        nlinarith
    · refine Set.Subset.antisymm (Set.iUnion_subset fun i y hy => ?_) fun y hy => ?_
      · simp only [Band.oc, f, Band.lo_ofEll, Band.hi_ofEll, Set.mem_Ioc] at hy ⊢
        have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
        have hi1 : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
        have hmul : (n : ℝ) * ((b - a) / n) = b - a := mul_div_cancel₀ _ (by exact_mod_cast hn_pos.ne')
        exact ⟨by nlinarith, by nlinarith⟩
      · have hk_lt : (y - a) / ((b - a) / n) ≤ (n : ℝ) := by
          rw [div_le_iff₀ hδ_pos]
          have hmul : (n : ℝ) * ((b - a) / n) = b - a := mul_div_cancel₀ _ (by exact_mod_cast hn_pos.ne')
          linarith [hy.2]
        have hk_pos : 0 < (y - a) / ((b - a) / n) := div_pos (sub_pos.mpr hy.1) hδ_pos
        let k : ℕ := Nat.ceil ((y - a) / ((b - a) / n)) - 1
        have hceil_pos : 0 < Nat.ceil ((y - a) / ((b - a) / n)) := Nat.ceil_pos.mpr hk_pos
        have hceil_le : Nat.ceil ((y - a) / ((b - a) / n)) ≤ n := Nat.ceil_le.mpr hk_lt
        have hk_bound : k < n := by omega
        refine Set.mem_iUnion.mpr ⟨⟨k, hk_bound⟩, ?_⟩
        simp only [Band.oc, f, Band.lo_ofEll, Band.hi_ofEll, Set.mem_Ioc]
        have h1 : (k : ℝ) < (y - a) / ((b - a) / n) := by
          have : k < Nat.ceil ((y - a) / ((b - a) / n)) := by omega
          exact (Nat.lt_ceil).mp this
        have h2 : (y - a) / ((b - a) / n) ≤ (k : ℝ) + 1 := by
          have : (k : ℝ) + 1 = (Nat.ceil ((y - a) / ((b - a) / n)) : ℝ) := by
            exact_mod_cast (by omega : k + 1 = Nat.ceil ((y - a) / ((b - a) / n)))
          rw [this]
          exact Nat.le_ceil _
        rw [lt_div_iff₀ hδ_pos] at h1
        rw [div_le_iff₀ hδ_pos] at h2
        exact ⟨by linarith, by linarith⟩

lemma box_exists_period_mem (B : Box) (p : Nat.Primes) :
    ∃ (ι : Type) (_ : Fintype ι) (X : ι → Box), Box.Period p B.h X ∧ ∃ i, X i = B := by
  have hlt : B.ell < logPrime p := band_ell_lt_logPrime B.band p
  have hle : B.hi ≤ B.lo + logPrime p := by dsimp [Band.ell] at hlt; linarith
  obtain ⟨n, f, hf⟩ := exists_band_partition_Ioc hle
  let g : Sum Unit (Fin n) → Band := Sum.elim (fun _ => B.band) f
  have hpart : Band.Partition B.lo (B.lo + logPrime p) g := by
    refine ⟨?_, ?_⟩
    · rintro (u | i) (v | j) hij
      · exact (hij (Subsingleton.elim u v ▸ rfl)).elim
      · exact Or.inl (by
          have := ((Set.Ioc_subset_Ioc_iff (f j).lo_lt_hi).mp (hf.union_oc ▸ Set.subset_iUnion _ j)).2
          simpa [g] using this)
      · exact Or.inr (by
          have := ((Set.Ioc_subset_Ioc_iff (f i).lo_lt_hi).mp (hf.union_oc ▸ Set.subset_iUnion _ i)).2
          simpa [g] using this)
      · exact hf.disj (fun h => hij (congrArg Sum.inr h))
    · rw [Set.iUnion_sum]
      simp only [g, Sum.elim_inl, Sum.elim_inr, Set.iUnion_const, hf.union_oc]
      exact Set.Ioc_union_Ioc_eq_Ioc B.lo_lt_hi.le hle
  refine ⟨Sum Unit (Fin n), inferInstance, fun i => (g i).box B.h,
    ⟨⟨B.lo, hpart⟩, fun _ => max_eq_left B.h_nonneg⟩,
    ⟨Sum.inl (), Box.ext rfl (max_eq_left B.h_nonneg)⟩⟩

def boxWindow (B A : Box) : Finset Nat.Primes :=
  logWindow (A.hi - B.hi) (Set.Icc 0 (B.ell - A.ell))

def boxWindowDepth (B A : Box) (p : Nat.Primes) : ℝ :=
  A.nuLo * pWeight p * (B.h - A.h)

lemma mem_boxWindow {B A : Box} {p : Nat.Primes} :
    p ∈ boxWindow B A ↔ A.band.translate (-logPrime p) ≤ B.band := by
  rw [boxWindow, mem_logWindow bddAbove_Icc, Set.mem_Icc, Band.le_def]
  simp only [Band.ell, Band.lo_translate, Band.hi_translate]
  constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

lemma boxWindowDepth_nonneg {B A : Box} (h : A.h ≤ B.h) (p : Nat.Primes) :
    0 ≤ boxWindowDepth B A p := by
  have h1 := pWeight_pos p
  have h2 := sub_nonneg.mpr h
  have h3 := A.nuLo_pos
  unfold boxWindowDepth
  positivity

lemma box_cross_window {B A : Box} (h : A.h ≤ B.h) {p : Nat.Primes} (hp : p ∈ boxWindow B A) :
    Box.Cross p (boxWindowDepth B A p) B A := by
  refine ⟨-1, ?_⟩
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  refine ⟨⟨mem_boxWindow.mp hp, h⟩, fun _ => ?_⟩
  have hv : (A.band.translate (-logPrime p)).nuLo ≤ A.nuLo := by
    rw [band_nuLo_translate]
    exact mul_le_of_le_one_right A.nuLo_pos.le (Real.exp_le_one_iff.mpr (by linarith [SeedC07.logPrime_pos p]))
  rw [min_eq_right hv, boxWindowDepth, pWeight, band_nuLo_translate, Real.exp_neg,
    logPrime, Real.exp_log (by exact_mod_cast p.property.pos)]
  ring_nf
  exact le_rfl

end BoxGeom

/-! ### LocalIso / LocalEpi / Sharp calculus -/

section LocalSharp
variable {W : Coh} [W.Strict] {v w : W.Place}
  {A B C D : W.C.Ob} {f g : W.C.Arr} {d lo hi : ℝ} {X Y : W.G.Cut}

private theorem arr_inv_exists {C : Sheet} {f : C.Arr} (hi : f.Iso) :
    ∃ g : C.Arr, Arr.On g f.tgt f.src ∧ Arr.comp g f = f.src.id ∧ Arr.comp f g = f.tgt.id ∧ g.Iso := by
  obtain ⟨g, hg_on, hg_left, hg_iso⟩ :=
    outOf_exists (Ob.epi_id f.src) hi.2 (Ob.src_id f.src) (by rw [hi.1, Ob.ker_id])
  rw [Ob.tgt_id] at hg_on
  have hg_right : Arr.comp f g = f.tgt.id := by
    apply epi_cancel_right hi.2 (by rw [Arr.src_comp, hg_on.src]) (Ob.src_id f.tgt)
    rw [Arr.comp_assoc, hg_left, Arr.comp_id rfl, Arr.id_comp rfl]
  exact ⟨g, hg_on, hg_left, hg_right, hg_iso (by rw [hi.1, Ob.ker_id])⟩

private def arrInv {C : Sheet} (f : C.Arr) (hi : f.Iso) : C.Arr :=
  (arr_inv_exists hi).choose

private theorem arrInv_on {C : Sheet} {f : C.Arr} (hi : f.Iso) :
    Arr.On (arrInv f hi) f.tgt f.src := (arr_inv_exists hi).choose_spec.1

private theorem arrInv_comp {C : Sheet} {f : C.Arr} (hi : f.Iso) :
    Arr.comp (arrInv f hi) f = f.src.id := (arr_inv_exists hi).choose_spec.2.1

private theorem comp_arrInv {C : Sheet} {f : C.Arr} (hi : f.Iso) :
    Arr.comp f (arrInv f hi) = f.tgt.id := (arr_inv_exists hi).choose_spec.2.2.1

private theorem arrInv_iso {C : Sheet} {f : C.Arr} (hi : f.Iso) :
    (arrInv f hi).Iso := (arr_inv_exists hi).choose_spec.2.2.2

lemma stack_pr_lift_apply {C : Sheet} {ι : Type*} [Finite ι]
    (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr} (hf : ∀ i, Arr.On (f i) X (s.part i))
    (i : ι) (x : C.El) :
    s.pr i (s.lift X f x) = f i x := by
  classical
  let := Fintype.ofFinite ι
  change s.pr i (X.sumAll s.total (fun j => Arr.comp (s.inc j) (f j)) x) = f i x
  rw [Ob.sumAll_apply (fun j => ⟨by rw [Arr.src_comp, (hf j).src], by rw [Arr.tgt_comp, (s.inc_on j).tgt]⟩), map_sum]
  have hterm : ∀ j : ι, s.pr i ((Arr.comp (s.inc j) (f j)) x) = if i = j then f i x else 0 := fun j => by
    change s.pr i (s.inc j (f j x)) = _
    rw [s.pr_inc_apply i j]
    split_ifs with e
    · subst e; exact Arr.id_apply_apply (hf i).tgt x
    · rfl
  simp_rw [hterm]
  simp

lemma stack_pr_lift {C : Sheet} {ι : Type*} [Finite ι]
    (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr} (hf : ∀ i, Arr.On (f i) X (s.part i))
    (i : ι) :
    Arr.comp (s.pr i) (s.lift X f) = f i :=
  Arr.ext (by rw [Arr.src_comp]; exact (hf i).src.symm)
    (by rw [Arr.tgt_comp, (s.pr_on i).tgt, (hf i).tgt])
    (stack_pr_lift_apply s hf i)

lemma stack_el_ext {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι)
    {x y : C.El} (hx : x ∈ s.total.full) (hy : y ∈ s.total.full)
    (h : ∀ i, s.pr i x = s.pr i y) : x = y := by
  let := Fintype.ofFinite ι
  calc x = s.total.id x := (Ob.id_apply hx).symm
    _ = ∑ i, s.inc i (s.pr i x) := (s.sum_inc_pr_apply x).symm
    _ = ∑ i, s.inc i (s.pr i y) := Finset.sum_congr rfl fun i _ => by rw [h i]
    _ = s.total.id y := s.sum_inc_pr_apply y
    _ = y := Ob.id_apply hy

private theorem stack_diag_apply {C : Sheet} {ι : Type*} [Finite ι]
    (s t : C.Stack ι) {f : ι → C.Arr} (hf : ∀ i, Arr.On (f i) (s.part i) (t.part i))
    (i : ι) (x : C.El) :
    t.pr i (s.diag t f x) = f i (s.pr i x) := by
  classical
  let := Fintype.ofFinite ι
  change t.pr i (s.total.sumAll t.total (fun j => Arr.comp (Arr.comp (t.inc j) (f j)) (s.pr j)) x) = _
  rw [Ob.sumAll_apply (fun j => ⟨by rw [Arr.src_comp, (s.pr_on j).src], by rw [Arr.tgt_comp, Arr.tgt_comp, (t.inc_on j).tgt]⟩), map_sum]
  have hterm : ∀ j : ι, t.pr i (t.inc j (f j (s.pr j x))) = if i = j then f i (s.pr i x) else 0 := fun j => by
    rw [t.pr_inc_apply i j]
    split_ifs with e
    · subst e; exact Arr.id_apply_apply (hf i).tgt _
    · rfl
  change (∑ j, t.pr i (t.inc j (f j (s.pr j x)))) = f i (s.pr i x)
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [hterm j, ite_eq_right hji.symm])
    (fun hi => (hi (Finset.mem_univ i)).elim), hterm i, ite_eq_left rfl]

private theorem stack_diag_on {C : Sheet} {ι : Type*} [Finite ι]
    (s t : C.Stack ι) (f : ι → C.Arr) :
    Arr.On (s.diag t f) s.total t.total :=
  ⟨rfl, rfl⟩

private theorem stack_diag_lift {C : Sheet} {ι : Type*} [Finite ι]
    (s t : C.Stack ι) {X : C.Ob} {f : ι → C.Arr} {g : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) (s.part i) (t.part i))
    (hg : ∀ i, Arr.On (g i) X (s.part i)) :
    Arr.comp (s.diag t f) (s.lift X g) = t.lift X (fun i => Arr.comp (f i) (g i)) := by
  refine Arr.ext rfl rfl fun x => ?_
  refine stack_el_ext t ((Arr.comp (s.diag t f) (s.lift X g)).apply_mem x)
    ((t.lift X _).apply_mem x) fun i => ?_
  rw [Arr.comp_apply, stack_diag_apply s t hf i, stack_pr_lift_apply s hg i,
      stack_pr_lift_apply t (fun j => (hf j).comp (hg j)) i, Arr.comp_apply]

private theorem stack_lift_comp {C : Sheet} {ι : Type*} [Finite ι]
    (s : C.Stack ι) {X Y : C.Ob} {f : ι → C.Arr} {g : C.Arr}
    (hf : ∀ i, Arr.On (f i) Y (s.part i)) (hg : Arr.On g X Y) :
    Arr.comp (s.lift Y f) g = s.lift X (fun i => Arr.comp (f i) g) := by
  refine Arr.ext (by rw [Arr.src_comp, hg.src]; rfl) rfl fun x => ?_
  refine stack_el_ext s ((Arr.comp (s.lift Y f) g).apply_mem x)
    ((s.lift X _).apply_mem x) fun i => ?_
  rw [Arr.comp_apply, stack_pr_lift_apply s hf i,
      stack_pr_lift_apply s (fun j => (hf j).comp hg) i, Arr.comp_apply]

private theorem ob_sum_empty {C : Sheet} {ι : Type*} (X Y : C.Ob) (f : ι → C.Arr) :
    X.sum Y ∅ f = X.zero Y :=
  Arr.ext rfl rfl fun _ => rfl

private theorem ob_sum_insert {C : Sheet} {ι : Type*} [DecidableEq ι]
    (X Y : C.Ob) (a : ι) (t : Finset ι) (ha : a ∉ t) (f : ι → C.Arr)
    (hf : ∀ i ∈ insert a t, Arr.On (f i) X Y) :
    X.sum Y (insert a t) f = f a + X.sum Y t f := by
  refine Arr.ext (hf a (Finset.mem_insert_self a t)).src.symm (hf a (Finset.mem_insert_self a t)).tgt.symm fun x => ?_
  rw [Ob.sum_apply hf, Finset.sum_insert ha,
      Arr.add_apply (f := f a) (g := X.sum Y t f) ⟨(hf a (Finset.mem_insert_self a t)).src, (hf a (Finset.mem_insert_self a t)).tgt⟩,
      Ob.sum_apply (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private theorem arr_sum_mapT {C D : Sheet} {ι : Type*}
    (F : C.Map D) [F.Total] (X Y : C.Ob) (t : Finset ι) (f : ι → C.Arr)
    (hf : ∀ i ∈ t, Arr.On (f i) X Y) :
    F.arr (X.sum Y t f) = (F.ob X).sum (F.ob Y) t (fun i => F.arr (f i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [ob_sum_empty, ob_sum_empty, arr_zeroT F]
  | @insert a t ha ih =>
    have hfa : Arr.On (f a) X Y := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, Arr.On (f i) X Y := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hF : ∀ i ∈ insert a t, Arr.On (F.arr (f i)) (F.ob X) (F.ob Y) := fun i hi =>
      ⟨by rw [F.src_arr, (hf i hi).src], by rw [F.tgt_arr, (hf i hi).tgt]⟩
    rw [ob_sum_insert X Y a t ha f hf, ob_sum_insert (F.ob X) (F.ob Y) a t ha _ hF,
        arr_addT F (f := f a) (g := X.sum Y t f) ⟨hfa.src, hfa.tgt⟩, ih hft]

private theorem ob_mul_sum {C : Sheet} [C.Tensor] {ι : Type*}
    (Z X Y : C.Ob) (t : Finset ι) (f : ι → C.Arr)
    (hf : ∀ i ∈ t, Arr.On (f i) X Y) :
    Z.id * X.sum Y t f = (Z * X).sum (Z * Y) t (fun i => Z.id * f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [ob_sum_empty, ob_sum_empty, mul_zero_arr, Ob.src_id, Ob.tgt_id]
  | @insert a t ha ih =>
    have hfa : Arr.On (f a) X Y := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, Arr.On (f i) X Y := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hZ : ∀ i ∈ insert a t, Arr.On (Z.id * f i) (Z * X) (Z * Y) := fun i hi =>
      ⟨by rw [src_mul, Ob.src_id, (hf i hi).src], by rw [tgt_mul, Ob.tgt_id, (hf i hi).tgt]⟩
    rw [ob_sum_insert X Y a t ha f hf, ob_sum_insert (Z * X) (Z * Y) a t ha _ hZ,
        mul_add_arr Z.id (g := f a) (h := X.sum Y t f) ⟨hfa.src, hfa.tgt⟩, ih hft]

def stackMap {C D : Sheet} {ι : Type*} [Finite ι]
    (F : C.Map D) [F.Total] (s : C.Stack ι) : D.Stack ι where
  part i := F.ob (s.part i)
  total := F.ob s.total
  inc i := F.arr (s.inc i)
  pr i := F.arr (s.pr i)
  inc_on i := ⟨by rw [F.src_arr, (s.inc_on i).src], by rw [F.tgt_arr, (s.inc_on i).tgt]⟩
  pr_on i := ⟨by rw [F.src_arr, (s.pr_on i).src], by rw [F.tgt_arr, (s.pr_on i).tgt]⟩
  pr_inc i := by rw [← arr_compT F (by rw [(s.inc_on i).tgt, (s.pr_on i).src]), s.pr_inc i, arr_idT F]
  pr_inc_ne {i j} hne := by
    rw [← arr_compT F (by rw [(s.inc_on j).tgt, (s.pr_on i).src]), s.pr_inc_ne hne, arr_zeroT F]
  sum_inc_pr := by
    let := Fintype.ofFinite ι
    have h := congrArg F.arr s.sum_inc_pr
    rw [arr_idT F, Ob.sumAll_eq, arr_sum_mapT F s.total s.total Finset.univ _
        (fun i _ => ⟨by rw [Arr.src_comp, (s.pr_on i).src], by rw [Arr.tgt_comp, (s.inc_on i).tgt]⟩)] at h
    rw [Ob.sumAll_eq]
    refine Eq.trans ?_ h
    congr 1; funext i
    exact (arr_compT F (by rw [(s.pr_on i).tgt, (s.inc_on i).src])).symm

lemma arr_lift_mapT {C D : Sheet} {ι : Type*} [Finite ι]
    (F : C.Map D) [F.Total] (s : C.Stack ι) {X : C.Ob} {f : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) X (s.part i)) :
    F.arr (s.lift X f) = (stackMap F s).lift (F.ob X) (fun i => F.arr (f i)) := by
  refine Arr.ext (by rw [F.src_arr]; rfl) (by rw [F.tgt_arr]; rfl) fun x => ?_
  have hmem : (F.arr (s.lift X f)).run x ∈ (stackMap F s).total.full := by
    have ht : (F.arr (s.lift X f)).tgt = (stackMap F s).total := F.tgt_arr (s.lift X f)
    exact ht ▸ (F.arr (s.lift X f)).apply_mem x
  refine stack_el_ext (stackMap F s) hmem
    ((stackMap F s).lift (F.ob X) _ |>.apply_mem x) fun i => ?_
  have h1 := congrArg (fun a : D.Arr => a.run x)
    (arr_compT F (g := s.pr i) (f := s.lift X f) (by rw [(s.pr_on i).src]; rfl))
  rw [stack_pr_lift s hf i] at h1
  rw [Arr.comp_apply] at h1
  exact h1.symm.trans (stack_pr_lift_apply (stackMap F s)
    (fun j => ⟨by rw [F.src_arr, (hf j).src], by rw [F.tgt_arr, (hf j).tgt]; rfl⟩) i x).symm

private def stackRed {C : Sheet} [C.Tensor] {ι : Type*} [Finite ι]
    (Z : C.Ob) (s : C.Stack ι) : C.Stack ι where
  part i := Z * s.part i
  total := Z * s.total
  inc i := Z.id * s.inc i
  pr i := Z.id * s.pr i
  inc_on i := ⟨by rw [src_mul, Ob.src_id, (s.inc_on i).src], by rw [tgt_mul, Ob.tgt_id, (s.inc_on i).tgt]⟩
  pr_on i := ⟨by rw [src_mul, Ob.src_id, (s.pr_on i).src], by rw [tgt_mul, Ob.tgt_id, (s.pr_on i).tgt]⟩
  pr_inc i := by rw [← id_mul_comp Z (by rw [(s.inc_on i).tgt, (s.pr_on i).src]), s.pr_inc i, ← id_mul]
  pr_inc_ne {i j} hne := by
    rw [← id_mul_comp Z (by rw [(s.inc_on j).tgt, (s.pr_on i).src]), s.pr_inc_ne hne,
        mul_zero_arr, Ob.src_id, Ob.tgt_id]
  sum_inc_pr := by
    let := Fintype.ofFinite ι
    have h := congrArg (fun a => Z.id * a) s.sum_inc_pr
    rw [← id_mul, Ob.sumAll_eq, ob_mul_sum Z s.total s.total Finset.univ _
        (fun i _ => ⟨by rw [Arr.src_comp, (s.pr_on i).src], by rw [Arr.tgt_comp, (s.inc_on i).tgt]⟩)] at h
    rw [Ob.sumAll_eq]
    refine Eq.trans ?_ h
    congr 1; funext i
    exact (id_mul_comp Z (by rw [(s.pr_on i).tgt, (s.inc_on i).src])).symm

private theorem stack_diag_comp_diag {C : Sheet} {ι : Type*} [Finite ι]
    (s t u : C.Stack ι) {f g : ι → C.Arr}
    (hf : ∀ i, Arr.On (f i) (t.part i) (u.part i))
    (hg : ∀ i, Arr.On (g i) (s.part i) (t.part i)) :
    Arr.comp (t.diag u f) (s.diag t g) = s.diag u (fun i => Arr.comp (f i) (g i)) := by
  refine Arr.ext rfl rfl fun x => ?_
  refine stack_el_ext u ((Arr.comp (t.diag u f) (s.diag t g)).apply_mem x)
    ((s.diag u _).apply_mem x) fun i => ?_
  rw [Arr.comp_apply, stack_diag_apply t u hf i, stack_diag_apply s t hg i,
      stack_diag_apply s u (fun j => (hf j).comp (hg j)) i, Arr.comp_apply]

private theorem stack_diag_id {C : Sheet} {ι : Type*} [Finite ι] (s : C.Stack ι) :
    s.diag s (fun i => (s.part i).id) = s.total.id := by
  refine Arr.ext rfl rfl fun x => ?_
  refine stack_el_ext s ((s.diag s _).apply_mem x) (s.total.id_mem x) fun i => ?_
  rw [stack_diag_apply s s (fun j => id_on (s.part j)) i, Arr.id_apply_apply (s.pr_on i).tgt,
      Arr.apply_id (s.pr_on i).src]

private theorem red_diag_eq {W : Coh} [W.Strict] (v : W.Place) (d : ℝ)
    {ι : Type*} [Finite ι] (s t : W.C.Stack ι) {f : ι → W.C.Arr}
    (hf : ∀ i, Arr.On (f i) (s.part i) (t.part i)) :
    v.redArr d (s.diag t f) =
      (stackRed (v.tape d) s).diag (stackRed (v.tape d) t) (fun i => v.redArr d (f i)) := by
  let := Fintype.ofFinite ι
  unfold Coh.Place.redArr Stack.diag
  rw [Ob.sumAll_eq, Ob.sumAll_eq, ob_mul_sum (v.tape d) s.total t.total Finset.univ _
      (fun i _ => ⟨by rw [Arr.src_comp, (s.pr_on i).src],
        by rw [Arr.tgt_comp, Arr.tgt_comp, (t.inc_on i).tgt]⟩)]
  congr 1; funext i
  rw [id_mul_comp (v.tape d) (by rw [(s.pr_on i).tgt, Arr.src_comp, (hf i).src]),
      id_mul_comp (v.tape d) (by rw [(hf i).tgt, (t.inc_on i).src])]
  rfl

private theorem red_diag_iso {W : Coh} [W.Strict] (v : W.Place) (d : ℝ)
    {ι : Type*} [Finite ι] (s t : W.C.Stack ι) {f : ι → W.C.Arr}
    (hf : ∀ i, Arr.On (f i) (s.part i) (t.part i))
    (hi : ∀ i, (v.redArr d (f i)).Iso) :
    (v.redArr d (s.diag t f)).Iso := by
  let s' := stackRed (v.tape d) s
  let t' := stackRed (v.tape d) t
  let f' i := v.redArr d (f i)
  let g' i := arrInv (f' i) (hi i)
  have hf' : ∀ i, Arr.On (f' i) (s'.part i) (t'.part i) := fun i => redArr_on v (hf i)
  have hg' : ∀ i, Arr.On (g' i) (t'.part i) (s'.part i) := fun i =>
    ⟨(arrInv_on (hi i)).src.trans (hf' i).tgt, (arrInv_on (hi i)).tgt.trans (hf' i).src⟩
  rw [red_diag_eq v d s t hf]
  refine ⟨mono_of_left_inv (g := t'.diag s' g') ?_, epi_of_right_inv (g := t'.diag s' g') ?_⟩
  · rw [stack_diag_comp_diag s' t' s' hg' hf']
    have heq : (fun i => Arr.comp (g' i) (f' i)) = fun i => (s'.part i).id :=
      funext fun i => (arrInv_comp (hi i)).trans (by rw [(hf' i).src])
    rw [heq, stack_diag_id]
    rfl
  · rw [stack_diag_comp_diag t' s' t' hf' hg']
    have heq : (fun i => Arr.comp (f' i) (g' i)) = fun i => (t'.part i).id :=
      funext fun i => (comp_arrInv (hi i)).trans (by rw [(hf' i).tgt])
    rw [heq, stack_diag_id]
    rfl

private theorem red_lift_eq {W : Coh} [W.Strict] (v : W.Place) (d : ℝ)
    {ι : Type*} [Finite ι] (s : W.C.Stack ι) {X : W.C.Ob} {f : ι → W.C.Arr}
    (hf : ∀ i, Arr.On (f i) X (s.part i)) :
    v.redArr d (s.lift X f) =
      (stackRed (v.tape d) s).lift (v.red d X) (fun i => v.redArr d (f i)) := by
  let := Fintype.ofFinite ι
  unfold Coh.Place.redArr Stack.lift
  rw [Ob.sumAll_eq, Ob.sumAll_eq,
      ob_mul_sum (v.tape d) X s.total Finset.univ (fun i => Arr.comp (s.inc i) (f i))
      (fun i _ => ⟨by rw [Arr.src_comp, (hf i).src], by rw [Arr.tgt_comp, (s.inc_on i).tgt]⟩)]
  congr 1; funext i
  exact id_mul_comp (v.tape d) (by rw [(hf i).tgt, (s.inc_on i).src])

private theorem rf_ρ_nonneg {W : Coh} [W.Strict] (F : W.C.RF) : 0 ≤ F.ρ :=
  r_nonneg W (F.tape.obj 1)

private theorem epi_of_comp_epi {C : Sheet} {g f : C.Arr} (h : (Arr.comp g f).Epi) : g.Epi := by
  apply le_antisymm g.im_le_full
  have : (Arr.comp g f).im ≤ g.im := Arr.im_comp_le_im g f
  rw [h, Arr.tgt_comp] at this
  exact this

private theorem epi_cancel_r {C : Sheet} {f g h : C.Arr} (hf : f.Epi)
    (hg : g.src = f.tgt) (hh : h.src = f.tgt) (e : Arr.comp g f = Arr.comp h f) : g = h :=
  epi_cancel_right hf hg hh e

private theorem mono_cancel_l {C : Sheet} {f g h : C.Arr} (hf : f.Mono)
    (hg : g.tgt = f.src) (hh : h.tgt = f.src) (e : Arr.comp f g = Arr.comp f h) : g = h :=
  mono_cancel_left hf hg hh e

omit [W.Strict] in
private theorem localIso_localEpi (hf : v.LocalIso f) : v.LocalEpi f :=
  fun d hd => (hf d hd).epi

theorem redArr_zero_iff (v : W.Place) (d : ℝ) (_hd : 0 ≤ d) (hf : Arr.On f A B) :
    v.redArr d f = (v.red d A).zero (v.red d B) ↔ f.im ≤ v.power d B := by
  have h0 : v.redArr d f = (v.red d A).zero (v.red d B) ↔ (v.redArr d f).im = ⊥ :=
    ⟨fun h => by rw [h, Ob.im_zero], fun h => by
      have hon := redArr_on (v := v) (h := d) hf
      refine Arr.ext hon.src hon.tgt fun x => ?_
      have hx : v.redArr d f x ∈ (v.redArr d f).im := (v.redArr d f).apply_mem_im x
      rw [h, mem_cut_bot] at hx
      exact hx⟩
  rw [h0]
  have hd_eq : (v.redArr d f).im = (v.reduce d B).map f.im := im_redArr v d hf.tgt
  rw [hd_eq, Arr.map_eq_bot_iff (by rw [src_reduce]; exact hf.tgt ▸ f.im_le_full), (exact_reduce v d B).eq.symm]
  rfl

theorem epi_redArr_criterion (v : W.Place) (hd : 0 ≤ d) (t : f.tgt = B) :
    (v.redArr d f).Epi ↔ v.power d B ⊔ f.im = B.full := by
  rw [Arr.Epi, im_redArr v d t, tgt_redArr, t, ← tgt_reduce v d B]
  have he := epi_reduce v d B
  constructor
  · intro h
    have hc := congrArg (v.reduce d B).comap h
    rw [Arr.comap_full rfl, src_reduce, Arr.comap_map, (exact_reduce v d B).eq.symm,
        src_reduce, inf_eq_left.mpr (t ▸ f.im_le_full)] at hc
    exact hc.symm.trans (by rw [Coh.Place.power]) |> fun e => e.symm
  · intro h
    have hpow_le : v.power d B ≤ B.full := by
      have ht : (v.incoming d B).tgt = B := by
        rw [Coh.Place.incoming, tgt_mul, (incl_on W _ 1).tgt, Ob.tgt_id, one_mul]
      change (v.incoming d B).im ≤ B.full
      exact (v.incoming d B).im_le_full.trans_eq (congrArg Ob.full ht)
    rw [← he.im, ← Arr.map_full (src_reduce v d B), ← h, Arr.map_sup,
      show (v.reduce d B).map (v.power d B) = ⊥ from by
        rw [Arr.map_eq_bot_iff (by rw [src_reduce]; exact hpow_le), Coh.Place.power, (exact_reduce v d B).eq],
      bot_sup_eq]

theorem epi_generic_of_red (hd : 0 < d) (t : f.tgt = B) (b : W.Bundle B)
    (hf : (v.redArr d f).Epi) : (W.η.arr f).Epi := by
  refine epi_of_rk_le_len ?_
  rw [W.η.tgt_arr, t]
  refine le_of_mul_le_mul_left ?_ (mul_pos v.pos hd)
  have hn := defect_nonneg v hd.le t b
  rw [cohDefect, sub_nonneg, hf.im, tgt_redArr, t, Charge.full] at hn
  change W.d (v.red d B) ≤ _ at hn
  rw [d_red v hd.le b] at hn
  exact hn

theorem localEpi_generic (hf : v.LocalEpi f) (t : f.tgt = B) (b : W.Bundle B) :
    (W.η.arr f).Epi :=
  epi_generic_of_red zero_lt_one t b (hf 1 zero_le_one)

theorem localEpi_defect_zero (hf : v.LocalEpi f) (t : f.tgt = B) (b : W.Bundle B)
    (hd : 0 ≤ d) : cohDefect W v d f = 0 :=
  (defect_zero_epi v hd t b (localEpi_generic hf t b)).mpr (hf d hd)

theorem mono_generic_of_red (on : Arr.On f A B) (a : W.Bundle A) (b : W.Bundle B)
    (hd : 0 < d) (hf : (v.redArr d f).Mono) : (W.η.arr f).Mono := by
  refine mono_of_rk_le_len ?_
  rw [W.η.src_arr, on.src]
  refine le_of_mul_le_mul_left ?_ (mul_pos v.pos hd)
  have hn := defect_nonneg v hd.le on.tgt b
  rw [cohDefect, sub_nonneg, d_im W (src_redArr v d f ▸ congrArg (v.red d) on.src) hf,
    d_red v hd.le a] at hn
  exact hn

theorem localIso_generic (hf : v.LocalIso f) (on : Arr.On f A B)
    (a : W.Bundle A) (b : W.Bundle B) : (W.η.arr f).Iso :=
  ⟨mono_generic_of_red on a b zero_lt_one (hf 1 zero_le_one).mono,
    localEpi_generic (localIso_localEpi hf) on.tgt b⟩

theorem localIso_isogeny (hf : v.LocalIso f) (on : Arr.On f A B)
    (a : W.Bundle A) (b : W.Bundle B) : W.Isogeny A B f :=
  ⟨a, b, on, localIso_generic hf on a b⟩

theorem localEpi_localIso (hf : v.LocalEpi f) (on : Arr.On f A B)
    (a : W.Bundle A) (b : W.Bundle B) (rk : W.r A ≤ W.r B) : v.LocalIso f := by
  have hi : (W.η.arr f).Iso := epi_iso_of_rk_le (localEpi_generic hf on.tgt b)
    (by rw [W.η.src_arr, on.src, W.η.tgt_arr, on.tgt]; exact rk)
  have hiso : W.Isogeny A B f := ⟨a, b, on, hi⟩
  intro d hd
  have dz := localEpi_defect_zero hf on.tgt b hd
  refine ⟨?_, hf d hd⟩
  have hle : W.charge (v.redArr d f).ker = 0 := by
    have hsum := charge_arr_add_ker W.charge (v.redArr d f)
    rw [src_redArr, on.src, charge_arr_epi W.charge (hf d hd), tgt_redArr, on.tgt] at hsum
    change W.d (v.red d B) + W.charge (v.redArr d f).ker = W.d (v.red d A) at hsum
    rw [d_red v hd a, d_red v hd b, isogeny_r_eq hiso] at hsum
    linarith
  have hk_le : (v.redArr d f).ker ≤ (v.red d A).full := by
    have h0 := (v.redArr d f).ker_le_full
    rwa [src_redArr, on.src] at h0
  exact by_contra fun hn =>
    (charge_strict_mono_lt (tor_strict (tor_red v hd A)) hk_le
      (bot_le.lt_of_ne (Ne.symm hn))).ne' (hle.trans W.charge.zero.symm)

theorem sharp_upper_le (hf : v.Sharp A B f lo hi) {u : ℝ} (h : hi ≤ u) :
    v.power u B ≤ f.im :=
  (power_anti v hf.hi_nonneg h B).trans hf.upper

theorem sharp_cutDefect_eq_loss (hf : v.Sharp A B f lo hi) {u : ℝ} (hu : hi ≤ u)
    (hx : W.Reg A X) (hy : W.Reg B Y) (l : Y ≤ (W.η.arr f).map X) :
    cohCutDefect W v u f X Y = cohCutLoss W f X Y :=
  cutDefect_eq_loss v (hf.hi_nonneg.trans hu) hf.on hx hy
    (by rw [hf.generic.mono.ker]; exact bot_le) l (sharp_upper_le hf hu)

theorem sharp_cutLoss_mem (hf : v.Sharp A B f lo hi)
    (hx : W.Reg A X) (hy : W.Reg B Y) (l : Y ≤ (W.η.arr f).map X) :
    cohCutLoss W f X Y ≤ v.weight * hi * (len X - len Y) := by
  have hgap : gap ((W.η.arr f).map X) Y = len X - len Y := by
    rw [gap, inf_of_le_right l, mono_len_map hf.generic.mono (by rw [W.η.src_arr, hf.on.src]; exact hx.le)]
  rw [← sharp_cutDefect_eq_loss hf le_rfl hx hy l, ← hgap]
  exact cohCutDefect_le v hf.hi_nonneg hf.on (hx.dom v) (hy.dom v)

theorem sharp_deg_interval (hf : v.Sharp A B f lo hi) {X' : W.G.Cut}
    (hx : W.Reg A X) (hx' : W.Reg A X') (le : X ≤ X') :
    W.deg B ((W.η.arr f).map X') - W.deg A X' - (W.deg B ((W.η.arr f).map X) - W.deg A X) ≤
      v.weight * hi * (len X' - len X) := by
  rw [isogeny_deg_map_diff_sub hf.toIsogeny hx hx' le]
  have h := sharp_cutLoss_mem hf hx' (reg_map hx hf.target hf.on) ((W.η.arr f).map_mono le)
  rwa [mono_len_map hf.generic.mono (by rw [W.η.src_arr, hf.on.src]; exact hx.le)] at h

end LocalSharp

/-! ### PeriodRF / SharpRF / WeakRF consequences (Rank, Tail, Period, Cross, Cost, Pay, MaxRank) -/

section SlotTheoryLocal
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}

theorem isTape_obj_full_nonpos {X : W.C.Radial} (h : X.IsTape P) {w : ℝ} (hw : w ≤ 0) :
    (X.obj w).full = ⊥ := by
  have ht : W.Tor (X.obj w) := by rw [Coh.Tor, h.rank, max_eq_right hw, mul_zero]
  exact (W.bundle_iff _).mp (h.bundle w) le_rfl (tor_cut ht le_rfl)

theorem isTape_retract_rad {X : W.C.Radial} (h : X.IsTape P)
    {p : Nat.Primes} (hp : p ∈ P) {u v : ℝ} (hu : u ≤ v) :
    ∃ g : W.C.Arr, Arr.On g (X.obj v) (X.obj u) ∧ Arr.comp g (X.rad p u v) = (X.obj u).id := by
  rcases le_total u 0 with hu' | hu'
  · refine ⟨(X.obj v).zero (X.obj u), zero_on _ _, ?_⟩
    have hrad := h.valid.rad p u v
    refine Arr.ext (by rw [Arr.src_comp, hrad.src, Ob.src_id])
      (by rw [Arr.tgt_comp, Ob.tgt_zero, Ob.tgt_id]) fun x => ?_
    have hmem : (X.obj u).id x ∈ (X.obj u).full := (X.obj u).id_mem x
    rw [isTape_obj_full_nonpos h hu', mem_cut_bot] at hmem
    rw [Arr.comp_apply, Ob.zero_apply, hmem]
  · obtain ⟨q, hq, hne⟩ := P.exists_mem_ne p
    obtain ⟨z, hz, rfl⟩ : ∃ z ≥ 0, v = u + z := ⟨v - u, sub_nonneg.mpr hu, by ring⟩
    let a := X.rad p u (u + z)
    let b := X.rad q z (u + z)
    have ha : Arr.On a (X.obj u) (X.obj (u + z)) := h.valid.rad p u (u + z)
    have hb : Arr.On b (X.obj z) (X.obj (u + z)) := h.valid.rad q z (u + z)
    have hiso : (Arr.copair a b).Iso := h.two hp hq hne.symm hu' hz
    refine ⟨Arr.comp ((X.obj u).fst (X.obj z)) (arrInv (Arr.copair a b) hiso), ?_, ?_⟩
    · exact ⟨by rw [Arr.src_comp, (arrInv_on hiso).src, tgt_copair, ha.tgt],
        by rw [Arr.tgt_comp, tgt_fst]⟩
    · have e : Arr.comp (Arr.copair a b) ((X.obj u).inl (X.obj z)) = a := by
        refine Arr.ext (by rw [Arr.src_comp, src_inl, ha.src])
          (by rw [Arr.tgt_comp, tgt_copair, ha.tgt]) fun x => ?_
        rw [Arr.comp_apply, copair_apply (ha.tgt.trans hb.tgt.symm), ha.src, hb.src,
            fst_inl_apply, snd_inl_apply, map_zero, add_zero]
        exact Arr.apply_id ha.src x
      calc Arr.comp (Arr.comp ((X.obj u).fst (X.obj z)) (arrInv (Arr.copair a b) hiso)) (X.rad p u (u + z))
          = Arr.comp (Arr.comp ((X.obj u).fst (X.obj z)) (arrInv (Arr.copair a b) hiso))
              (Arr.comp (Arr.copair a b) ((X.obj u).inl (X.obj z))) := by rw [e]
        _ = Arr.comp ((X.obj u).fst (X.obj z))
              (Arr.comp (Arr.comp (arrInv (Arr.copair a b) hiso) (Arr.copair a b)) ((X.obj u).inl (X.obj z))) := by
              rw [Arr.comp_assoc, Arr.comp_assoc]
        _ = Arr.comp ((X.obj u).fst (X.obj z)) ((X.obj u).inl (X.obj z)) := by
              rw [arrInv_comp hiso, Arr.id_comp (by rw [tgt_inl, src_copair, ha.src, hb.src])]
        _ = (X.obj u).id := fst_comp_inl _ _

theorem baseRF_bundle_slots (h : F.BaseRF P) {ι : Type*} [Finite ι] (A : ι → Box) (w : ℝ) :
    W.Bundle (F.slots A w).total := by
  let s := F.slots A w
  refine (W.bundle_iff _).mpr fun U hU he => ?_
  have hpr : ∀ i : ι, (s.pr i).map U = ⊥ := fun i =>
    (W.bundle_iff (s.part i)).mp (h.bundle_S (A i) w)
      (by rw [← (s.pr_on i).tgt]; exact (s.pr i).map_le_full U)
      (by rw [cut_mapT W.η (by rw [(s.pr_on i).src]; exact hU), he, Arr.map_bot])
  refine le_antisymm ?_ bot_le
  intro x hx
  rw [mem_cut_bot]
  exact stack_el_ext s (hU hx) s.total.full.zero_mem fun i => by
    rw [map_zero]
    exact mem_cut_bot.mp (hpr i ▸ (s.pr i).mem_map_of_mem hx)

private lemma stack_len_inc_sup {C : Sheet} [C.Length] {ι : Type*} [Fintype ι]
    (t : C.Stack ι) (s : Finset ι) :
    len (s.sup fun i => (t.inc i).im) = ∑ i ∈ s, (t.part i).rk := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Cut.len_bot]
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    have hdisj : Disjoint (t.inc a).im (s.sup fun i => (t.inc i).im) := by
      refine disjoint_iff_inf_le.mpr ?_
      intro x ⟨hxa, hxs⟩
      have hpr_zero : ∀ u ∈ s.sup (fun i => (t.inc i).im), t.pr a u = 0 := by
        intro u hu
        have hle : (s.sup fun i => (t.inc i).im) ≤ (t.pr a).ker := by
          refine Finset.sup_le fun j hj => ?_
          intro y hy
          obtain ⟨z, _, rfl⟩ := hy
          refine Arr.mem_ker.mpr ⟨by rw [(t.pr_on a).src, ← (t.inc_on j).tgt]; exact (t.inc j).apply_mem z, ?_⟩
          have hne : a ≠ j := fun e => ha (e ▸ hj)
          have h0 := congrArg (fun r : C.Arr => r.run z) (t.pr_inc_ne hne)
          rw [Arr.comp_apply, Ob.zero_apply] at h0
          exact h0
        exact (Arr.mem_ker.mp (hle hu)).2
      obtain ⟨z, _, rfl⟩ := hxa
      have h1 : t.pr a (t.inc a z) = (t.part a).id z := by
        have := congrArg (fun r : C.Arr => r.run z) (t.pr_inc a)
        rwa [Arr.comp_apply] at this
      rw [hpr_zero _ hxs] at h1
      have h2 : t.inc a z = t.inc a ((t.part a).id z) :=
        (Arr.apply_id (t.inc_on a).src z).symm
      rw [mem_cut_bot, h2, ← h1, map_zero]
    rw [Cut.len_sup hdisj, ih]
    congr 1
    have hm : (t.inc a).Mono := mono_of_left_inv (g := t.pr a) (by rw [t.pr_inc a, (t.inc_on a).src])
    rw [Arr.len_im, mono_len_eq hm, (t.inc_on a).src]

theorem baseRF_rank_slots (h : F.BaseRF P) {ι : Type*} [Fintype ι] (A : ι → Box) (w : ℝ) :
    W.r (F.slots A w).total = F.ρ * ∑ i, (A i).mass := by
  let t : W.G.Stack ι := stackMap W.η (F.slots A w)
  have hfull : t.total.full = Finset.univ.sup (fun i => (t.inc i).im) := by
    refine le_antisymm ?_ (Finset.sup_le fun i _ => (t.inc_on i).tgt ▸ (t.inc i).im_le_full)
    intro x hx
    rw [← Ob.id_apply hx, ← t.sum_inc_pr_apply x]
    have hmem : ∀ s : Finset ι, (∑ i ∈ s, t.inc i (t.pr i x)) ∈
        s.sup (fun i => (t.inc i).im) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp [Cut.zero_mem]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sup_insert]
        exact cut_add_mem_sup ((t.inc a).apply_mem_im _) ih
    exact hmem Finset.univ
  have hrk : W.r (F.slots A w).total = ∑ i, (t.part i).rk := by
    change len t.total.full = _
    rw [hfull, stack_len_inc_sup]
  rw [hrk, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h.rank_S (A i) w

theorem baseRF_neutral_T (h : F.BaseRF P) (w : ℝ) : W.Neutral (F.T w) := h.tape.neutral w

theorem baseRF_reg_evalKer (h : F.BaseRF P) (B : Box) (w : ℝ) :
    W.Reg (F.T w) (F.evalKer B w) :=
  bundle_reg_ker (h.bundle_T w) (h.valid.eval B w).src

theorem baseRF_defect_eq_loss (h : F.BaseRF P) {B : Box} {w : ℝ}
    (e : (W.η.arr (F.eval B w)).Epi) : F.defect B w = cohLoss W (F.eval B w) := by
  rw [cohLoss_of_eta_epi (h.valid.eval B w) e, (h.tape.neutral w).eq, sub_zero, add_comm]
  rfl

theorem baseRF_defect_nonneg (h : F.BaseRF P) {B : Box} {w : ℝ}
    (e : (W.η.arr (F.eval B w)).Epi) : 0 ≤ F.defect B w := by
  rw [baseRF_defect_eq_loss h e]
  exact cohLoss_nonneg (h.valid.eval B w) (h.bundle_S B w)

theorem baseRF_deg_S_le (h : F.BaseRF P) {B : Box} {w : ℝ}
    (e : (W.η.arr (F.eval B w)).Epi) {Y : W.G.Cut} (hy : W.Reg (F.S B w) Y) :
    W.deg (F.S B w) Y ≤ W.d (F.S B w) := by
  have hf := h.valid.eval B w
  have hxy : (W.η.arr (F.eval B w)).map (W.η.ob (F.T w)).full = (W.η.ob (F.S B w)).full := by
    rw [Arr.map_full (by rw [W.η.src_arr, hf.src]), e.im, W.η.tgt_arr, hf.tgt]
  have heq : cohQdeg W (F.S B w) Y - cohQdeg W (F.T w) ((W.η.arr (F.eval B w)).comap Y) =
      cohCutLoss W (F.eval B w) (W.η.ob (F.T w)).full Y := by
    rw [cohCutLoss_eq hf, inf_of_le_right (by rw [← hf.src, ← W.η.src_arr]; exact (W.η.arr _).comap_le_full Y),
      hxy, sup_of_le_left hy.le, deg_full, deg_full, cohQdeg, cohQdeg]
    abel
  have hnn : 0 ≤ cohCutLoss W (F.eval B w) (W.η.ob (F.T w)).full Y :=
    cohCutLoss_nonneg hf (bundle_reg_full (h.bundle_T w)) hy
  have ht : W.deg (F.T w) ((W.η.arr (F.eval B w)).comap Y) ≤ 0 :=
    (h.tape.neutral w).le (reg_comap hy (h.bundle_T w) hf)
  rw [← heq, cohQdeg, cohQdeg, (h.tape.neutral w).eq, zero_sub] at hnn
  linarith

theorem periodRF_isoRad (h : F.PeriodRF P) {p q : Nat.Primes} (hp : p ∈ P) (hq : q ∈ P)
    (hne : p ≠ q) (B : Box) {d : ℝ} (hd : 0 ≤ d) {u v : ℝ} (hu : u ≤ v) :
    ((W.place (some p)).redArr d ((F.slot B).rad q u v)).Iso :=
  h.other B hp hq hne hu d hd

theorem periodRF_localEpi_joint (h : F.PeriodRF P) {p : Nat.Primes} (hp : p ∈ P)
    {t : ℝ} {ι : Type} [Finite ι] {A : ι → Box} (part : Box.Period p t A)
    {w : ℝ} (hw : t * logPrime p ≤ w) :
    (W.place (some p)).LocalEpi (F.joint A w) := by
  intro d hd
  obtain ⟨q, hq, hne⟩ := P.exists_mem_ne p
  have hne' : p ≠ q := hne.symm
  have h1 : ((W.place (some p)).redArr d (F.joint A (t * logPrime p))).Epi :=
    (h.period hp part d hd).epi
  let v := W.place (some p)
  have hdiag : (v.redArr d ((F.slots A (t * logPrime p)).diag (F.slots A w)
      (fun i => (F.slot (A i)).rad q (t * logPrime p) w))).Iso :=
    red_diag_iso v d (F.slots A (t * logPrime p)) (F.slots A w)
      (fun i => (h.valid.slot (A i)).rad q _ _)
      (fun i => h.other (A i) hp hq hne.symm hw d hd)
  have hsq : Arr.comp (v.redArr d ((F.slots A (t * logPrime p)).diag (F.slots A w)
        (fun i => (F.slot (A i)).rad q (t * logPrime p) w)))
      (v.redArr d (F.joint A (t * logPrime p))) =
    Arr.comp (v.redArr d (F.joint A w))
      (v.redArr d (F.tape.rad q (t * logPrime p) w)) := by
    rw [← redArr_comp v d (by rw [(F.joint_on A _).tgt]; rfl),
      ← redArr_comp v d (by rw [(h.valid.tape.rad q _ _).tgt, (F.joint_on A w).src])]
    congr 1
    unfold Table.joint
    rw [stack_lift_comp (F.slots A w) (fun i => h.valid.eval (A i) w) (h.valid.tape.rad q _ _),
      stack_diag_lift (F.slots A (t * logPrime p)) (F.slots A w)
        (fun i => (h.valid.slot (A i)).rad q _ _)
        (fun i => h.valid.eval (A i) _)]
    exact congrArg _ (funext fun i => ((h.eval_hom (A i)).rad q _ _).symm)
  have hcomp : (Arr.comp (v.redArr d (F.joint A w))
      (v.redArr d (F.tape.rad q (t * logPrime p) w))).Epi := by
    rw [← hsq]
    exact hdiag.epi.comp h1 (by rw [tgt_redArr, src_redArr, (F.joint_on A _).tgt]; rfl)
  exact epi_of_comp_epi hcomp

theorem periodRF_localEpi_eval (h : F.PeriodRF P) {p : Nat.Primes} (hp : p ∈ P)
    {B : Box} {w : ℝ} (hw : B.h * logPrime p ≤ w) :
    (W.place (some p)).LocalEpi (F.eval B w) := by
  obtain ⟨ι, _, A, part, i, rfl⟩ := box_exists_period_mem B p
  intro d hd
  let v := W.place (some p)
  have hjoint := periodRF_localEpi_joint h hp part hw d hd
  have hpr : Arr.comp ((F.slots A w).pr i) (F.joint A w) = F.eval (A i) w :=
    stack_pr_lift (F.slots A w) (fun j => h.valid.eval (A j) w) i
  have hpr_epi : (v.redArr d ((F.slots A w).pr i)).Epi := by
    refine epi_of_right_inv (f := v.redArr d ((F.slots A w).pr i))
      (g := v.redArr d ((F.slots A w).inc i)) ?_
    rw [← redArr_comp v d (by rw [((F.slots A w).inc_on i).tgt, ((F.slots A w).pr_on i).src]),
      (F.slots A w).pr_inc i, redArr_id, tgt_redArr, ((F.slots A w).pr_on i).tgt]
  rw [← hpr, redArr_comp v d (by rw [(F.joint_on A w).tgt, ((F.slots A w).pr_on i).src])]
  exact hpr_epi.comp hjoint (by rw [tgt_redArr, src_redArr, (F.joint_on A w).tgt, ((F.slots A w).pr_on i).src])

theorem periodRF_epi_eval (h : F.PeriodRF P) {p : Nat.Primes} (hp : p ∈ P)
    {B : Box} {w : ℝ} (hw : B.h * logPrime p ≤ w) :
    (W.η.arr (F.eval B w)).Epi :=
  localEpi_generic (periodRF_localEpi_eval h hp hw) (h.valid.eval B w).tgt (h.bundle_S B w)

theorem periodRF_generic_isoRad (h : F.PeriodRF P) {p : Nat.Primes} (hp : p ∈ P)
    (B : Box) {u v : ℝ} (hu : u ≤ v) :
    (W.η.arr ((F.slot B).rad p u v)).Iso := by
  obtain ⟨q, hq, hne⟩ := P.exists_mem_ne p
  have hne' : p ≠ q := hne.symm
  exact localIso_generic (h.other B hq hp hne hu)
    ((h.valid.slot B).rad p u v) (h.bundle_S B u) (h.bundle_S B v)

theorem periodRF_epi_eta_res (h : F.PeriodRF P) {B A : Box} (ha : A ≤ B) (w : ℝ) :
    (W.η.arr (F.res B A w)).Epi := by
  obtain ⟨p, hp⟩ := P.exists_mem
  obtain ⟨q, hq, hne⟩ := P.exists_mem_ne p
  have hne' : p ≠ q := hne.symm
  have hres_epi : (W.place (some p)).LocalEpi (F.res B A w) := by
    intro d hd
    have hbig : ∀ᶠ u in atTop, ((W.place (some p)).redArr d (F.res B A u)).Epi := by
      filter_upwards [eventually_ge_atTop (A.h * logPrime p)] with u hu
      have hev : ((W.place (some p)).redArr d (F.eval A u)).Epi :=
        periodRF_localEpi_eval h hp hu d hd
      rw [← h.res_eval ha u, redArr_comp _ d ((h.valid.eval B u).tgt.trans (h.valid.res B A u).src.symm)] at hev
      exact epi_of_comp_epi hev
    obtain ⟨u, hu, hepi⟩ := ((eventually_ge_atTop w).and hbig).exists
    have hsq : Arr.comp ((W.place (some p)).redArr d ((F.slot A).rad q w u))
        ((W.place (some p)).redArr d (F.res B A w)) =
      Arr.comp ((W.place (some p)).redArr d (F.res B A u))
        ((W.place (some p)).redArr d ((F.slot B).rad q w u)) := by
      rw [← redArr_comp _ d (by rw [(h.valid.res B A w).tgt, ((h.valid.slot A).rad q w u).src]),
        ← redArr_comp _ d (by rw [((h.valid.slot B).rad q w u).tgt, (h.valid.res B A u).src]),
        (h.res_hom B A).rad q w u]
    have hiA := h.other A hp hq hne.symm hu d hd
    have hiB := h.other B hp hq hne.symm hu d hd
    have hinvA := arrInv ((W.place (some p)).redArr d ((F.slot A).rad q w u)) hiA
    have hcomp := (arrInv_iso hiA).epi.comp
      (hepi.comp hiB.epi (by rw [tgt_redArr, src_redArr, ((h.valid.slot B).rad q w u).tgt, (h.valid.res B A u).src]))
      (by rw [Arr.tgt_comp, (arrInv_on hiA).src, tgt_redArr, tgt_redArr, (h.valid.res B A u).tgt, ((h.valid.slot A).rad q w u).tgt])
    rw [← hsq, ← Arr.comp_assoc, arrInv_comp hiA,
      Arr.id_comp (by rw [src_redArr, tgt_redArr, (h.valid.res B A w).tgt, ((h.valid.slot A).rad q w u).src])] at hcomp
    exact hcomp
  exact localEpi_generic hres_epi (h.valid.res B A w).tgt (h.bundle_S A w)

theorem periodRF_iso_period (h : F.PeriodRF P) {p : Nat.Primes} (hp : p ∈ P)
    {t : ℝ} {ι : Type} [Finite ι] {A : ι → Box} (part : Box.Period p t A) :
    (W.η.arr (F.joint A (t * logPrime p))).Iso :=
  localIso_generic (h.period hp part) (F.joint_on A _)
    (h.bundle_T _) (baseRF_bundle_slots h.toBaseRF A _)

/-! ### SharpRF degree bounds & WeakRF crossings (`Cost.lean`, `Cross.lean`, `Pay.lean`) -/

theorem sharpRF_deg_cut_le_period (h : F.SharpRF P) {p : Nat.Primes} (hp : p ∈ P)
    {B : Box} {w : ℝ} (hw : B.h * logPrime p ≤ w) {Y : W.G.Cut} (hy : W.Reg (F.S B w) Y) :
    W.deg (F.S B w) Y ≤ W.d (F.S B (B.h * logPrime p)) + w * B.nuHi * len Y := by
  let u := B.h * logPrime p
  have s := h.sharp B hp hw
  have he := periodRF_epi_eval h.toPeriodRF hp (B := B) (w := u) le_rfl
  have hy' := reg_comap hy s.source s.on
  have hmove : (W.η.arr ((F.slot B).rad p u w)).map ((W.η.arr ((F.slot B).rad p u w)).comap Y) = Y :=
    s.generic.epi.map_comap (by rw [W.η.tgt_arr, s.on.tgt]; exact hy.le)
  have hmain := sharp_deg_interval s (bundle_reg_bot s.source) hy' bot_le
  rw [Arr.map_bot, hmove, bundle_deg_bot s.source, bundle_deg_bot s.target,
    sub_self, sub_zero, Cut.len_bot, sub_zero, W.place_weight, one_mul,
    ← mono_len_map s.generic.mono (by rw [W.η.src_arr, s.on.src]; exact hy'.le), hmove] at hmain
  have hdeg_le := baseRF_deg_S_le h.toBaseRF he hy'
  have hhigh : B.highDepth p (w - u) = w * B.nuHi := by
    simp [Box.highDepth, u]
  rw [hhigh] at hmain
  linarith

theorem weakRF_bound_pos (h : F.WeakRF P) : ∃ K > 0, F.Bound K := by
  obtain ⟨K, hK⟩ := h.bound
  refine ⟨max K 1, zero_lt_one.trans_le (le_max_right ..), fun B w => ?_⟩
  exact (hK B w).trans (mul_le_mul_of_nonneg_left
    (by
      have := box_allowance_nonneg B
      nlinarith [le_max_left K 1])
    (mul_nonneg (rf_ρ_nonneg F) B.vol_nonneg))

private theorem weakRF_eval_red_rad (h : F.PeriodRF P) (p : Nat.Primes) (d : ℝ) (B : Box)
    (q : Nat.Primes) (u v : ℝ) :
    Arr.comp ((W.place (some p)).redArr d (F.eval B v)) ((W.place (some p)).redArr d (F.tape.rad q u v)) =
    Arr.comp ((W.place (some p)).redArr d ((F.slot B).rad q u v)) ((W.place (some p)).redArr d (F.eval B u)) := by
  rw [← redArr_comp _ d (by rw [(h.valid.tape.rad q u v).tgt, (h.valid.eval B v).src]),
      ← redArr_comp _ d (by rw [(h.valid.eval B u).tgt, ((h.valid.slot B).rad q u v).src]),
      (h.eval_hom B).rad q u v]

private theorem outOf_factor {C : Sheet} {p q : C.Arr} (hq : q.Epi) (hs : p.src = q.src)
    (hk : q.ker ≤ p.ker) : ∃ r : C.Arr, Arr.On r q.tgt p.tgt ∧ Arr.comp r q = p := by
  have hi : q.im = q.tgt.full := hq
  have hex (y : C.El) : ∃ x ∈ q.src.full, q x = q.tgt.id y :=
    Arr.mem_im.mp (hi ▸ q.tgt.id_mem y)
  let pick (y : C.El) : C.El := (hex y).choose
  have pick_mem (y : C.El) : pick y ∈ q.src.full := (hex y).choose_spec.1
  have pick_eq (y : C.El) : q (pick y) = q.tgt.id y := (hex y).choose_spec.2
  have p_eq_of_q {x₁ x₂ : C.El} (h₁ : x₁ ∈ q.src.full) (h₂ : x₂ ∈ q.src.full)
      (he : q x₁ = q x₂) : p x₁ = p x₂ := by
    have hd : x₁ - x₂ ∈ q.ker := Arr.mem_ker.mpr ⟨q.src.full.sub_mem h₁ h₂, by rw [map_sub, he, sub_self]⟩
    have hp0 := (Arr.mem_ker.mp (hk hd)).2
    rwa [map_sub, sub_eq_zero] at hp0
  let r_fun : C.El →+ C.El :=
    { toFun := fun y => p (pick y)
      map_zero' := (p_eq_of_q (pick_mem 0) q.src.full.zero_mem
        (by rw [pick_eq, map_zero, map_zero])).trans (map_zero p.run)
      map_add' := fun y₁ y₂ => by
        have := p_eq_of_q (pick_mem (y₁ + y₂)) (q.src.full.add_mem (pick_mem y₁) (pick_mem y₂))
          (by rw [pick_eq, map_add, map_add, pick_eq, pick_eq])
        rwa [map_add] at this }
  have hsrc : ∀ y, r_fun (C.pr q.tgt y) = r_fun y := fun y =>
    p_eq_of_q (pick_mem (q.tgt.id y)) (pick_mem y)
      (by rw [pick_eq, pick_eq]; exact Ob.id_apply (q.tgt.id_mem y))
  have htgt : ∀ y, r_fun y ∈ C.fiber p.tgt := fun y => p.apply_mem (pick y)
  have hgr_eq : (q.src.full.sg).map (q.pair p).run =
      (C.fiber q.tgt).map (C.inl q.tgt p.tgt + (C.inr q.tgt p.tgt).comp r_fun) := by
    apply AddSubgroup.ext
    intro z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨q x, q.apply_mem x, ?_⟩
      change q.tgt.inl p.tgt (q x) + q.tgt.inr p.tgt (p (pick (q x))) = (q.pair p) x
      have hp' := p_eq_of_q (pick_mem (q x)) hx
        (by rw [pick_eq, Arr.id_apply_apply rfl])
      rw [hp', pair_apply hs.symm]
      rfl
    · rintro ⟨y, hy, rfl⟩
      refine ⟨pick y, pick_mem y, ?_⟩
      change (q.pair p) (pick y) = q.tgt.inl p.tgt y + q.tgt.inr p.tgt (p (pick y))
      rw [pair_apply hs.symm, zip, pick_eq, Ob.id_apply hy]
  have hgood : r_fun ∈ C.arrows q.tgt p.tgt :=
    C.graph_rule q.tgt p.tgt r_fun hsrc htgt (hgr_eq ▸ (q.pair p).im.adm)
  refine ⟨⟨q.tgt, p.tgt, r_fun, hgood⟩, ⟨rfl, rfl⟩, ?_⟩
  refine Arr.ext hs.symm rfl fun x => ?_
  change p (pick (q x)) = p x
  exact (p_eq_of_q (pick_mem (q x)) (q.src.id_mem x)
    (by rw [pick_eq, Arr.id_apply_apply rfl, Arr.apply_id rfl])).trans (Arr.apply_id hs x)

private theorem weakRF_exists_isCross (h : F.PeriodRF P) {p : Nat.Primes} (hp : p ∈ P)
    {d : ℝ} (hd : 0 ≤ d) {B A : Box}
    (hk : ∀ᶠ w in atTop, ((W.place (some p)).redArr d (F.eval B w)).ker ≤
      ((W.place (some p)).redArr d (F.eval A w)).ker) :
    ∃ m, F.IsCross p d B A m := by
  obtain ⟨q, hq, hne⟩ := P.exists_mem_ne p
  have hne' : p ≠ q := hne.symm
  let v := W.place (some p)
  have he : ∀ᶠ w in atTop, (v.redArr d (F.eval B w)).Epi :=
    (eventually_ge_atTop (B.h * logPrime p)).mono fun w hw => periodRF_localEpi_eval h hp hw d hd
  obtain ⟨b, hb⟩ := eventually_atTop.mp (he.and hk)
  have hm_ex (w : ℝ) (hw : b ≤ w) :
      ∃ r : W.C.Arr, Arr.On r (v.red d (F.S B w)) (v.red d (F.S A w)) ∧
        Arr.comp r (v.redArr d (F.eval B w)) = v.redArr d (F.eval A w) := by
    have hs : (v.redArr d (F.eval A w)).src = (v.redArr d (F.eval B w)).src := by
      rw [src_redArr, src_redArr, (h.valid.eval A w).src, (h.valid.eval B w).src]
    obtain ⟨r, hr_on, hr_sq⟩ := outOf_factor (hb w hw).1 hs (hb w hw).2
    refine ⟨r, ?_, hr_sq⟩
    rwa [tgt_redArr, tgt_redArr, (h.valid.eval B w).tgt, (h.valid.eval A w).tgt] at hr_on
  let mb (w : ℝ) (hw : b ≤ w) : W.C.Arr := (hm_ex w hw).choose
  have mb_on (w : ℝ) (hw : b ≤ w) : Arr.On (mb w hw) (v.red d (F.S B w)) (v.red d (F.S A w)) :=
    (hm_ex w hw).choose_spec.1
  have mb_eval (w : ℝ) (hw : b ≤ w) :
      Arr.comp (mb w hw) (v.redArr d (F.eval B w)) = v.redArr d (F.eval A w) :=
    (hm_ex w hw).choose_spec.2
  have mb_rad (r : Nat.Primes) {s t : ℝ} (hs : b ≤ s) (ht : b ≤ t) :
      Arr.comp (mb t ht) (v.redArr d ((F.slot B).rad r s t)) =
        Arr.comp (v.redArr d ((F.slot A).rad r s t)) (mb s hs) := by
    refine epi_cancel_r (hb s hs).1
      (by rw [Arr.src_comp, src_redArr, ((h.valid.slot B).rad r s t).src, tgt_redArr, (h.valid.eval B s).tgt])
      (by rw [Arr.src_comp, (mb_on s hs).src, tgt_redArr, (h.valid.eval B s).tgt]) ?_
    rw [Arr.comp_assoc, ← weakRF_eval_red_rad h p d B r s t, ← Arr.comp_assoc, mb_eval t ht,
        weakRF_eval_red_rad h p d A r s t, Arr.comp_assoc, mb_eval s hs]
  let mAt (u w : ℝ) (hb_w : b ≤ w) (hu_w : u ≤ w) : W.C.Arr :=
    let rB := v.redArr d ((F.slot B).rad q u w)
    let rA := v.redArr d ((F.slot A).rad q u w)
    let hiA := h.other A hp hq hne' hu_w d hd
    Arr.comp (arrInv rA hiA) (Arr.comp (mb w hb_w) rB)
  have mAt_on (u w : ℝ) (hb_w : b ≤ w) (hu_w : u ≤ w) :
      Arr.On (mAt u w hb_w hu_w) (v.red d (F.S B u)) (v.red d (F.S A u)) := by
    have hiA := h.other A hp hq hne' hu_w d hd
    exact ⟨by rw [Arr.src_comp, Arr.src_comp, src_redArr, ((h.valid.slot B).rad q u w).src],
      by rw [Arr.tgt_comp, (arrInv_on hiA).tgt, src_redArr, ((h.valid.slot A).rad q u w).src]⟩
  have mAt_eq (u w₁ w₂ : ℝ) (hb₁ : b ≤ w₁) (hu₁ : u ≤ w₁) (h₁₂ : w₁ ≤ w₂) :
      mAt u w₁ hb₁ hu₁ = mAt u w₂ (hb₁.trans h₁₂) (hu₁.trans h₁₂) := by
    have hb₂ : b ≤ w₂ := hb₁.trans h₁₂
    have hu₂ : u ≤ w₂ := hu₁.trans h₁₂
    have hiA1 := h.other A hp hq hne' hu₁ d hd
    have hiA2 := h.other A hp hq hne' hu₂ d hd
    have hcompA : Arr.comp (v.redArr d ((F.slot A).rad q w₁ w₂)) (v.redArr d ((F.slot A).rad q u w₁)) =
        v.redArr d ((F.slot A).rad q u w₂) := by
      rw [← redArr_comp v d (by rw [((h.valid.slot A).rad q u w₁).tgt, ((h.valid.slot A).rad q w₁ w₂).src]),
          (h.slot_laws A).rad_comp q hu₁ h₁₂]
    have hcompB : Arr.comp (v.redArr d ((F.slot B).rad q w₁ w₂)) (v.redArr d ((F.slot B).rad q u w₁)) =
        v.redArr d ((F.slot B).rad q u w₂) := by
      rw [← redArr_comp v d (by rw [((h.valid.slot B).rad q u w₁).tgt, ((h.valid.slot B).rad q w₁ w₂).src]),
          (h.slot_laws B).rad_comp q hu₁ h₁₂]
    refine mono_cancel_l hiA2.mono
      (by rw [(mAt_on u w₁ hb₁ hu₁).tgt, src_redArr, ((h.valid.slot A).rad q u w₂).src])
      (by rw [(mAt_on u w₂ hb₂ hu₂).tgt, src_redArr, ((h.valid.slot A).rad q u w₂).src]) ?_
    have rhs : Arr.comp (v.redArr d ((F.slot A).rad q u w₂)) (mAt u w₂ hb₂ hu₂) =
        Arr.comp (mb w₂ hb₂) (v.redArr d ((F.slot B).rad q u w₂)) := by
      dsimp only [mAt]
      rw [← Arr.comp_assoc, comp_arrInv hiA2,
          Arr.id_comp (by rw [Arr.tgt_comp, (mb_on w₂ hb₂).tgt, tgt_redArr, ((h.valid.slot A).rad q u w₂).tgt])]
    have lhs : Arr.comp (v.redArr d ((F.slot A).rad q u w₂)) (mAt u w₁ hb₁ hu₁) =
        Arr.comp (mb w₂ hb₂) (v.redArr d ((F.slot B).rad q u w₂)) := by
      dsimp only [mAt]
      rw [← hcompA, Arr.comp_assoc, ← Arr.comp_assoc (v.redArr d ((F.slot A).rad q u w₁)),
          comp_arrInv hiA1,
          Arr.id_comp (by rw [Arr.tgt_comp, (mb_on w₁ hb₁).tgt, tgt_redArr, ((h.valid.slot A).rad q u w₁).tgt]),
          ← Arr.comp_assoc, ← mb_rad q hb₁ hb₂, Arr.comp_assoc, hcompB]
    exact lhs.trans rhs.symm
  have mAt_eq' (u w₁ w₂ : ℝ) (hb₁ : b ≤ w₁) (hu₁ : u ≤ w₁) (hb₂ : b ≤ w₂) (hu₂ : u ≤ w₂) :
      mAt u w₁ hb₁ hu₁ = mAt u w₂ hb₂ hu₂ := by
    rcases le_total w₁ w₂ with hle | hle
    · exact mAt_eq u w₁ w₂ hb₁ hu₁ hle
    · exact (mAt_eq u w₂ w₁ hb₂ hu₂ hle).symm
  let m (u : ℝ) : W.C.Arr := mAt u (max b u) (le_max_left b u) (le_max_right b u)
  refine ⟨m, ?_, ?_, ?_⟩
  · intro u; exact mAt_on u (max b u) (le_max_left b u) (le_max_right b u)
  · intro u
    let w := max b u
    have hbw : b ≤ w := le_max_left b u
    have huw : u ≤ w := le_max_right b u
    have hiA := h.other A hp hq hne' huw d hd
    refine mono_cancel_l hiA.mono
      (by rw [Arr.tgt_comp, (mAt_on u w hbw huw).tgt, src_redArr, ((h.valid.slot A).rad q u w).src])
      (by rw [tgt_redArr, (h.valid.eval A u).tgt, src_redArr, ((h.valid.slot A).rad q u w).src]) ?_
    dsimp only [m, mAt]
    rw [← Arr.comp_assoc, ← Arr.comp_assoc (v.redArr d ((F.slot A).rad q u w)),
        comp_arrInv hiA,
        Arr.id_comp (by rw [Arr.tgt_comp, (mb_on w hbw).tgt, tgt_redArr, ((h.valid.slot A).rad q u w).tgt]),
        Arr.comp_assoc, ← weakRF_eval_red_rad h p d B q u w, ← Arr.comp_assoc, mb_eval w hbw,
        weakRF_eval_red_rad h p d A q u w]
  · intro r s t
    by_cases hrs : r ∈ P ∧ s ≤ t
    · let δ := max (0 : ℝ) (b - s)
      have hδ0 : 0 ≤ δ := le_max_left _ _
      have hbs : b ≤ s + δ := by linarith [le_max_right (0 : ℝ) (b - s)]
      have hbt : b ≤ t + δ := by linarith [hrs.2]
      have hss : s ≤ s + δ := by linarith
      have htt : t ≤ t + δ := by linarith
      let s' := s + δ
      let t' := t + δ
      have hiAt := h.other A hp hq hne' htt d hd
      have hiAs := h.other A hp hq hne' hss d hd
      have hm_s : m s = mAt s s' hbs hss := mAt_eq' s (max b s) s' (le_max_left _ _) (le_max_right _ _) hbs hss
      have hm_t : m t = mAt t t' hbt htt := mAt_eq' t (max b t) t' (le_max_left _ _) (le_max_right _ _) hbt htt
      have hcommB : Arr.comp (v.redArr d ((F.slot B).rad q t t')) (v.redArr d ((F.slot B).rad r s t)) =
          Arr.comp (v.redArr d ((F.slot B).rad r s' t')) (v.redArr d ((F.slot B).rad q s s')) := by
        rw [← redArr_comp v d (by rw [((h.valid.slot B).rad r s t).tgt, ((h.valid.slot B).rad q t t').src]),
            ← redArr_comp v d (by rw [((h.valid.slot B).rad q s s').tgt, ((h.valid.slot B).rad r s' t').src])]
        exact congrArg (v.redArr d) ((h.slot_laws B).rad_comm r q (u := s) (v := t) (v' := s') (w := t') (by dsimp [s', t']; ring))
      have hcommA : Arr.comp (v.redArr d ((F.slot A).rad q t t')) (v.redArr d ((F.slot A).rad r s t)) =
          Arr.comp (v.redArr d ((F.slot A).rad r s' t')) (v.redArr d ((F.slot A).rad q s s')) := by
        rw [← redArr_comp v d (by rw [((h.valid.slot A).rad r s t).tgt, ((h.valid.slot A).rad q t t').src]),
            ← redArr_comp v d (by rw [((h.valid.slot A).rad q s s').tgt, ((h.valid.slot A).rad r s' t').src])]
        exact congrArg (v.redArr d) ((h.slot_laws A).rad_comm r q (u := s) (v := t) (v' := s') (w := t') (by dsimp [s', t']; ring))
      refine mono_cancel_l hiAt.mono
        (by rw [Arr.tgt_comp, (mAt_on t (max b t) (le_max_left b t) (le_max_right b t)).tgt, src_redArr, ((h.valid.slot A).rad q t t').src])
        (by rw [Arr.tgt_comp, tgt_redArr, ((h.valid.slot A).rad r s t).tgt, src_redArr, ((h.valid.slot A).rad q t t').src]) ?_
      rw [hm_t, hm_s]
      have lhs : Arr.comp (v.redArr d ((F.slot A).rad q t t'))
          (Arr.comp (mAt t t' hbt htt) (v.redArr d ((F.slot B).rad r s t))) =
          Arr.comp (mb t' hbt) (Arr.comp (v.redArr d ((F.slot B).rad q t t')) (v.redArr d ((F.slot B).rad r s t))) := by
        dsimp only [mAt]
        rw [← Arr.comp_assoc, ← Arr.comp_assoc (v.redArr d ((F.slot A).rad q t t')),
            comp_arrInv hiAt,
            Arr.id_comp (by rw [Arr.tgt_comp, (mb_on t' hbt).tgt, tgt_redArr, ((h.valid.slot A).rad q t t').tgt]),
            Arr.comp_assoc]
      have rhs : Arr.comp (v.redArr d ((F.slot A).rad q t t'))
          (Arr.comp (v.redArr d ((F.slot A).rad r s t)) (mAt s s' hbs hss)) =
          Arr.comp (v.redArr d ((F.slot A).rad r s' t'))
            (Arr.comp (mb s' hbs) (v.redArr d ((F.slot B).rad q s s'))) := by
        rw [← Arr.comp_assoc, hcommA, Arr.comp_assoc]
        congr 1
        dsimp only [mAt]
        rw [← Arr.comp_assoc, comp_arrInv hiAs,
            Arr.id_comp (by rw [Arr.tgt_comp, (mb_on s' hbs).tgt, tgt_redArr, ((h.valid.slot A).rad q s s').tgt])]
      rw [lhs, rhs, hcommB, ← Arr.comp_assoc, mb_rad r hbs hbt, Arr.comp_assoc]
    · rw [(h.slot_laws B).rad_zero hrs, (h.slot_laws A).rad_zero hrs]
      have hzB : v.redArr d ((F.S B s).zero (F.S B t)) = (v.red d (F.S B s)).zero (v.red d (F.S B t)) := by
        rw [Coh.Place.redArr, mul_zero_arr, Ob.src_id, Ob.tgt_id]; rfl
      have hzA : v.redArr d ((F.S A s).zero (F.S A t)) = (v.red d (F.S A s)).zero (v.red d (F.S A t)) := by
        rw [Coh.Place.redArr, mul_zero_arr, Ob.src_id, Ob.tgt_id]; rfl
      rw [hzB, hzA]
      refine Arr.ext
        (by rw [Arr.src_comp, Ob.src_zero, Arr.src_comp, (mAt_on s (max b s) (le_max_left b s) (le_max_right b s)).src])
        (by rw [Arr.tgt_comp, (mAt_on t (max b t) (le_max_left b t) (le_max_right b t)).tgt, Arr.tgt_comp, Ob.tgt_zero]) fun x => ?_
      rw [Arr.comp_apply, Ob.zero_apply, map_zero, Arr.comp_apply, Ob.zero_apply]

private theorem weakRF_cross_unique (h : F.PeriodRF P) {p : Nat.Primes} (hp : p ∈ P)
    {d : ℝ} (hd : 0 ≤ d) {B A : Box} {m : ℝ → W.C.Arr} (hm : F.IsCross p d B A m) :
    F.cross p d B A = m := by
  have ex : ∃ m, F.IsCross p d B A m := ⟨m, hm⟩
  rw [Table.cross, dite_eq_left ex]
  obtain ⟨q, hq, hne⟩ := P.exists_mem_ne p
  have hne' : p ≠ q := hne.symm
  let v := W.place (some p)
  funext u
  let w := max u (B.h * logPrime p)
  have huw : u ≤ w := le_max_left _ _
  have hbw : B.h * logPrime p ≤ w := le_max_right _ _
  have he : (v.redArr d (F.eval B w)).Epi := periodRF_localEpi_eval h hp hbw d hd
  have hiA := h.other A hp hq hne.symm huw d hd
  have hsame : ex.choose w = m w := epi_cancel_r he
    (by rw [(ex.choose_spec.on w).src, tgt_redArr, (h.valid.eval B w).tgt])
    (by rw [(hm.on w).src, tgt_redArr, (h.valid.eval B w).tgt])
    ((ex.choose_spec.eval w).trans (hm.eval w).symm)
  exact mono_cancel_l hiA.mono
    (by rw [(ex.choose_spec.on u).tgt, src_redArr, ((h.valid.slot A).rad q u w).src])
    (by rw [(hm.on u).tgt, src_redArr, ((h.valid.slot A).rad q u w).src])
    (by rw [← ex.choose_spec.rad q u w, ← hm.rad q u w, hsame])

theorem weakRF_isCross (h : F.WeakRF P) {p : Nat.Primes} (hp : p ∈ P)
    {d : ℝ} (hd : 0 ≤ d) {B A : Box} (x : Box.Cross p d B A) :
    F.IsCross p d B A (F.cross p d B A) := by
  have ex : ∃ m, F.IsCross p d B A m := by
    rcases box_cross_factor x with le | ⟨C, le, a⟩
    · refine ⟨fun w => (W.place (some p)).redArr d (F.res B A w),
        fun w => redArr_on _ (h.valid.res B A w),
        fun w => by rw [← redArr_comp _ d (by rw [(h.valid.eval B w).tgt, (h.valid.res B A w).src]), h.res_eval le],
        fun q s t => by rw [← redArr_comp _ d (by rw [((h.valid.slot B).rad q s t).tgt, (h.valid.res B A t).src]),
          ← redArr_comp _ d (by rw [(h.valid.res B A s).tgt, ((h.valid.slot A).rad q s t).src]), (h.res_hom B A).rad]⟩
    · obtain ⟨m, hm⟩ := weakRF_exists_isCross h.toPeriodRF hp hd (h.crossing hp hd a)
      refine ⟨fun w => Arr.comp (m w) ((W.place (some p)).redArr d (F.res B C w)),
        fun w => ⟨by rw [Arr.src_comp, src_redArr, (h.valid.res B C w).src],
          by rw [Arr.tgt_comp, (hm.on w).tgt]⟩,
        fun w => by rw [Arr.comp_assoc, ← redArr_comp _ d (by rw [(h.valid.eval B w).tgt, (h.valid.res B C w).src]),
          h.res_eval le, hm.eval],
        fun q s t => by
          rw [Arr.comp_assoc, ← redArr_comp _ d (by rw [((h.valid.slot B).rad q s t).tgt, (h.valid.res B C t).src]),
            (h.res_hom B C).rad, redArr_comp _ d (by rw [(h.valid.res B C s).tgt, ((h.valid.slot C).rad q s t).src]),
            ← Arr.comp_assoc, hm.rad, Arr.comp_assoc]⟩
  exact weakRF_cross_unique h.toPeriodRF hp hd ex.choose_spec ▸ ex.choose_spec

theorem weakRF_pay_cross (h : F.WeakRF P) {w : ℝ} {X : W.G.Cut} (hx : W.Reg (F.T w) X)
    {B A : Box} (le : X ≤ F.evalKer B w)
    {p : Nat.Primes} (hp : p ∈ P) {d : ℝ} (hd : 0 ≤ d) (c : Box.Cross p d B A) :
    d * len ((W.η.arr (F.eval A w)).map X) ≤
      cohTotalCutDefect W (W.place (some p)) (F.eval A w) X ⊥ := by
  let v := W.place (some p)
  have ev : v.Extended := W.extended (some p)
  have hspec_bot : ∀ B' : Box, v.spec d (F.S B' w) ⊥ = ⊥ := fun B' => by
    have hb := (bundle_reg_bot (h.bundle_S B' w)).toHost
    have hle := ev.spec_le hd hb
    have hc := ev.charge_spec hd hb
    rw [Cut.len_bot, mul_zero] at hc
    exact by_contra fun hn =>
      (charge_strict_mono_lt (tor_strict (tor_red v hd _)) hle
        (bot_le.lt_of_ne (Ne.symm hn))).ne' (hc.trans W.charge.zero.symm)
  have hzero : (W.η.arr (F.eval B w)).map X = ⊥ :=
    (Arr.map_eq_bot_iff (by rw [W.η.src_arr, (h.valid.eval B w).src]; exact hx.le)).mpr le
  have hvanish : (v.redArr d (F.eval B w)).map (v.spec d (F.T w) X) ≤ ⊥ := by
    have hm := ev.map_spec hd hx.toHost (bundle_reg_bot (h.bundle_S B w)).toHost
      (h.valid.eval B w) hzero.le
    rwa [hspec_bot B] at hm
  refine le_trans ?_ (cohCutDefect_le_total v (h.valid.eval A w) hx (bundle_reg_bot (h.bundle_S A w)) hd)
  rw [cohCutDefect_eq v d (h.valid.eval A w), W.place_weight, one_mul,
    ← (weakRF_isCross h hp hd c).eval w, Arr.map_comp, le_bot_iff.mp hvanish,
    Arr.map_bot, hspec_bot A, gap_eq]
  simp [Charge.gap]

theorem weakRF_eval_cutLoss_le (h : F.WeakRF P) {w : ℝ} {X : W.G.Cut} (hx : W.Reg (F.T w) X)
    (A : Box) :
    cohCutLoss W (F.eval A w) X ⊥ ≤
      -W.deg (F.T w) X + W.deg (F.S A w) ((W.η.arr (F.eval A w)).map X) := by
  rw [cohCutLoss_eq (h.valid.eval A w), sup_bot_eq, Arr.comap_bot,
    bundle_deg_bot (h.bundle_S A w)]
  have hk := (h.tape.neutral w).le (reg_inf hx (baseRF_reg_evalKer h.toBaseRF A w))
  change W.deg (F.T w) (X ⊓ (W.η.arr (F.eval A w)).ker) ≤ 0 at hk
  linarith

theorem weakRF_thin_cut (h : F.WeakRF P) {w : ℝ} (hw : 0 < w) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C : ℝ, ∀ A : Box, A.h < h₀ →
      ∀ Y : W.G.Cut, W.Reg (F.S A w) Y →
      W.deg (F.S A w) Y ≤ A.nuLo * (w * len Y + C * A.mass * (A.ell + A.allowance)) := by
  obtain ⟨p, hp⟩ := P.exists_mem
  obtain ⟨K, hK, hb⟩ := weakRF_bound_pos h
  have lp := SeedC07.logPrime_pos p
  have nn := rf_ρ_nonneg F
  let M := max w (logPrime p + K)
  have wM : w ≤ M := le_max_left ..
  have lM : logPrime p + K ≤ M := le_max_right ..
  refine ⟨w / logPrime p, by positivity, 2 * F.ρ * M, fun A ha Y hy => ?_⟩
  have hy_len : len Y ≤ F.ρ * A.mass := by
    rw [← h.rank_S A w]; exact len_mono hy.le
  have yn := Cut.len_nonneg Y
  have an := box_allowance_nonneg A
  have e : A.h * logPrime p + K * A.allowance ≤ A.allowance * M := calc
    A.h * logPrime p + K * A.allowance
        ≤ A.allowance * logPrime p + K * A.allowance := by gcongr; exact box_h_le_allowance A
    _ = A.allowance * (logPrime p + K) := by ring
    _ ≤ A.allowance * M := by gcongr
  have hnu : 0 ≤ A.nuLo := A.nuLo_pos.le
  have hell : 0 ≤ A.ell := A.ell_pos.le
  have hM : 0 ≤ M := hw.le.trans wM
  have hh0 : 0 ≤ A.h * logPrime p + K * A.allowance := by
    have := A.h_nonneg; positivity
  refine (sharpRF_deg_cut_le_period h.toSharpRF hp ((lt_div_iff₀ lp).mp ha).le hy).trans ?_
  calc
    W.d (F.S A (A.h * logPrime p)) + w * A.nuHi * len Y
        ≤ F.ρ * (2 * A.nuLo * A.mass) * (A.allowance * M) +
            w * (A.nuLo * (1 + 2 * A.ell)) * len Y := by
      refine add_le_add ?_ ?_
      · exact (hb A (A.h * logPrime p)).trans <|
          mul_le_mul (mul_le_mul_of_nonneg_left (box_vol_le_two_mul A) nn) e hh0
            (mul_nonneg nn (mul_nonneg (by positivity) A.mass_nonneg))
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (band_nuHi_lt A.band).le hw.le) yn
    _ = A.nuLo * (w * len Y + 2 * A.ell * w * len Y +
          2 * F.ρ * A.mass * A.allowance * M) := by ring
    _ ≤ A.nuLo * (w * len Y + 2 * A.ell * M * (F.ρ * A.mass) +
          2 * F.ρ * A.mass * A.allowance * M) := by
      have h1 : 2 * A.ell * w * len Y ≤ 2 * A.ell * M * len Y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left wM (by positivity)) yn
      have h2 : 2 * A.ell * M * len Y ≤ 2 * A.ell * M * (F.ρ * A.mass) :=
        mul_le_mul_of_nonneg_left hy_len (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) hnu
    _ = A.nuLo * (w * len Y + 2 * F.ρ * M * A.mass * (A.ell + A.allowance)) := by ring

open Classical in
private def mrPlaces (P : GoodSet) : Engine.Places Nat.Primes Unit where
  P := logPrime
  price p := if p ∈ P then pWeight p else 0
  step _ := id

private theorem mrWindows (P : GoodSet) : Engine.Windows (mrPlaces P) := by
  intro a b L U r h hr
  have lt : r < (U - L) * 1 := by simpa using hr
  filter_upwards [(logDensity_pWeight.tendsto_Icc h.le).eventually (le_mem_nhds lt),
    eventually_logWindow (s := Set.Icc L U) bddBelow_Icc P.eventually_mem] with X sum good
  refine ⟨logWindow X (Set.Icc L U), ?_, ?_⟩
  · intro p hp
    obtain ⟨l, u⟩ := (mem_logWindow bddAbove_Icc).mp hp
    exact ⟨Subsingleton.elim .., ⟨by dsimp [mrPlaces]; linarith, by dsimp [mrPlaces]; linarith⟩⟩
  · refine sum.trans ?_
    exact (Finset.sum_congr rfl fun p hp => by dsimp [mrPlaces]; rw [ite_eq_left (good p hp)]).le

private structure MRSpace (F : W.C.RF) (w : ℝ) where
  val : W.G.Cut
  le : val ≤ (W.η.ob (F.T w)).full

private instance (F : W.C.RF) (w : ℝ) : SemilatticeSup (MRSpace F w) where
  le a b := b.val ≤ a.val
  le_refl _ := le_rfl
  le_trans _ _ _ h1 h2 := h2.trans h1
  le_antisymm a b h1 h2 := by cases a; cases b; congr; exact le_antisymm h2 h1
  sup a b := ⟨a.val ⊓ b.val, inf_le_left.trans a.le⟩
  le_sup_left _ _ := inf_le_left
  le_sup_right _ _ := inf_le_right
  sup_le _ _ _ h1 h2 := le_inf h1 h2

private instance (F : W.C.RF) (w : ℝ) : OrderBot (MRSpace F w) where
  bot := ⟨(W.η.ob (F.T w)).full, le_rfl⟩
  bot_le a := a.le

private def mrSize (F : W.C.RF) (w : ℝ) (x : MRSpace F w) : ℝ := W.r (F.T w) - len x.val

private def mrPkt (h : F.WeakRF P) (w : ℝ) (A : Box) (_ : Unit) : MRSpace F w :=
  ⟨F.evalKer A w, (baseRF_reg_evalKer h.toBaseRF A w).le⟩

private theorem mrSpanVal (h : F.WeakRF P) (w : ℝ) {ι : Type} [Fintype ι]
    (B : ι → Box) (b : ι → Unit) :
    (Finset.univ.sup fun i => mrPkt h w (B i) (b i)).val = (W.η.arr (F.joint B w)).ker := by
  have hval_eq : ∀ s : Finset ι, ∀ U : W.G.Cut,
      U ≤ (s.sup fun i => mrPkt h w (B i) (b i)).val ↔
        U ≤ (W.η.ob (F.T w)).full ∧ ∀ i ∈ s, U ≤ F.evalKer (B i) w := by
    classical
    intro s U
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      change U ≤ (W.η.ob (F.T w)).full ↔ _
      simp
    | @insert a s _ ih =>
      rw [Finset.sup_insert]
      change U ≤ (mrPkt h w (B a) (b a)).val ⊓ (s.sup fun i => mrPkt h w (B i) (b i)).val ↔ _
      rw [le_inf_iff, ih]
      change (U ≤ F.evalKer (B a) w ∧ U ≤ (W.η.ob (F.T w)).full ∧ ∀ i ∈ s, U ≤ F.evalKer (B i) w) ↔ _
      constructor
      · rintro ⟨ha, hU, hs⟩
        exact ⟨hU, fun i hi => (Finset.mem_insert.mp hi).elim (fun e => e ▸ ha) (hs i)⟩
      · rintro ⟨hU, hall⟩
        exact ⟨hall a (Finset.mem_insert_self a s), hU, fun i hi => hall i (Finset.mem_insert_of_mem hi)⟩
  let st := stackMap W.η (F.slots B w)
  have hf_on : ∀ j, Arr.On (W.η.arr (F.eval (B j) w)) (W.η.ob (F.T w)) (st.part j) := fun j =>
    ⟨by rw [W.η.src_arr, (h.valid.eval (B j) w).src],
     by rw [W.η.tgt_arr, (h.valid.eval (B j) w).tgt]; rfl⟩
  have hj_eq : W.η.arr (F.joint B w) = st.lift (W.η.ob (F.T w)) (fun i => W.η.arr (F.eval (B i) w)) :=
    arr_lift_mapT W.η (F.slots B w) (fun i => h.valid.eval (B i) w)
  have hker_iff : ∀ U : W.G.Cut, U ≤ (W.η.arr (F.joint B w)).ker ↔
      U ≤ (W.η.ob (F.T w)).full ∧ ∀ i, U ≤ F.evalKer (B i) w := by
    intro U
    rw [hj_eq]
    constructor
    · intro hle
      have hU : U ≤ (W.η.ob (F.T w)).full :=
        hle.trans ((st.lift (W.η.ob (F.T w)) _).ker_le_full)
      refine ⟨hU, fun i x hx => Arr.mem_ker.mpr ⟨by rw [W.η.src_arr, (h.valid.eval (B i) w).src]; exact hU hx, ?_⟩⟩
      have h0 := (Arr.mem_ker.mp (hle hx)).2
      have hpr := congrArg (st.pr i) h0
      rwa [map_zero, stack_pr_lift_apply st hf_on i] at hpr
    · rintro ⟨hU, hall⟩ x hx
      refine Arr.mem_ker.mpr ⟨hU hx, ?_⟩
      have hmem : (st.lift (W.η.ob (F.T w)) (fun i => W.η.arr (F.eval (B i) w))) x ∈ st.total.full :=
        (st.lift (W.η.ob (F.T w)) _).apply_mem x
      exact stack_el_ext st hmem (Cut.zero_mem _) fun i => by
        rw [map_zero, stack_pr_lift_apply st hf_on i]
        exact (Arr.mem_ker.mp (hall i hx)).2
  refine le_antisymm ?_ ?_
  · rw [hker_iff]
    obtain ⟨hU, hs⟩ := (hval_eq Finset.univ _).mp le_rfl
    exact ⟨hU, fun i => hs i (Finset.mem_univ i)⟩
  · rw [hval_eq]
    obtain ⟨hU, hs⟩ := (hker_iff _).mp le_rfl
    exact ⟨hU, fun i _ => hs i⟩

private theorem mrSpanSize (h : F.WeakRF P) (w : ℝ) {ι : Type} [Fintype ι]
    (B : ι → Box) (b : ι → Unit) :
    mrSize F w (Finset.univ.sup fun i => mrPkt h w (B i) (b i)) =
      len (W.η.arr (F.joint B w)) := by
  rw [mrSize, mrSpanVal h w B b, sub_eq_iff_eq_add, len_add_ker,
    W.η.src_arr, (F.joint_on B w).src]
  rfl

private theorem mrPaid (h : F.WeakRF P) {w : ℝ} (hw : 0 < w) :
    Engine.Paid (mrPlaces P) F.ρ w (mrSize F w) (mrPkt h w) where
  rho_nonneg := rf_ρ_nonneg F
  width_pos := hw
  bot := sub_self _
  mono _ _ e := sub_le_sub_left (len_mono e) _
  diminishing x y z e := by
    have hgain (a b : MRSpace F w) :
        mrSize F w (a ⊔ b) - mrSize F w b = gap b.val a.val := by
      have hval : (a ⊔ b).val = b.val ⊓ a.val := inf_comm a.val b.val
      rw [mrSize, mrSize, hval, gap_eq]
      ring
    rw [hgain, hgain, gap_eq_sup, gap_eq_sup]
    exact sub_le_sub (len_mono (sup_le_sup e le_rfl)) le_rfl
  bound x := by
    rw [mrSize, h.rank_T, max_eq_left hw.le]
    simpa using sub_le_self (F.ρ * w) (Cut.len_nonneg x.val)
  packet_le A a := by
    let f := W.η.arr (F.eval A w)
    have hsrc : f.src = W.η.ob (F.T w) := by rw [W.η.src_arr, (h.valid.eval A w).src]
    have htgt : f.tgt = W.η.ob (F.S A w) := by rw [W.η.tgt_arr, (h.valid.eval A w).tgt]
    change W.r (F.T w) - len f.ker ≤ F.ρ * A.mass
    rw [Coh.r, ← hsrc, ← len_add_ker f, add_sub_cancel_right, ← h.rank_S A w, Coh.r, ← htgt]
    exact len_le_tgt f
  periods r := by
    obtain ⟨p, hp, hgt⟩ := (P.eventually_mem.and
      (tendsto_logPrime.eventually (eventually_ge_atTop r))).exists
    refine ⟨logPrime p, hgt, fun x κ _ f part => ?_⟩
    let B i := (f i).box (w / logPrime p)
    have hp' := SeedC07.logPrime_pos p
    have pr : Box.Period p (w / logPrime p) B :=
      ⟨⟨x, part⟩, fun _ => max_eq_left (by positivity)⟩
    have iso := periodRF_iso_period h.toPeriodRF hp pr
    rw [div_mul_cancel₀ _ hp'.ne'] at iso
    have hsup_unit : (Finset.univ.sup fun q : κ × Unit => mrPkt h w (B q.1) q.2) =
        Finset.univ.sup fun i => mrPkt h w (B i) () :=
      le_antisymm
        (Finset.sup_le fun q _ => Finset.le_sup (f := fun i => mrPkt h w (B i) ()) (Finset.mem_univ q.1))
        (Finset.sup_le fun i _ => Finset.le_sup (f := fun q : κ × Unit => mrPkt h w (B q.1) q.2) (Finset.mem_univ (i, ())))
    rw [hsup_unit, mrSpanSize h w B (fun _ => ()), mono_len_eq iso.mono,
      W.η.src_arr, (F.joint_on B w).src]
    change W.r (F.T w) = _
    rw [h.rank_T, max_eq_left hw.le]
    simp
  pays {ι} _ B b := by
    let Y := Finset.univ.sup fun i => mrPkt h w (B i) (b i)
    have hy : W.Reg (F.T w) Y.val := by
      change W.Reg (F.T w) (Finset.univ.sup fun i => mrPkt h w (B i) (b i)).val
      rw [mrSpanVal]
      exact bundle_reg_ker (h.bundle_T w) (by rw [(F.joint_on B w).src])
    obtain ⟨h₀, pos, C, thin⟩ := weakRF_thin_cut h hw
    refine ⟨h₀, pos, C, -W.deg (F.T w) Y.val, fun A a hA s H matchings => ?_⟩
    have hgain_eq : mrSize F w (mrPkt h w A a ⊔ Y) - mrSize F w Y =
        len ((W.η.arr (F.eval A w)).map Y.val) := by
      have hg : mrSize F w (mrPkt h w A a ⊔ Y) - mrSize F w Y = gap Y.val (mrPkt h w A a).val := by
        have hval : (mrPkt h w A a ⊔ Y).val = Y.val ⊓ (mrPkt h w A a).val := inf_comm _ _
        rw [mrSize, mrSize, hval, gap_eq]
        ring
      rw [hg, len_map_eq_gap (by rw [W.η.src_arr, (h.valid.eval A w).src]; exact hy.le)]
      rfl
    dsimp only
    rw [hgain_eq, Finset.mul_sum]
    refine le_trans ?_ ((weakRF_eval_cutLoss_le h hy A).trans
      (add_le_add le_rfl (thin A hA _ (reg_map hy (h.bundle_S A w) (h.valid.eval A w)))))
    have cop : Pairwise fun p q : Nat.Primes => (W.place (some p)).Coprime (W.place (some q)) :=
      fun _ _ hne => W.coprime fun he => hne (Option.some.inj he)
    refine le_trans (Finset.sum_le_sum fun p hp => ?_)
      (sum_cohTotalCutDefect_le (fun p : Nat.Primes => W.place (some p)) cop
        (h.valid.eval A w) hy (bundle_reg_bot (h.bundle_S A w)) s)
    by_cases good : p ∈ P
    · obtain ⟨i, ⟨cross, lt, _⟩, hei⟩ := matchings p hp
      have incl : Y.val ≤ F.evalKer (B i) w :=
        Finset.le_sup (f := fun j => mrPkt h w (B j) (b j)) (Finset.mem_univ i)
      refine le_trans ?_ (weakRF_pay_cross h hy incl good (boxWindowDepth_nonneg lt.le p)
        (box_cross_window lt.le (mem_boxWindow.mpr cross)))
      rw [hei, show (mrPlaces P).price p = pWeight p by dsimp [mrPlaces]; rw [ite_eq_left good], boxWindowDepth]
      exact le_of_eq (by ring)
    · rw [show (mrPlaces P).price p = 0 by dsimp [mrPlaces]; rw [ite_eq_right good], mul_zero, mul_zero]
      exact cohTotalCutDefect_nonneg (W.place (some p)) (h.valid.eval A w) hy
        (bundle_reg_bot (h.bundle_S A w))

/-- Local replacement for `Table.MaxEval` (avoiding unimported `C04Exact2`). -/
structure MyMaxEval (F : W.C.RF) : Prop where
  joint_epi {w : ℝ} {ι : Type} [Fintype ι] {B : ι → Box}
      (disj : Pairwise fun i j => (B i).band.Disj (B j).band)
      (hw : ∑ i, (B i).mass ≤ w) :
    (W.η.arr (F.joint B w)).Epi
  joint_mono {w : ℝ} {ι : Type} [Fintype ι] {B : ι → Box}
      (disj : Pairwise fun i j => (B i).band.Disj (B j).band)
      (hw : w ≤ ∑ i, (B i).mass) :
    (W.η.arr (F.joint B w)).Mono
  eval_epi {B : Box} {w : ℝ} (hw : B.mass ≤ w) :
    (W.η.arr (F.eval B w)).Epi
  eval_mono {B : Box} {w : ℝ} (hw : w ≤ B.mass) :
    (W.η.arr (F.eval B w)).Mono

theorem weakRF_maxEval (h : F.WeakRF P) : MyMaxEval F := by
  have jlen : ∀ {w : ℝ} {ι : Type} [Fintype ι] {B : ι → Box},
      Pairwise (fun i j => (B i).band.Disj (B j).band) →
      len (W.η.arr (F.joint B w)) = F.ρ * min (max w 0) (∑ i, (B i).mass) := by
    intro w ι _ B disj
    rcases le_or_gt w 0 with hw | hw
    · have hi := len_le_src (W.η.arr (F.joint B w))
      have hrT : (W.η.ob (F.T w)).rk = 0 := by
        change W.r (F.T w) = 0; rw [h.rank_T, max_eq_right hw, mul_zero]
      rw [W.η.src_arr, (F.joint_on B w).src, hrT] at hi
      rw [max_eq_right hw, min_eq_left (Finset.sum_nonneg fun _ _ => Box.mass_nonneg _), mul_zero]
      exact le_antisymm hi (Cut.len_nonneg _)
    · rw [← mrSpanSize h w B (fun _ => ()), max_eq_left hw.le]
      simpa using engineThm.full (mrWindows P) (mrPaid h hw) B (fun _ => ())
        (fun _ _ ne _ => disj ne)
  have jepi : ∀ {w : ℝ} {ι : Type} [Fintype ι] {B : ι → Box},
      Pairwise (fun i j => (B i).band.Disj (B j).band) →
      ∑ i, (B i).mass ≤ w → (W.η.arr (F.joint B w)).Epi := by
    intro w ι _ B disj hw
    rw [epi_iff_len, jlen disj, min_eq_right (hw.trans (le_max_left ..)),
      W.η.tgt_arr, (F.joint_on B w).tgt]
    exact (baseRF_rank_slots h.toBaseRF B w).symm
  have jmono : ∀ {w : ℝ} {ι : Type} [Fintype ι] {B : ι → Box},
      Pairwise (fun i j => (B i).band.Disj (B j).band) →
      w ≤ ∑ i, (B i).mass → (W.η.arr (F.joint B w)).Mono := by
    intro w ι _ B disj hw
    rw [mono_iff_len, jlen disj,
      min_eq_left (max_le hw (Finset.sum_nonneg fun _ _ => Box.mass_nonneg _)),
      W.η.src_arr, (F.joint_on B w).src]
    exact (h.rank_T w).symm
  refine ⟨jepi, jmono, ?_, ?_⟩
  · intro B w hw
    have he := jepi (w := w) (B := fun _ : Unit => B) (by simp [Pairwise]) (by simpa)
    have hpr : Arr.comp ((F.slots (fun _ : Unit => B) w).pr ()) (F.joint (fun _ : Unit => B) w) = F.eval B w :=
      stack_pr_lift (F.slots (fun _ : Unit => B) w) (fun _ => h.valid.eval B w) ()
    have hpr_epi : (W.η.arr ((F.slots (fun _ : Unit => B) w).pr ())).Epi := by
      refine epi_of_right_inv (g := W.η.arr ((F.slots (fun _ : Unit => B) w).inc ())) ?_
      rw [← arr_compT W.η (by rw [((F.slots (fun _ : Unit => B) w).inc_on ()).tgt, ((F.slots (fun _ : Unit => B) w).pr_on ()).src]),
        (F.slots (fun _ : Unit => B) w).pr_inc (), arr_idT W.η, W.η.tgt_arr, ((F.slots (fun _ : Unit => B) w).pr_on ()).tgt]
    rw [← hpr, arr_compT W.η (by rw [(F.joint_on _ w).tgt, ((F.slots (fun _ : Unit => B) w).pr_on ()).src])]
    exact hpr_epi.comp he (by rw [W.η.tgt_arr, W.η.src_arr, (F.joint_on _ w).tgt, ((F.slots (fun _ : Unit => B) w).pr_on ()).src])
  · intro B w hw
    have hm := jmono (w := w) (B := fun _ : Unit => B) (by simp [Pairwise]) (by simpa)
    rw [Arr.Mono, ← le_bot_iff, ← hm.ker]
    let st := stackMap W.η (F.slots (fun _ : Unit => B) w)
    have hf_on : ∀ j : Unit, Arr.On (W.η.arr (F.eval B w)) (W.η.ob (F.T w)) (st.part j) := fun _ =>
      ⟨by rw [W.η.src_arr, (h.valid.eval B w).src],
       by rw [W.η.tgt_arr, (h.valid.eval B w).tgt]; rfl⟩
    intro x hx
    refine Arr.mem_ker.mpr ⟨by rw [W.η.src_arr, (F.joint_on _ w).src]; exact (baseRF_reg_evalKer h.toBaseRF B w).le hx, ?_⟩
    rw [Table.joint, arr_lift_mapT W.η _ (fun _ => h.valid.eval B w)]
    have hmem : (st.lift (W.η.ob (F.T w)) (fun _ => W.η.arr (F.eval B w))) x ∈ st.total.full :=
      (st.lift (W.η.ob (F.T w)) _).apply_mem x
    exact stack_el_ext st hmem (Cut.zero_mem _) fun _ => by
      rw [map_zero, stack_pr_lift_apply st hf_on ()]
      exact (Arr.mem_ker.mp hx).2

end SlotTheoryLocal

end Conjectures.Bsd.ClosureC07KernelAux
