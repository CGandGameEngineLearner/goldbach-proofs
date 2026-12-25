import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M01Bertini
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M02Bertini
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M03Bertini
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M05CI
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M06CI
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M07CI
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M14PktStandard
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.SecN
import Conjectures.Bsd.ShaAvCoarsePoincareDescent.M04PoincareDescent

/-!
SPDX-License-Identifier: Apache-2.0
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2

Port of PV/Biforms, PV/Compact, AV/Linear, and Seed/Index/{Linear,Range,Cells,Translates,Small}
to supply IndexTheory for BlockS3VolMajSpan.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.IndexMod

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvApproxP257GlueStageTwo
open Module

abbrev S2PV := Conjectures.Bsd.ShaAvCoarseV1.SAV.PV

/-! ## Forms on Segre products (PV.Biforms) -/

def precomp {α β : Type*} (f : α → β) : (β → ℂ) →ₐ[ℂ] (α → ℂ) :=
  AlgHom.pi fun x => Pi.evalAlgHom ℂ (fun _ => ℂ) (f x)

theorem forms_prod (X Y : SAV.PV) (d : ℕ) :
    (X.prod Y).forms d =
      ((X.forms d).map (precomp Prod.fst).toLinearMap *
        (Y.forms d).map (precomp Prod.snd).toLinearMap :
        Submodule ℂ (X.pts × Y.pts → ℂ)) := by
  rw [← Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.forms_pow (X.prod Y) d,
    ← Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.forms_pow X d,
    ← Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.forms_pow Y d,
    Submodule.map_pow, Submodule.map_pow, ← mul_pow]
  congr 1
  rw [Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.forms_one (X.prod Y),
    Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.forms_one X,
    Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.forms_one Y,
    Submodule.map_span, Submodule.map_span, Submodule.span_mul_span]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨ij, rfl⟩
    exact ⟨_, ⟨_, ⟨(ofLex ij).1, rfl⟩, rfl⟩, _, ⟨_, ⟨(ofLex ij).2, rfl⟩, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, _, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
    exact ⟨toLex (i, j), rfl⟩

theorem prod_mem (X Y : SAV.PV) {d : ℕ} {f : X.pts → ℂ} {g : Y.pts → ℂ}
    (hf : f ∈ X.forms d) (hg : g ∈ Y.forms d) :
    (fun z : X.pts × Y.pts => f z.1 * g z.2) ∈ (X.prod Y).forms d := by
  rw [forms_prod X Y]
  exact Submodule.mul_mem_mul (Submodule.mem_map.mpr ⟨_, hf, rfl⟩)
    (Submodule.mem_map.mpr ⟨_, hg, rfl⟩)

theorem prod_induction (X Y : SAV.PV) {d : ℕ} {p : X.pts × Y.pts → ℂ}
    (hp : p ∈ (X.prod Y).forms d)
    {P : (X.pts × Y.pts → ℂ) → Prop}
    (hprod : ∀ f ∈ X.forms d, ∀ g ∈ Y.forms d, P (fun z => f z.1 * g z.2))
    (hadd : ∀ f g, P f → P g → P (f + g)) :
    P p := by
  rw [forms_prod X Y] at hp
  refine Submodule.mul_induction_on hp ?_ hadd
  rintro _ ⟨_, hf, rfl⟩ _ ⟨_, hg, rfl⟩
  exact hprod _ hf _ hg

theorem restrict_left_mem (X Y : SAV.PV) {d : ℕ} {p : X.pts × Y.pts → ℂ}
    (hp : p ∈ (X.prod Y).forms d) (y : Y.pts) :
    (fun x => p (x, y)) ∈ X.forms d := by
  refine prod_induction X Y hp (P := fun p => (fun x => p (x, y)) ∈ X.forms d)
    (fun f hf g _ => ?_) (fun _ _ => Submodule.add_mem _)
  change (fun x => f x * g y) ∈ _
  simp_rw [mul_comm _ (g y)]
  exact Submodule.smul_mem _ _ hf

theorem restrict_right_mem (X Y : SAV.PV) {d : ℕ} {p : X.pts × Y.pts → ℂ}
    (hp : p ∈ (X.prod Y).forms d) (x : X.pts) :
    (fun y => p (x, y)) ∈ Y.forms d :=
  prod_induction X Y hp (P := fun p => (fun y => p (x, y)) ∈ Y.forms d)
    (fun f _ _ hg => Submodule.smul_mem _ (f x) hg)
    (fun _ _ => Submodule.add_mem _)

/-! ## Compactness and uniform presentations (PV.Compact) -/

theorem pv_noetherian (X : SAV.PV) : @TopologicalSpace.NoetherianSpace X.pts X.top := by
  letI := X.top
  let I (U : TopologicalSpace.Opens X.pts) : Ideal (MvPolynomial X.ι ℂ) :=
    ⨅ x ∉ U, RingHom.ker (MvPolynomial.eval (X.coord x))
  have mem {U : TopologicalSpace.Opens X.pts} {p} :
      p ∈ I U ↔ ∀ x ∉ U, X.ev p x = 0 := by
    simp only [I, Ideal.mem_iInf, RingHom.mem_ker, SAV.PV.ev, AlgHom.pi_apply, Pi.evalAlgHom_apply, MvPolynomial.aeval_eq_eval]
  have le (U V : TopologicalSpace.Opens X.pts) : I U ≤ I V ↔ U ≤ V := by
    constructor
    · intro h x hx
      by_contra hn
      obtain ⟨d, f, hf, hnz, hsub⟩ :=
        (Conjectures.Bsd.ShaAvApproxBaseV1.PVH.mem_nhds X).mp (U.isOpen.mem_nhds hx)
      obtain ⟨p, -, rfl⟩ := hf
      exact hnz (mem.mp (h (mem.mpr (fun _ hy => not_not.mp fun nz => hy (hsub nz)))) _ hn)
    · intro h p hp
      exact mem.mpr fun _ hx => mem.mp hp _ (mt (@h _) hx)
  exact StrictMono.wellFoundedGT (f := I) (by
    intro U V h
    rwa [lt_iff_le_not_ge, le, le, ← lt_iff_le_not_ge])

theorem presents_isOpen_support {X Y : SAV.PV} {φ : X.pts → Y.pts} {d : ℕ} {g : X.pts → ℂ}
    (h : Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Presents X Y φ d g) :
    @IsOpen X.pts X.top (Function.support g) := by
  letI := X.top
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hmem := h (Y.lead (φ x))
  have hopen := Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.isOpen_support X hmem
  have hne : g x * Y.coord (φ x) (Y.lead (φ x)) ≠ 0 := by
    rw [Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.coord_lead, mul_one]
    exact hx
  exact Filter.mem_of_superset (hopen.mem_nhds hne) fun _ hy => (mul_ne_zero_iff.mp hy).1

theorem reg_uniform {X Y : SAV.PV} {φ : X.pts → Y.pts} (h : X.Reg Y φ) :
    ∃ d > 0, ∀ x, ∃ g, g x ≠ 0 ∧
      Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Presents X Y φ d g := by
  letI := X.top
  haveI := pv_noetherian X
  haveI : CompactSpace X.pts := TopologicalSpace.NoetherianSpace.compactSpace X.pts
  let U (d : ℕ) := {x | ∃ g, g x ≠ 0 ∧
    Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Presents X Y φ d g}
  have ho (d : ℕ) : IsOpen (U d) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨g, hx, hg⟩
    exact Filter.mem_of_superset ((presents_isOpen_support hg).mem_nhds hx)
      fun _ hy => ⟨g, hy, hg⟩
  have mono : Monotone U := by
    apply monotone_nat_of_le_succ
    rintro d x ⟨g, hx, hg⟩
    refine ⟨g * X.var (X.lead x), ?_, fun j => ?_⟩
    · change g x * X.coord x (X.lead x) ≠ 0
      rw [Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.coord_lead, mul_one]
      exact hx
    · have hm := Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.mul_mem X
        (hg j) (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.var_mem X (X.lead x))
      convert hm using 1
      funext y
      change g y * X.var (X.lead x) y * Y.coord (φ y) j =
        (g y * Y.coord (φ y) j) * X.var (X.lead x) y
      ring
  obtain ⟨d, hd⟩ := isCompact_univ.elim_directed_cover U ho
    (fun x _ => Set.mem_iUnion.mpr (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Reg.presents h x))
    mono.directed_le
  exact ⟨d + 1, d.succ_pos, fun x => mono (Nat.le_succ _) (hd (Set.mem_univ x))⟩

/-! ## Equivariant bases on spaces of forms (AV.Linear) -/

theorem exists_stable_basis {X : SAV.PV} {d : ℕ} {V : Submodule ℂ (X.pts → ℂ)}
    (hv : V ≤ X.forms d) :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V, ∀ g, X.Stable g →
      (∀ f ∈ V, Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.gal X g f ∈ V) → ∀ i x, (b i).val (X.act g x) = g ((b i).val x) := by
  haveI : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le hv
  let p := (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.polyLinear X d).comp
    (Submodule.inclusion hv)
  have ep (v : V) : X.ev (p v) = v.val :=
    Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.ev_poly (hv v.prop)
  have hsep (v : V) (h : ∀ m, (p v).coeff m = 0) : v = 0 := by
    have : p v = 0 := MvPolynomial.ext _ _ fun i => h i
    exact Subtype.ext (by rw [← ep, this, map_zero]; rfl)
  obtain ⟨b, hb⟩ := Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.exists_fixed_basis
    (fun m => (MvPolynomial.lcoeff ℂ m).comp p) hsep
  refine ⟨b, fun g hg hgv i =>
    (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Stable.gal_eq_iff hg).mp ?_⟩
  have lift (v : V) : ∃ w, ∀ m, (p w).coeff m = g ((p v).coeff m) := by
    refine ⟨⟨_, hgv _ v.prop⟩, fun m => ?_⟩
    exact (congrArg (fun q => AddMonoidAlgebra.coeff q m)
      (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Stable.poly_gal hg (hv v.prop))).trans
      (MvPolynomial.coeff_map ..)
  rw [← ep, Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Stable.gal_ev hg]
  exact congrArg X.ev (MvPolynomial.ext _ _ fun m => (MvPolynomial.coeff_map ..).trans (hb g lift i m))

theorem exists_forms_basis (X : SAV.PV) (d : ℕ) :
    ∃ b : Basis (Fin (finrank ℂ (X.forms d))) ℂ (X.forms d),
      ∀ i g, X.Stable g → ∀ x, (b i).val (X.act g x) = g ((b i).val x) := by
  obtain ⟨b, hb⟩ := exists_stable_basis (le_refl (X.forms d))
  exact ⟨b, fun i g hg =>
    hb g hg (fun _ hf => Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Stable.gal_mem hg hf) i⟩

/-! ## Columns of function values (Seed.Index.Linear) -/

section Linear

variable {k V ι δ : Type*} [Field k] [AddCommGroup V] [Module k V] (b : Basis ι k V)

def signature (ev : V →ₗ[k] δ → k) : Set (Set ι) :=
  {I | LinearIndepOn k (ev ∘ b) I}

def minor [Fintype ι] [DecidableEq ι] (ev : V →ₗ[k] δ → k)
    (s : ι → δ) (v : ι → V) : k :=
  (Matrix.of fun i j => ev (v j) (s i)).det

lemma mem_signature {ev : V →ₗ[k] δ → k} {I : Set ι} [Fintype I] [DecidableEq I] :
    I ∈ signature b ev ↔ ∃ s : I → δ, minor ev s (I.restrict b) ≠ 0 :=
  Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.Polar.eval_minor_test _

lemma exists_coeff {ev : V →ₗ[k] δ → k} {I : Set ι} [Fintype I]
    (hI : Maximal (· ∈ signature b ev) I) (f : V) :
    ∃ q : I → k, (∑ i, q i • ev (b i)) = ev f ∧ (q = 0 ↔ ev f = 0) := by
  set v := ev ∘ b
  have indep : LinearIndepOn k v I := hI.1
  have all : ⊤ ≤ (Submodule.span k (v '' I)).comap ev := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change v i ∈ Submodule.span _ _
    by_contra hi
    exact hi (Submodule.subset_span (Set.mem_image_of_mem v
      (hI.2 (indep.insert hi) (Set.subset_insert _ _) (Set.mem_insert _ _))))
  have hf : ev f ∈ Submodule.span k (v '' I) := all Submodule.mem_top
  rw [Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun] at hf
  obtain ⟨q, hq⟩ := hf
  refine ⟨q, hq, ?_, fun h => funext (Fintype.linearIndependent_iff.mp indep q (hq.trans h))⟩
  rintro rfl
  rw [← hq]
  simp

lemma signature_subset {ev ev' : V →ₗ[k] δ → k} [Finite ι] (φ : k →+* k)
    (h : ∀ s, ∃ s', ∀ j, ev' (b j) s' = φ (ev (b j) s)) :
    signature b ev ⊆ signature b ev' := by
  classical
  intro I hI
  letI := Fintype.ofFinite I
  obtain ⟨s, hs⟩ := (mem_signature b).mp hI
  choose t ht using fun i => h (s i)
  refine (mem_signature b).mpr ⟨t, ?_⟩
  convert (map_ne_zero φ).mpr hs using 1
  unfold minor
  rw [φ.map_det]
  congr 1
  ext i j
  exact ht i j

lemma minor_update [Fintype ι] [DecidableEq ι] {ev : V →ₗ[k] δ → k}
    (s : ι → δ) {v : ι → V} {q : ι → k} {f : V}
    (h : ∑ i, q i • ev (v i) = ev f) (j : ι) :
    minor ev s (Function.update v j f) = q j * minor ev s v := by
  unfold minor
  rw [← smul_eq_mul, ← Matrix.det_updateCol_sum]
  congr 1
  ext a i
  rw [Matrix.of_apply, Function.update_apply, Matrix.updateCol_apply]
  split
  · rw [← h, Finset.sum_apply]
    rfl
  · rfl

end Linear

/-! ## Interpolation on projective sets (Seed.Index.Range) -/

section Range

private lemma value_count {k A V ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (e : A → Dual k V) (q : A → ι → k)
    (he : ∀ x, ∃ v, e x v ≠ 0)
    (hmul : ∀ i v, ∃ w, ∀ x, e x w = q x i * e x v) :
    (Set.range q).Finite ∧ (Set.range q).ncard ≤ finrank k V := by
  classical
  choose x hx using fun t : Set.range q => t.property
  have li : LinearIndependent k (fun t => e (x t)) := by
    rw [linearIndependent_iff']
    intro s c h t ht
    have sep (s : Finset (Set.range q)) (hne : t ∉ s) :
        ∃ v, e (x t) v ≠ 0 ∧ ∀ u ∈ s, e (x u) v = 0 := by
      induction s using Finset.induction with
      | empty => simpa using he (x t)
      | @insert u s _ ih =>
        obtain ⟨v, h₁, h₂⟩ := ih (fun h => hne (Finset.mem_insert_of_mem h))
        have : q (x t) ≠ q (x u) := by
          rw [hx, hx]
          exact fun h => hne ((Subtype.ext h).symm ▸ Finset.mem_insert_self u s)
        obtain ⟨i, hi⟩ := Function.ne_iff.mp this
        obtain ⟨w, hw⟩ := hmul i v
        refine ⟨w - q (x u) i • v, ?_, ?_⟩
        · rw [map_sub, map_smul, hw, smul_eq_mul, ← sub_mul]
          exact mul_ne_zero (sub_ne_zero_of_ne hi) h₁
        · intro u' hu'
          rcases Finset.mem_insert.mp hu' with rfl | h
          · simp [hw]
          · simp [hw, h₂ _ h]
    obtain ⟨v, h₁, h₂⟩ := sep (s.erase t) (Finset.notMem_erase _ _)
    have hv := LinearMap.congr_fun h v
    rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem t ht] at hv
    · exact (mul_eq_zero.mp hv).resolve_right h₁
    · intro u hu hne
      simp [h₂ _ (Finset.mem_erase.mpr ⟨hne, hu⟩)]
  haveI := li.finite
  letI := Fintype.ofFinite (Set.range q)
  exact ⟨Set.toFinite _, by simpa using li.fintype_card_le_finrank⟩

structure Spans (X : SAV.PV) (D m : ℕ) : Prop where
  positive : 0 < D
  le : D ≤ m
  span {f : X.pts → X.pts → ℂ} {d : X.pts → ℕ}
      (hd : ∀ x, d x ≤ D) (hf : ∀ x, f x ∈ X.forms (d x)) (hne : ∀ x, f x x ≠ 0) :
    X.forms m ≤ Submodule.span ℂ {p | ∃ x, ∃ g ∈ X.forms (m - d x), p = g * f x}

def Cut (X : SAV.PV) (S : Set X.pts) (D : ℕ) : Prop :=
  ∀ x ∉ S, ∃ d ≤ D, ∃ f ∈ X.forms d, f x ≠ 0 ∧ ∀ y ∈ S, f y = 0

def Charted (X : SAV.PV) {S : Set X.pts} (D : ℕ) (q : S → ℂ) : Prop :=
  ∀ x : S, ∃ d ≤ D, ∃ f ∈ X.forms d, f x ≠ 0 ∧
    ∃ g ∈ X.forms d, ∀ y : S, g y = q y * f y

private lemma extends_product {X : SAV.PV} {S : Set X.pts} {D m : ℕ}
    (hm : Spans X D m) (hS : Cut X S D)
    {q : S → ℂ} (hq : Charted X D q) (p : X.forms m) :
    ∃ p' : X.forms m, ∀ y : S, p'.val y = q y * p.val y := by
  have charts (x : X.pts) :
      ∃ d ≤ D, ∃ f ∈ X.forms d, f x ≠ 0 ∧
        ∃ g ∈ X.forms d, ∀ y : S, g y = q y * f y := by
    by_cases hx : x ∈ S
    · exact hq ⟨x, hx⟩
    · obtain ⟨d, hd, f, hf, hn, he⟩ := hS x hx
      exact ⟨d, hd, f, hf, hn, 0, Submodule.zero_mem _, fun y => by simp [he y y.prop]⟩
  choose d hd f hf hn g hg he using charts
  obtain ⟨p, hp⟩ := p
  change ∃ p' : X.forms m, ∀ y : S, p'.val y = q y * p y
  have h := hm.span hd hf hn hp
  clear hp
  induction h using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨x, a, ha, rfl⟩ := hp
    have hbound := (hd x).trans hm.le
    have hmem : a * g x ∈ X.forms m := by
      simpa only [Nat.sub_add_cancel hbound] using
        Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.mul_mem X ha (hg x)
    exact ⟨⟨_, hmem⟩, fun y => by
      change a y * g x y = _
      rw [he, Pi.mul_apply, mul_left_comm]⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ ih ik =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := ik
    exact ⟨a + b, fun y => by simp [ha y, hb y, mul_add]⟩
  | smul r _ _ ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨r • a, fun y => by simp [ha y, mul_left_comm]⟩

lemma finite_range {X : SAV.PV} {S : Set X.pts} {D m : ℕ} {ι : Type*}
    (hm : Spans X D m) (hS : Cut X S D) (q : S → ι → ℂ)
    (hq : ∀ i, Charted X D (fun y => q y i)) :
    (Set.range q).Finite ∧ (Set.range q).ncard ≤ finrank ℂ (X.forms m) := by
  refine value_count (fun x : S => (LinearMap.proj x.val).comp (X.forms m).subtype) q ?_
    (fun i p => extends_product hm hS (hq i) p)
  intro x
  have : X.var (X.lead x) ^ m ∈ X.forms m := by
    simpa using Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.pow_mem X
      (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.var_mem X (X.lead x)) m
  refine ⟨⟨_, this⟩, ?_⟩
  change X.coord x (X.lead x) ^ m ≠ 0
  rw [Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.coord_lead, one_pow]
  exact one_ne_zero

lemma ncard_le {X : SAV.PV} {S : Set X.pts} {D m : ℕ}
    (hm : Spans X D m) (hS : Cut X S D) (hfin : S.Finite) :
    S.ncard ≤ finrank ℂ (X.forms m) := by
  haveI : Infinite ℂ := Infinite.of_injective _ CharZero.cast_injective
  haveI := hfin.fintype
  obtain ⟨p, hp, hn⟩ := Dual.exists_forall_mem_ne_zero_of_forall_exists (X.forms 1)
    (fun x : S => LinearMap.proj x.val) (fun x =>
      ⟨_, Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.var_mem X (X.lead x), by
        change X.coord x (X.lead x) ≠ 0
        rw [Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.coord_lead]
        exact one_ne_zero⟩)
  change ∀ x : S, p x ≠ 0 at hn
  let q (x : S) := fun i => X.coord x i / p x
  have hq (i) : Charted X D (fun x => q x i) := fun x =>
    ⟨1, hm.positive, p, hp, hn x, _,
      Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.var_mem X i,
      fun y => (div_mul_cancel₀ _ (hn y)).symm⟩
  have inj : Function.Injective q := by
    intro x y h
    apply Subtype.ext
    refine Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.ext X (fun i j => ?_)
    have eq (i) : X.coord x i = q y i * p x := by
      rw [← h]
      exact (div_mul_cancel₀ _ (hn x)).symm
    rw [eq i, eq j]
    unfold q
    ring
  rw [← Nat.card_coe_set_eq, ← Set.ncard_range_of_injective inj]
  exact (finite_range hm hS q hq).2

end Range

/-! ## Closed cells in a matroid stratification (Seed.Index.Cells) -/

section Cells

def LowDegree (X : SAV.PV) {δ V : Type*} [AddCommGroup V] [Module ℂ V]
    (ev : X.pts → V →ₗ[ℂ] δ → ℂ) (ι : Type*) (D : ℕ) : Prop :=
  ∀ (I : Set ι) [Fintype I] [DecidableEq I] (s : I → δ) (x : X.pts),
    ∃ d ≤ D, ∃ w : X.pts → ℂ, w x ≠ 0 ∧
      ∀ v : I → V, (fun y => w y * minor (ev y) s v) ∈ X.forms d

lemma cut_signature {X : SAV.PV} {ι δ V : Type*} [Finite ι] [AddCommGroup V] [Module ℂ V]
    {b : Basis ι ℂ V} {ev : X.pts → V →ₗ[ℂ] δ → ℂ} {D : ℕ} {S : Set X.pts} {σ : Set (Set ι)}
    (hS : Cut X S D) (hdeg : LowDegree X ev ι D)
    (hmin : Minimal (· ∈ (signature b ∘ ev) '' S) σ) :
    Cut X {x ∈ S | signature b (ev x) = σ} D := by
  classical
  intro x hx
  by_cases hx' : x ∈ S
  · have hn : ¬ signature b (ev x) ⊆ σ :=
      fun h => hx ⟨hx', h.antisymm (hmin.2 ⟨x, hx', rfl⟩ h)⟩
    obtain ⟨I, hI, hI'⟩ := Set.not_subset.mp hn
    letI := Fintype.ofFinite I
    obtain ⟨s, hs⟩ := (mem_signature b).mp hI
    obtain ⟨d, hd, w, hw, hw'⟩ := hdeg I s x
    refine ⟨d, hd, _, hw' (I.restrict b), mul_ne_zero hw hs, ?_⟩
    rintro y ⟨-, rfl⟩
    refine mul_eq_zero_of_right _ ?_
    exact not_ne_iff.mp fun h => hI' ((mem_signature b).mpr ⟨s, h⟩)
  · obtain ⟨d, hd, f, hf, hn, he⟩ := hS x hx'
    exact ⟨d, hd, f, hf, hn, fun y hy => he y hy.1⟩

lemma finite_kernels {X : SAV.PV} {ι δ V : Type*} [Finite ι] [AddCommGroup V] [Module ℂ V]
    {b : Basis ι ℂ V} {ev : X.pts → V →ₗ[ℂ] δ → ℂ} {D m : ℕ} {S : Set X.pts} {σ : Set (Set ι)}
    (hm : Spans X D m) (hdeg : LowDegree X ev ι D)
    (hS : Cut X S D) (hne : S.Nonempty)
    (he : ∀ x ∈ S, signature b (ev x) = σ) :
    ((fun x => {v | ev x v = 0}) '' S).Finite := by
  classical
  have : σ.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    rw [← he x hx]
    exact ⟨∅, linearIndepOn_empty _ _⟩
  obtain ⟨I, hI⟩ := (Set.toFinite σ).exists_maximal this
  have max (x : S) : Maximal (· ∈ signature b (ev x)) I := he x x.2 ▸ hI
  letI := Fintype.ofFinite I
  choose q hq hq' using fun (x : S) v => exists_coeff b (max x) v
  let Q (x : S) (i : V × I) := q x i.1 i.2
  have charts (i) : Charted X D (fun x => Q x i) := by
    intro x
    obtain ⟨s, hs⟩ := (mem_signature b).mp (max x).1
    obtain ⟨d, hd, w, hw, hw'⟩ := hdeg I s x
    refine ⟨d, hd, _, hw' _, mul_ne_zero hw hs, _,
      hw' (Function.update (I.restrict b) i.2 i.1), fun y => ?_⟩
    rw [minor_update s (v := I.restrict b) (hq y i.1), mul_left_comm]
  let ker (p : V × I → ℂ) : Set V := {v | (fun i => p (v, i)) = 0}
  apply ((finite_range hm hS Q charts).1.image ker).subset
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨Q ⟨x, hx⟩, Set.mem_range_self _, Set.ext (hq' ⟨x, hx⟩)⟩

lemma exists_small_cell {X : SAV.PV} {ι δ V : Type*} [Finite ι] [AddCommGroup V] [Module ℂ V]
    (b : Basis ι ℂ V) {ev : X.pts → V →ₗ[ℂ] δ → ℂ} {D m : ℕ} {S : Set X.pts}
    (hm : Spans X D m) (hdeg : LowDegree X ev ι D) (hS : Cut X S D) (hne : S.Nonempty)
    (hf : ∀ x, {y | ∀ v, ev y v = 0 ↔ ev x v = 0}.Finite) :
    ∃ σ, let Z := {x ∈ S | signature b (ev x) = σ}
      Z.Nonempty ∧ Z.Finite ∧ Z.ncard ≤ finrank ℂ (X.forms m) := by
  obtain ⟨σ, hσ⟩ := (Set.toFinite _).exists_minimal (hne.image (signature b ∘ ev))
  refine ⟨σ, ?_⟩
  intro Z
  have cut : Cut X Z D := cut_signature hS hdeg hσ
  have ne : Z.Nonempty := hσ.1
  have fin : Z.Finite := by
    apply Set.Finite.of_finite_fibers _ (finite_kernels hm hdeg cut ne (fun _ hx => hx.2))
    rintro _ ⟨x, -, rfl⟩
    exact (hf x).subset fun _ hy => Set.ext_iff.mp hy.2
  exact ⟨ne, fin, ncard_le hm cut fin⟩

end Cells

/-! ## Evaluating on translates (Seed.Index.Translates) -/

section Translates

open scoped Pointwise
open AddAction

lemma finite_stabilizer {X : SAV.AV} [X.Simple] {S : Set X.pts}
    (h : @IsClosed X.pts X.toPV.top S) (hne : S.Nonempty) (hp : S ≠ Set.univ) :
    letI := X.add
    (stabilizer X.pts S : Set X.pts).Finite := by
  letI := X.add
  letI := X.toPV.top
  set H := stabilizer X.pts S
  refine SAV.AV.Simple.finite H ?_ ?_
  · suffices closure (H : Set X.pts) ⊆ H by
      change IsClosed (H : Set X.pts)
      rw [← this.antisymm subset_closure]
      exact isClosed_closure
    have hreg_id : X.toPV.Reg X.toPV id := fun x =>
      ⟨1, 1, one_ne_zero, fun i => by simpa [SAV.PV.var] using
        Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.var_mem X.toPV i⟩
    have hreg_const (s : X.pts) : X.toPV.Reg X.toPV (fun _ => s) := fun x =>
      ⟨0, 1, one_ne_zero, fun i => by
        convert Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.const_mem X.toPV (X.coord s i) using 1
        funext _
        simp [SAV.PV.var]⟩
    have hadd_right (s : X.pts) : X.toPV.Reg X.toPV (· + s) :=
      Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Reg.comp X.reg_add
        (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Reg.pair hreg_id (hreg_const s))
    have acts (s : X.pts) (hs : s ∈ S) : Set.MapsTo (· + s) (closure (H : Set X.pts)) S :=
      Set.MapsTo.closure_left
        (fun _ ha => (mem_stabilizer_set.mp ha s).mpr hs)
        (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Reg.continuous (hadd_right s)) h
    have neg : Set.MapsTo Neg.neg (H : Set X.pts) H := fun _ hx => H.neg_mem hx
    intro a ha
    refine mem_stabilizer_set.mpr (fun s => ⟨fun hs => ?_, fun hs => acts s hs ha⟩)
    simpa using acts (a + s) hs
      (neg.closure (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.Reg.continuous X.reg_neg) ha)
  · intro he
    obtain ⟨s, hs⟩ := hne
    apply hp
    refine Set.eq_univ_of_forall fun x => ?_
    have : x - s ∈ H := he.symm ▸ AddSubgroup.mem_top _
    have : x - s + s ∈ S := (mem_stabilizer_set.mp this s).mpr hs
    simpa using this

structure DiffCharts (X : SAV.AV) (c : ℕ) : Prop where
  left (x s : X.pts) (d : ℕ) :
    letI := X.add
    ∃ w : X.pts → ℂ, w x ≠ 0 ∧ ∀ f ∈ X.toPV.forms d,
      (fun y => w y * f (y - s)) ∈ X.toPV.forms (c * d)
  right (s x : X.pts) (d : ℕ) :
    letI := X.add
    ∃ w : X.pts → ℂ, w x ≠ 0 ∧ ∀ f ∈ X.toPV.forms d,
      (fun y => w y * f (s - y)) ∈ X.toPV.forms (c * d)

def translate (X : SAV.AV) (S : Set X.pts) (k : ℕ) (x : X.pts) :
    X.toPV.forms k →ₗ[ℂ] S → ℂ :=
  letI := X.add
  { toFun := fun f s => f.val (x - s)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

lemma finite_fiber {X : SAV.AV} [X.Simple] {S : Set X.pts} {c d : ℕ}
    (hc : DiffCharts X c) (hne : S.Nonempty) (hp : S ≠ Set.univ)
    (hcut : ∀ x ∉ S, ∃ f ∈ X.toPV.forms d, (∀ y ∈ S, f y = 0) ∧ f x ≠ 0) (x : X.pts) :
    {y | ∀ v, translate X S (c * d) y v = 0 ↔ translate X S (c * d) x v = 0}.Finite := by
  letI := X.add
  have closed : @IsClosed X.pts X.toPV.top S :=
    (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.isClosed_iff X.toPV).mpr fun z hz => by
      by_contra hn
      obtain ⟨f, hf, h, h'⟩ := hcut z hn
      exact h' (hz d f hf h)
  have read (y z : X.pts) :
      y - z ∈ S ↔ ∀ v, translate X S (c * d) y v = 0 → v.val z = 0 := by
    constructor
    · intro h v hv
      have : v.val (y - (y - z)) = 0 := congrFun hv ⟨_, h⟩
      simpa using this
    · intro h
      by_contra hn
      obtain ⟨f, hf, he, hne⟩ := hcut _ hn
      obtain ⟨w, hw, hw'⟩ := hc.right y z d
      apply mul_ne_zero hw hne
      apply h ⟨_, hw' f hf⟩
      ext s
      change w (y - s) * f (y - (y - s)) = 0
      simp [he _ s.prop]
  apply ((finite_stabilizer closed hne hp).image (· + x)).subset
  intro y hy
  refine ⟨y - x, mem_stabilizer_set.mpr (fun s => ?_), sub_add_cancel y x⟩
  have : y - (x - s) ∈ S ↔ x - (x - s) ∈ S := by
    rw [read, read]
    exact forall_congr' (fun v => imp_congr (hy v) Iff.rfl)
  rwa [sub_sub_eq_add_sub, add_sub_right_comm, sub_sub_cancel] at this

lemma signature_fixed {X : SAV.AV} {S : Set X.pts} {ι : Type*} [Finite ι] {k : ℕ} {F K : Amb}
    {hF : X.Defined F} (T : @SAV.Twist F X.pts X.add (X.auto hF)) (u : X.pts)
    (hS : letI := X.add; ∀ g : fixer F, Fixes g.val K → ∀ x ∈ S, T.act g (u + x) - u ∈ S)
    (b : Basis ι ℂ (X.toPV.forms k))
    (hb : ∀ (g : fixer F) i x, (b i).val (X.toPV.act g.val x) = g.val ((b i).val x))
    (g : fixer F) (hg : Fixes g.val K) (x : X.pts) :
    letI := X.add
    signature b (translate X S k (T.act g (u + x) - u)) =
      signature b (translate X S k x) := by
  letI := X.add
  let σ y := signature b (translate X S k y)
  have hsub (g : fixer F) (hg : Fixes g.val K) (x : X.pts) :
      σ x ⊆ σ (T.act g (u + x) - u) := by
    refine signature_subset b g.val.toRingHom (fun s => ⟨⟨_, hS g hg _ s.prop⟩, fun i => ?_⟩)
    change (b i).val (T.act g (u + x) - u - (T.act g (u + s) - u)) =
      g.val ((b i).val (x - s))
    rw [sub_sub_sub_cancel_right]
    have hta : T.act g (u + x) - T.act g (u + s) = (X.auto hF).act g ((u + x) - (u + s)) := by
      rw [Tr.Twist.act_apply, Tr.Twist.act_apply, add_sub_add_left_eq_sub, ← Tr.GAction.act_sub]
    rw [hta, add_sub_add_left_eq_sub]
    exact hb g i _
  refine Set.Subset.antisymm ?_ (hsub g hg x)
  have hinv := hsub g⁻¹ (Tr.Fixes.inv hg) (T.act g (u + x) - u)
  simpa [add_comm u, sub_add_cancel, Tr.Action.act_inv_act] using hinv

end Translates

/-! ## Finding a finite invariant subset (Seed.Index.Small) -/

section Small

private lemma diff_charts (X : SAV.AV) : ∃ c, DiffCharts X c := by
  letI := X.add
  obtain ⟨c, -, hc⟩ := reg_uniform (Conjectures.Bsd.ShaAvApproxP257S2GeomMark.PktStd.reg_sub X)
  refine ⟨c, ?_, ?_⟩
  · intro x s d
    obtain ⟨g, hn, hg⟩ := hc (x, s)
    exact ⟨fun y => g (y, s) ^ d, pow_ne_zero d hn, fun _ hf =>
      restrict_left_mem X.toPV X.toPV (hg.pull hf) s⟩
  · intro s x d
    obtain ⟨g, hn, hg⟩ := hc (s, x)
    exact ⟨fun y => g (s, y) ^ d, pow_ne_zero d hn, fun _ hf =>
      restrict_right_mem X.toPV X.toPV (hg.pull hf) s⟩

private lemma low_degree {X : SAV.AV} {ι : Type*} [Fintype ι] {c k D : ℕ}
    (hc : DiffCharts X c) (S : Set X.pts)
    (hD : Fintype.card ι * (c * k) ≤ D) :
    LowDegree X.toPV (translate X S k) ι D := by
  intro I _ _ s x
  choose w hn hw using fun i => hc.left x (s i) k
  have hd : ∑ _i : I, (c * k) ≤ D := by
    simpa using (Nat.mul_le_mul_right (c * k) (Fintype.card_subtype_le (· ∈ I))).trans hD
  refine ⟨_, hd, fun y => ∏ i, w i y, Finset.prod_ne_zero_iff.mpr (fun i _ => hn i), fun v => ?_⟩
  unfold minor
  simp_rw [← Matrix.det_mul_column]
  exact Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.forms_det_mem X.toPV _
    fun i j => hw i _ (v j).property

private lemma bounds (n a c : ℕ) :
    ∃ C : ℕ, ∀ d : ℕ, ∃ D : ℕ, d < D ∧
      (c * d + 1) ^ n * (c * (c * d)) ≤ D ∧ (a * D + 1) ^ n < (d + 2) ^ C := by
  let B := (c + 1) * n + (c + (c + 1))
  refine ⟨(a + B) * n + 1, fun d => ?_⟩
  set t := d + 2
  have hd : d < t := by omega
  have ht : 0 < t := by omega
  have big (r : ℕ) : r < t ^ r :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) _)
  have h : c * d < t ^ (c + 1) := by
    rw [pow_succ]
    exact Nat.mul_lt_mul_of_lt_of_lt (big c) hd
  refine ⟨t ^ B, ?_, ?_, ?_⟩
  · exact hd.trans_le (by simpa using Nat.pow_le_pow_right ht (by omega : 1 ≤ B))
  · rw [pow_add, pow_mul, pow_add _ c (c + 1)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.mul_le_mul (big c).le h.le)
  · have h' : a * t ^ B < t ^ (a + B) := by
      rw [pow_add _ a B]
      exact Nat.mul_lt_mul_of_pos_right (big a) (by positivity)
    refine lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
    rw [pow_mul]
    exact Nat.pow_le_pow_left h' n

theorem small (X : SAV.AV) [X.Simple]
    (spans : ∃ a : ℕ, ∀ D, 0 < D → Spans X.toPV D (a * D)) :
    ∃ C : ℕ, ∀ {F K : Amb} (hF : X.Defined F)
      (T : @SAV.Twist F X.pts X.add (X.auto hF))
      (d : ℕ) (S : Set X.pts) (u : X.pts),
      letI := X.add
      S.Nonempty →
      S ≠ Set.univ →
      (∀ x ∉ S, ∃ f ∈ X.toPV.forms d, (∀ y ∈ S, f y = 0) ∧ f x ≠ 0) →
      (∀ g : fixer F, Fixes g.val K → ∀ x ∈ S, T.act g (u + x) - u ∈ S) →
      ∃ Z ⊆ S, Z.Nonempty ∧ Z.Finite ∧ Z.ncard < (d + 2) ^ C ∧
        ∀ g : fixer F, Fixes g.val K → ∀ x ∈ Z, T.act g (u + x) - u ∈ Z := by
  letI := X.add
  obtain ⟨a, ha⟩ := spans
  obtain ⟨c, hc⟩ := diff_charts X
  obtain ⟨C, hC⟩ := bounds (Fintype.card X.ι) a c
  use C
  intro F K hF T d S u hne hp hcut hstable
  obtain ⟨D, hd, hD, hsize⟩ := hC d
  have cut : Cut X.toPV S D := fun x hx => by
    obtain ⟨f, hf, he, hn⟩ := hcut x hx
    exact ⟨d, hd.le, f, hf, hn, he⟩
  obtain ⟨b, hb⟩ := exists_forms_basis X.toPV (c * d)
  have low : LowDegree X.toPV (translate X S (c * d))
      (Fin (finrank ℂ (X.toPV.forms (c * d)))) D := by
    apply low_degree hc S
    rw [Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ (Adelic.AV.finrank_forms_le X.toPV _)).trans hD
  obtain ⟨σ, nonempty, finite, card⟩ := exists_small_cell b (ha D (by omega)) low cut hne
    (finite_fiber hc hne hp hcut)
  refine ⟨{x ∈ S | signature b (translate X S (c * d) x) = σ}, fun _ hx => hx.1, nonempty, finite,
    lt_of_le_of_lt (card.trans (Adelic.AV.finrank_forms_le X.toPV _)) hsize, fun g hg x hx => ?_⟩
  have fixed := signature_fixed T u hstable b
    (fun g i => hb i _ (hF g.property).toStable) g hg x
  exact ⟨hstable g hg x hx.1, fixed.trans hx.2⟩

private lemma spans_pv (X : SAV.PV) :
    ∃ a : ℕ, ∀ D, 0 < D → Spans X D (a * D) := by
  obtain ⟨a, h, ha⟩ := Conjectures.Bsd.ShaAvApproxP257S2GeomMark.SAV.PV.exists_baseFree_mixed X
  refine ⟨a, fun D hD => ⟨hD, Nat.le_mul_of_pos_left D h, ?_⟩⟩
  intro f d hd hf hn
  exact ha hD hd le_rfl hf (fun x => ⟨x, hn x⟩)

theorem indexTheory_proof : IndexTheory where
  index X _ := by
    classical
    letI := X.add
    obtain ⟨C, hC⟩ := small X (spans_pv X.toPV)
    use C
    intro F K _ hF T d S u hne hp hcut hstable
    obtain ⟨Z, -, ⟨x, hx⟩, fin, card, stable⟩ :=
      hC hF T d S u hne hp hcut hstable
    let t := fin.toFinset.image (u + ·)
    have ht : t.card ≤ Z.ncard := Finset.card_image_le.trans (Z.ncard_eq_toFinset_card fin).ge
    exact Conjectures.Bsd.ShaAvCoarsePoincareDescent.SAV.Twist.not_hard
      (Tr.twistToL T) K t (u + x)
      (fun g hg => Finset.mem_image.mpr
        ⟨_, fin.mem_toFinset.mpr (stable g hg x hx), by abel⟩)
      (by
        have hlt : finrank ℚ K * t.card < finrank ℚ K * (d + 2) ^ C :=
          Nat.mul_lt_mul_of_pos_left (ht.trans_lt card) (Module.finrank_pos (R := ℚ) (M := K))
        exact_mod_cast hlt)

end Small

end Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.IndexMod
