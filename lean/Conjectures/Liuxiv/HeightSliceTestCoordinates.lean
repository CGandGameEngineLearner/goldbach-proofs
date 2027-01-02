import Conjectures.LanglandsBridges.DanusNormalizedTestTranspose

noncomputable section
namespace Liuxiv.HeightSliceTestCoordinates
open MeasureTheory

abbrev Grid (r : ℕ) := Fin r → ℤ

def coord {X : Type} (μ : X → ℝ) (h : X →₀ ℂ) : X →₀ ℂ :=
  h.sum fun x c => Finsupp.single x ((μ x : ℂ) * star c)

def eval {X B : Type} [AddCommGroup B] [Module ℂ B] (v : X →₀ ℂ) (f : X → B) :=
  Finsupp.linearCombination ℂ f v

section Coordinates
variable {X B : Type} [AddCommGroup B] [Module ℂ B]

private theorem entry (μ : X → ℝ) (h : X →₀ ℂ) (x : X) :
    coord μ h x = (μ x : ℂ) * star (h x) := by
  classical
  unfold coord
  rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single x]
  · exact Finsupp.single_eq_same
  · intro y _ hy
    exact Finsupp.single_eq_of_ne hy.symm
  · intro hx
    simp [Finsupp.notMem_support_iff.mp hx]

private theorem coord_bij (μ : X → ℝ) (hp : ∀ x, 0 < μ x) : Function.Bijective (coord μ) := by
  constructor
  · intro f g he
    ext x
    have h := DFunLike.congr_fun he x
    rw [entry, entry] at h
    exact star_injective (mul_left_cancel₀ (by exact_mod_cast (hp x).ne' : (μ x : ℂ) ≠ 0) h)
  · intro f
    let g := f.sum (fun x c => Finsupp.single x (star (c / (μ x : ℂ))))
    have hg (x) : g x = star (f x / (μ x : ℂ)) := by
      unfold g
      rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single x]
      · exact Finsupp.single_eq_same
      · intro y _ hy
        exact Finsupp.single_eq_of_ne hy.symm
      · intro hx
        simp [Finsupp.notMem_support_iff.mp hx]
    refine ⟨g, ?_⟩
    ext x
    rw [entry, hg, star_star, mul_div_cancel₀ _ (by exact_mod_cast (hp x).ne')]

private theorem eval_sum (μ : X → ℝ) (h : X →₀ ℂ) (f : X → B) :
    eval (coord μ h) f = ∑ x ∈ h.support, ((μ x : ℂ) * star (h x)) • f x := by
  unfold eval coord Finsupp.sum
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => Finsupp.linearCombination_single _ _ _

private theorem eval_fin (μ : X → ℝ) (h : X →₀ ℂ) (f : X → ℂ) :
    eval (coord μ h) f = ∑ᶠ x, (μ x : ℂ) * f x * star (h x) := by
  rw [eval_sum, finsum_eq_sum_of_support_subset _ (s := h.support) (by
    intro x hx
    by_contra hn
    exact hx (by simp [Finsupp.notMem_support_iff.mp hn]))]
  exact Finset.sum_congr rfl fun x _ => mul_right_comm _ _ _

end Coordinates

theorem orbitIntegral {Z X : Type} [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [T2Space Z] (ν : Measure Z) [IsLocallyFiniteMeasure ν]
    [Measure.IsOpenPosMeasure ν] (p : Z → X) (onto : Function.Surjective p)
    (fib : ∀ x, IsOpen (p ⁻¹' {x}) ∧ IsCompact (p ⁻¹' {x})) :
    let μ := fun x => ν.real (p ⁻¹' {x})
    (∀ x, 0 < μ x) ∧ Function.Bijective (coord μ) ∧
    (∀ h : X → ℂ, HasCompactSupport (h ∘ p) ↔ (Function.support h).Finite) ∧
    ∀ (f : X → ℂ) (h : X →₀ ℂ),
      (∫ z, f (p z) * star (h (p z)) ∂ν) = eval (coord μ h) f := by
  classical
  intro μ
  have hp (x) : 0 < μ x := by
    obtain ⟨z,hz⟩ := onto x
    exact ENNReal.toReal_pos ((fib x).1.measure_pos ν ⟨z,hz⟩).ne' (fib x).2.measure_ne_top
  refine ⟨hp, coord_bij μ hp, ?_, ?_⟩
  · intro h
    constructor
    · intro hc
      let U := fun x => p ⁻¹' ({x} : Set X)
      obtain ⟨t,ht⟩ := (show IsCompact (tsupport (h ∘ p)) from hc).elim_finite_subcover U
        (fun x => (fib x).1) (fun z _ => Set.mem_iUnion.mpr ⟨p z,rfl⟩)
      apply t.finite_toSet.subset
      intro x hx
      obtain ⟨z,rfl⟩ := onto x
      obtain ⟨y,hy,hzy⟩ := Set.mem_iUnion₂.mp (ht (subset_tsupport (h ∘ p) (show z ∈
        Function.support (h ∘ p) from hx)))
      exact (show p z = y from hzy).symm ▸ hy
    · intro hs
      apply HasCompactSupport.of_support_subset_isCompact
        (hs.isCompact_biUnion (fun i _ => (fib i).2))
      intro z hz
      exact Set.mem_iUnion₂.mpr ⟨p z,hz,rfl⟩
  · intro f h
    let g := fun x => (p ⁻¹' ({x} : Set X)).indicator (fun _ => f x * star (h x))
    have he (z : Z) : f (p z) * star (h (p z)) = ∑ x ∈ h.support, g x z := by
      rw [Finset.sum_eq_single (p z)]
      · simp [g]
      · intro x _ hx
        exact Set.indicator_of_notMem (fun h => hx (Eq.symm h)) _
      · intro hz
        simp [g, Finsupp.notMem_support_iff.mp hz]
    simp_rw [he]
    rw [integral_finsetSum, eval_sum]
    · apply Finset.sum_congr rfl
      intro x _
      unfold g
      rw [integral_indicator_const _ (fib x).1.measurableSet, Complex.real_smul, smul_eq_mul]
      unfold μ
      ring
    · intro x _
      exact (integrable_indicator_iff (fib x).1.measurableSet).mpr
        (integrableOn_const (fib x).2.measure_ne_top)

structure Datum (X Y : Type) (r : ℕ) (μ : X → ℝ) where
  act : Multiplicative (Grid r) →* Equiv.Perm Y
  d : Multiplicative (Grid r) →* ℝˣ
  vol : Y → ℝ
  pos : ∀ y, 0 < vol y
  scale : ∀ a y, vol (act a y) = (d a).val ^ 2 * vol y
  H : Y → Grid r
  ι : Grid r →+ Grid r
  inj : Function.Injective ι
  reps : Set (Grid r)
  finite : reps.Finite
  cover : ∀ u, ∃ v ∈ reps, ∃ a, u = v + ι a
  height : ∀ a y, H (act (Multiplicative.ofAdd a) y) = H y + ι a
  V : Submodule ℂ (Y →₀ ℂ)
  slices : ∀ h ∈ V, ∀ u, Finsupp.filter (fun y => H y = u) h ∈ V
  stable : ∀ h ∈ V, ∀ a, ∃ g ∈ V, ∀ y, g y =
    ((d a).val : ℂ) * h (act a y)
  bound : ∃ E : Set Y, E.Finite ∧ ∀ h ∈ V, ∀ y, h y ≠ 0 →
    ∃ e ∈ E, ∃ a, y = act a e
  C : Y → (X →₀ ℂ)
  θ : (Y →₀ ℂ) →ₗ[ℂ] (X →₀ ℂ)
  unfoldPoint : ∀ h ∈ V, ∀ x, coord μ (θ h) x =
    eval (coord vol h) (fun y => C y x)

section Heights
variable {X Y : Type} {r : ℕ} {μ : X → ℝ} (D : Datum X Y r μ)

private def trans (a : Multiplicative (Grid r)) : (Y →₀ ℂ) →ₗ[ℂ] (Y →₀ ℂ) :=
  ((D.d a).val : ℂ) • (Finsupp.domLCongr (D.act a).symm).toLinearMap

private theorem trans_apply (a : Multiplicative (Grid r)) (f : Y →₀ ℂ) (y : Y) :
    trans D a f y = ((D.d a).val : ℂ) * f (D.act a y) := rfl

private theorem trans_mem (a : Multiplicative (Grid r)) {f : Y →₀ ℂ} (hf : f ∈ D.V) :
    trans D a f ∈ D.V := by
  obtain ⟨g, hg, he⟩ := D.stable f hf a
  exact (show g = trans D a f from Finsupp.ext he) ▸ hg

private theorem trans_one (f : Y →₀ ℂ) : trans D 1 f = f := by
  ext y
  simp [trans_apply]

private theorem trans_mul (a b : Multiplicative (Grid r)) (f : Y →₀ ℂ) :
    trans D a (trans D b f) = trans D (a*b) f := by
  ext y
  rw [trans_apply, trans_apply, trans_apply, mul_comm a b, map_mul, map_mul,
    Units.val_mul, Complex.ofReal_mul, Equiv.Perm.mul_apply]
  ring

-- A bounded orbit meets each representative height at most once.
private theorem bounded :
    ∃ T : Set Y, T.Finite ∧ ∀ f ∈ D.V, ∀ y, f y ≠ 0 → D.H y ∈ D.reps → y ∈ T := by
  obtain ⟨E, hE, he⟩ := D.bound
  let A := fun e => (fun a => D.H e + D.ι a) ⁻¹' D.reps
  have ha (e) : (A e).Finite := D.finite.preimage
    (show Function.Injective (fun a => D.H e + D.ι a) from
      fun _ _ h => D.inj (add_left_cancel h)).injOn
  let T := fun e => (fun a => D.act (Multiplicative.ofAdd a) e) '' A e
  refine ⟨⋃ e ∈ E, T e, hE.biUnion (fun e _ => (ha e).image _), ?_⟩
  intro f hf y hy hv
  obtain ⟨e, hm, a, rfl⟩ := he f hf y hy
  refine Set.mem_iUnion₂.mpr ⟨e, hm, a.toAdd, ?_, rfl⟩
  change D.H e + D.ι a.toAdd ∈ D.reps
  rw [← D.height]
  exact hv

private theorem slices_sum (f : Y →₀ ℂ) :
    f = ∑ u ∈ f.support.image D.H, Finsupp.filter (fun y => D.H y = u) f := by
  classical
  ext y
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (D.H y)]
  · simp
  · intro u _ hu
    simp [Ne.symm hu]
  · intro h
    have hy : y ∉ f.support := fun hy => h (Finset.mem_image_of_mem _ hy)
    simp [Finsupp.notMem_support_iff.mp hy]

private theorem generators :
    ∃ (b : ℕ) (t : Fin b → Grid r → (Y →₀ ℂ)),
      (∀ j z, t j z ∈ D.V ∧ ∀ y, t j z y = ((D.d (Multiplicative.ofAdd (-z))).val : ℂ) *
        t j 0 (D.act (Multiplicative.ofAdd (-z)) y)) ∧
      Submodule.span ℂ {h | ∃ j z, t j z = h} = D.V := by
  classical
  obtain ⟨T, hT, ht⟩ := bounded D
  let N := D.V ⊓ Finsupp.supported ℂ ℂ T
  have : Finite T := hT.to_subtype
  have : FiniteDimensional ℂ (Finsupp.supported ℂ ℂ T) :=
    Module.Finite.of_injective (Finsupp.supportedEquivFinsupp (M := ℂ) (R := ℂ) T).toLinearMap
      (Finsupp.supportedEquivFinsupp T).injective
  have : FiniteDimensional ℂ N := Submodule.finiteDimensional_of_le
    (show N ≤ Finsupp.supported ℂ ℂ T from inf_le_right)
  obtain ⟨b, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Module.Finite.iff_fg.mp (show Module.Finite ℂ N from inferInstance))
  let t := fun j (z : Grid r) => trans D (Multiplicative.ofAdd (-z)) (g j)
  have hm (j) : g j ∈ D.V := by
    have he : g j ∈ N := hg ▸ Submodule.subset_span (Set.mem_range_self j)
    exact he.1
  have htv (j z) : t j z ∈ D.V := trans_mem D _ (hm j)
  refine ⟨b, t, fun j z => ⟨htv j z, ?_⟩, le_antisymm ?_ ?_⟩
  · intro y
    have h0 : t j 0 = g j := by simp [t, trans_one]
    rw [h0]
    rfl
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,z,rfl⟩
    exact htv j z
  let M := Submodule.span ℂ {h | ∃ j z, t j z = h}
  have hle (a : Grid r) : N ≤ M.comap (trans D (Multiplicative.ofAdd (-a))) := by
    rw [← hg]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨j,a,rfl⟩
  intro f hf
  change f ∈ M
  rw [slices_sum D f]
  apply M.sum_mem
  intro u _
  obtain ⟨v,hv,a,hu⟩ := D.cover u
  let w := Finsupp.filter (fun y => D.H y = u) f
  let A := Multiplicative.ofAdd a
  have hw : trans D A w ∈ D.V := trans_mem D _ (D.slices f hf u)
  have hn : trans D A w ∈ N := by
    refine ⟨hw, (Finsupp.mem_supported ℂ _).mpr ?_⟩
    intro y hy
    have he := Finsupp.mem_support_iff.mp hy
    apply ht _ hw y he
    have hya : D.H (D.act A y) = u := by
      by_contra h
      exact he (by simp [trans_apply,w,h])
    have heq : D.H y = v := add_right_cancel ((D.height a y).symm.trans (hya.trans hu))
    rwa [heq]
  have hmem : trans D (Multiplicative.ofAdd (-a)) (trans D A w) ∈ M := hle a hn
  rw [trans_mul, show Multiplicative.ofAdd (-a) * A = 1 from inv_mul_cancel A, trans_one] at hmem
  exact hmem

end Heights

section Transpose
variable {X Y B : Type} {r : ℕ} {μ : X → ℝ} (D : Datum X Y r μ)
  [AddCommGroup B] [Module ℂ B]

private theorem coord_add (μ : X → ℝ) (x y : X →₀ ℂ) :
    coord μ (x+y) = coord μ x + coord μ y := by
  ext i
  simp only [entry, Finsupp.add_apply, star_add, mul_add]

private theorem coord_smul (μ : X → ℝ) (a : ℂ) (x : X →₀ ℂ) :
    coord μ (a • x) = star a • coord μ x := by
  ext i
  simp only [entry, Finsupp.smul_apply, smul_eq_mul, star_mul]
  ring

private theorem coord_zero (μ : X → ℝ) : coord μ 0 = 0 := by
  ext x
  simp [entry]

private theorem transpose_complex (a : Multiplicative (Grid r)) (h : Y →₀ ℂ) (g : Y → ℂ) :
    eval (coord D.vol h) (fun y => ((D.d a).val : ℂ) • g (D.act a y)) =
      eval (coord D.vol (trans D a⁻¹ h)) g := by
  let _ : MulAction (Multiplicative (Grid r)) Y :=
    { smul := fun b y => D.act b y
      one_smul := fun y => by change D.act 1 y = _; rw [map_one]; rfl
      mul_smul := fun b c y => by change D.act (b*c) y = _; rw [map_mul]; rfl }
  have ht := Conjectures.LanglandsBridges.DanusNormalizedTestTranspose
    (Multiplicative (Grid r)) Y D.vol D.d D.scale [(a,0)] g h
    (h.support.finite_toSet.subset fun _ hx => Finsupp.mem_support_iff.mpr hx)
  rw [eval_fin, eval_fin]
  simp only [List.foldl_cons, List.foldl_nil, List.foldr_cons, List.foldr_nil, star_zero,
    zero_smul, sub_zero] at ht
  exact ht

private theorem transpose_module (a : Multiplicative (Grid r)) (h : Y →₀ ℂ) (g : Y → B) :
    eval (coord D.vol h) (fun y => ((D.d a).val : ℂ) • g (D.act a y)) =
      eval (coord D.vol (trans D a⁻¹ h)) g := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  unfold eval
  rw [map_sub, l.map_finsupp_linearCombination, l.map_finsupp_linearCombination]
  simp only [Function.comp_def, map_smul]
  exact sub_eq_zero.mpr (transpose_complex D a h (l ∘ g))

private theorem unfold_all (h : Y →₀ ℂ) (hh : h ∈ D.V) (f : X → B) :
    eval (coord μ (D.θ h)) f = eval (coord D.vol h) (fun y => eval (D.C y) f) := by
  have he : coord μ (D.θ h) = eval (coord D.vol h) D.C := by
    ext x
    rw [D.unfoldPoint h hh]
    exact ((Finsupp.lapply x : (X →₀ ℂ) →ₗ[ℂ] ℂ).map_finsupp_linearCombination
      (g := D.C) (coord D.vol h)).symm
  rw [he]
  exact (Finsupp.linearCombination ℂ f).map_finsupp_linearCombination (g := D.C) _

variable {R : Type} [CommRing R] [Algebra ℂ R] [Module R B] [IsScalarTower ℂ R B]

private theorem oneStep (h : Y →₀ ℂ) (g : Y → B) (a : Grid r) (c : R) :
    eval (coord D.vol h) (fun y => ((D.d (Multiplicative.ofAdd a)).val : ℂ) •
      g (D.act (Multiplicative.ofAdd a) y) - c • g y) =
      eval (coord D.vol (trans D (Multiplicative.ofAdd (-a)) h)) g - c • eval (coord D.vol h) g := by
  rw [← show eval (coord D.vol h) (fun y => ((D.d (Multiplicative.ofAdd a)).val : ℂ) •
    g (D.act (Multiplicative.ofAdd a) y)) =
    eval (coord D.vol (trans D (Multiplicative.ofAdd (-a)) h)) g from
      transpose_module D (Multiplicative.ofAdd a) h g]
  simp only [eval_sum, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

private theorem iterate (t : Grid r → (Y →₀ ℂ))
    (ht : ∀ z, t z = trans D (Multiplicative.ofAdd (-z)) (t 0))
    (l : List (Grid r × R)) (g : Y → B) (z : Grid r) :
    eval (coord D.vol (t z)) (l.foldl (fun u p y => ((D.d (Multiplicative.ofAdd p.1)).val : ℂ) •
      u (D.act (Multiplicative.ofAdd p.1) y) - p.2 • u y) g) =
    l.foldl (fun u p w => u (w + p.1) - p.2 • u w)
      (fun v => eval (coord D.vol (t v)) g) z := by
  induction l generalizing g with
  | nil => rfl
  | cons p l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    suffices he : (fun v => eval (coord D.vol (t v)) (fun y =>
        ((D.d (Multiplicative.ofAdd p.1)).val : ℂ) • g (D.act (Multiplicative.ofAdd p.1) y) -
        p.2 • g y)) = (fun w => eval (coord D.vol (t (w+p.1))) g - p.2 • eval (coord D.vol (t w)) g) by
      rw [he]
    funext w
    rw [oneStep, ht w, trans_mul, ht (w+p.1), neg_add_rev]
    rfl

end Transpose

variable {X Q : Type} [Fintype Q] {Y : Q → Type} {r : Q → ℕ}
    {μ : X → ℝ} (D : ∀ q, Datum X (Y q) (r q) μ)

theorem coordinates (pos : ∀ x, 0 < μ x)
    (gen : Submodule.span ℂ {h | ∃ q, ∃ g ∈ (D q).V, (D q).θ g = h} = ⊤) :
    ∃ (b : Q → ℕ) (t : ∀ q, Fin (b q) → Grid (r q) → (Y q →₀ ℂ)),
    (∀ q j z, t q j z ∈ (D q).V ∧ ∀ y,
      t q j z y = (((D q).d (Multiplicative.ofAdd (-z))).val : ℂ) *
        t q j 0 ((D q).act (Multiplicative.ofAdd (-z)) y)) ∧
    (∀ q, Submodule.span ℂ {h | ∃ j z, t q j z = h} = (D q).V) ∧
    (Submodule.span ℂ {v | ∃ q j z, coord μ ((D q).θ (t q j z)) = v} = ⊤) ∧
    ∀ (R B : Type) [CommRing R] [Algebra ℂ R] [AddCommGroup B]
      [Module R B] [Module ℂ B] [IsScalarTower ℂ R B]
      (f : X → B) (q : Q) (l : List (Grid (r q) × R)),
      let step := fun (g : Y q → B) (p : Grid (r q) × R) (y : Y q) =>
        (((D q).d (Multiplicative.ofAdd p.1)).val : ℂ) •
          g ((D q).act (Multiplicative.ofAdd p.1) y) - p.2 • g y
      let shift := fun (g : Grid (r q) → B) (p : Grid (r q) × R) (z : Grid (r q)) =>
        g (z + p.1) - p.2 • g z
      (∀ h ∈ (D q).V, eval (coord (D q).vol h)
        (l.foldl step (fun y => eval ((D q).C y) f)) = 0) ↔
      ∀ j z, l.foldl shift (fun u => eval (coord μ ((D q).θ (t q j u))) f) z = 0 := by
  classical
  have hgen : ∀ q ∈ (Finset.univ : Finset Q), ∃ (b : ℕ) (t : Fin b → Grid (r q) → (Y q →₀ ℂ)),
      (∀ j z, t j z ∈ (D q).V ∧ ∀ y, t j z y = (((D q).d (Multiplicative.ofAdd (-z))).val : ℂ) *
        t j 0 ((D q).act (Multiplicative.ofAdd (-z)) y)) ∧
      Submodule.span ℂ {h | ∃ j z, t j z = h} = (D q).V := fun q _ => generators (D q)
  choose b t ht hspan using fun q => hgen q (Finset.mem_univ q)
  refine ⟨b, t, ht, hspan, ?_, ?_⟩
  · let M := Submodule.span ℂ {v | ∃ q j z, coord μ ((D q).θ (t q j z)) = v}
    have hm (q : Q) (h : Y q →₀ ℂ) (hh : h ∈ (D q).V) : coord μ ((D q).θ h) ∈ M := by
      rw [← hspan q] at hh
      induction hh using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨j,z,rfl⟩ := hv
        exact Submodule.subset_span ⟨q,j,z,rfl⟩
      | zero => rw [map_zero, coord_zero]; exact M.zero_mem
      | add x y _ _ hx hy => rw [map_add, coord_add]; exact M.add_mem hx hy
      | smul a x _ hx => rw [map_smul, coord_smul]; exact M.smul_mem _ hx
    apply top_unique
    intro v htop
    clear htop
    obtain ⟨g,rfl⟩ := (coord_bij μ pos).surjective v
    change coord μ g ∈ M
    have hg : g ∈ Submodule.span ℂ {h | ∃ q, ∃ w ∈ (D q).V, (D q).θ w = h} := by
      rw [gen]; trivial
    induction hg using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨q,w,hw,rfl⟩ := hv
      exact hm q w hw
    | zero => rw [coord_zero]; exact M.zero_mem
    | add x y _ _ hx hy => rw [coord_add]; exact M.add_mem hx hy
    | smul a x _ hx => rw [coord_smul]; exact M.smul_mem _ hx
  · intro R B _ _ _ _ _ _ f q l step shift
    let g := fun y => eval ((D q).C y) f
    have he (j : Fin (b q)) (z : Grid (r q)) :
        eval (coord (D q).vol (t q j z)) (l.foldl step g) =
          l.foldl shift (fun v => eval (coord μ ((D q).θ (t q j v))) f) z := by
      have h0 (v) := unfold_all (D q) _ (ht q j v).1 f
      simp_rw [h0]
      exact iterate (D q) (t q j) (fun v => Finsupp.ext (ht q j v).2) l g z
    constructor
    · intro hh j z
      rw [← he]
      exact hh _ (ht q j z).1
    · intro hh v hv
      rw [← hspan q] at hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j,z,rfl⟩ := hx
        exact (he j z).trans (hh j z)
      | zero => rw [coord_zero, eval, map_zero]
      | add x y _ _ hx hy =>
        rw [coord_add]
        unfold eval at *
        rw [map_add, hx, hy, zero_add]
      | smul a x _ hx =>
        rw [coord_smul]
        unfold eval at *
        rw [map_smul, hx, smul_zero]

end Liuxiv.HeightSliceTestCoordinates
end

