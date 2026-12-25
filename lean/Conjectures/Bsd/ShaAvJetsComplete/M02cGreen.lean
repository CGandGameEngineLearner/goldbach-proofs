import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ShaAvJetsComplete.M01JetCore
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.NumberTheory.NumberField.ProductFormula
import Conjectures.Bsd.ShaAvJetsComplete.M02aExt
import Conjectures.Bsd.ShaAvJetsComplete.M02bPlace

/-!
Green embeddings, World/place restriction, and power-series jet helpers.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaFiniteness/Green/Embeddings.lean
  OAI/NumberTheory/ShaFiniteness/Jets/
-/

noncomputable section
namespace Conjectures.Bsd.ShaAvJetsComplete
open Conjectures.Bsd.ShaAvCoarseV1
open NumberField Module Filter Real Polynomial
open scoped BigOperators


/-! ## Green embeddings, World, and asum helpers -/

namespace Gr

variable {K L : Amb}

def restrictPlace (i : K →+* L) : Place L → Place K
  | .arch v => .arch (v.comp i)
  | .fin v => .fin ⟨v.1, v.2.comp i⟩

lemma card_embeddings_over [NumberField K] [NumberField L] [Algebra K L]
    {A : Type*} [Field A] [IsAlgClosed A] (g : K →+* A) :
    Nat.card {v : L →+* A // v.comp (algebraMap K L) = g} = finrank K L := by
  letI := g.toAlgebra
  rw [← AlgHom.card _ _ A, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr {
    toFun := fun v => { v.1 with commutes' := RingHom.congr_fun v.2 }
    invFun := fun v => ⟨v, RingHom.ext v.commutes⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

lemma expect_embeddings_restrict [NumberField K] [NumberField L]
    {A : Type*} [Field A] [CharZero A] [IsAlgClosed A]
    (i : K →+* L) (f : (K →+* A) → ℝ) :
    (𝔼 v : L →+* A, f (v.comp i)) = 𝔼 v, f v := by
  classical
  letI := i.toAlgebra
  haveI : Module.Free K L := Module.Free.of_divisionRing K L
  change (𝔼 v : L →+* A, f (v.comp (algebraMap K L))) = _
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card]
  rw [← Fintype.sum_fiberwise' _ f, ← finrank_mul_finrank ℚ K L]
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, card_embeddings_over,
    nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul]
  have hpos : 0 < finrank K L := finrank_pos
  rw [mul_comm (finrank ℚ K : ℝ), mul_div_mul_left _ _ (by positivity)]

lemma cofinite_restrict [NumberField K] [NumberField L] {f : Place K → ℝ}
    (i : K →+* L) (hf : ∀ᶠ v in cofinite, f v = 0) :
    ∀ᶠ v in cofinite, f (restrictPlace i v) = 0 := by
  rw [Pl.cofinite_place, Pl.cofinite_finPlace] at hf ⊢
  exact hf.mono fun p hp v => hp (v.comp i)

lemma psum_restrict [NumberField K] [NumberField L] {f : Place K → ℝ}
    (i : K →+* L) (hf : ∀ᶠ v in cofinite, f v = 0) :
    psum (fun v => f (restrictPlace i v)) = psum f := by
  have hsum_arch : (∑ v : L →+* ℂ, f (.arch (v.comp i))) / (finrank ℚ L : ℝ) =
      (∑ v : K →+* ℂ, f (.arch v)) / (finrank ℚ K : ℝ) := by
    have h := expect_embeddings_restrict (A := ℂ) i (fun v => f (.arch v))
    simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card] at h
    exact h
  have hsum_fin (p : Nat.Primes) :
      (∑ v : L →+* Cp p, f (.fin ⟨p, v.comp i⟩)) / (finrank ℚ L : ℝ) =
      (∑ v : K →+* Cp p, f (.fin ⟨p, v⟩)) / (finrank ℚ K : ℝ) := by
    letI : Fact p.val.Prime := ⟨p.property⟩
    have h := expect_embeddings_restrict (A := PadicComplex p.val) i (fun v => f (.fin ⟨p, v⟩))
    simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card] at h
    convert h using 2
    · exact congrArg (fun inst : Fintype (L →+* Cp p) => @Finset.sum _ _ _ (@Finset.univ _ inst) _) (Subsingleton.elim _ _)
    · exact congrArg (fun inst : Fintype (K →+* Cp p) => @Finset.sum _ _ _ (@Finset.univ _ inst) _) (Subsingleton.elim _ _)
  rw [Pl.cofinite_place, Pl.cofinite_finPlace, eventually_cofinite] at hf
  have h : ∀ p ∉ hf.toFinset, ∀ v, f (.fin ⟨p, v⟩) = 0 := by simp
  rw [Pl.psum_finite hf.toFinset (fun p hp v => h p hp (v.comp i)), Pl.psum_finite hf.toFinset h, add_div, add_div]
  refine congrArg₂ (· + ·) hsum_arch ?_
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  convert hsum_fin p using 2
  · exact congrArg (fun inst : Fintype (L →+* Cp p) => @Finset.sum _ _ _ (@Finset.univ _ inst) _) (Subsingleton.elim _ _)
  · exact congrArg (fun inst : Fintype (K →+* Cp p) => @Finset.sum _ _ _ (@Finset.univ _ inst) _) (Subsingleton.elim _ _)

lemma place_surjective (K : Amb) [NumberField K] : Function.Surjective (place K) := by
  haveI : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  rintro (v | ⟨p, v⟩)
  · obtain ⟨e, he⟩ := Ext.extend_pair K.val.toRingHom v
    exact ⟨.inf e, congrArg Place.arch (RingHom.ext he)⟩
  · obtain ⟨e, he⟩ := Ext.extend_pair_Cp K.val.toRingHom v
    exact ⟨.fin e, congrArg (fun u => Place.fin ⟨p, u⟩) (RingHom.ext he)⟩

lemma place_abs (w : World) (x : K) : (place K w).abs x = w.v x := by cases w <;> rfl

lemma restrict_place (h : K ≤ L) (w : World) :
    restrictPlace (IntermediateField.inclusion h).toRingHom (place L w) = place K w := by
  cases w <;> rfl

lemma place_eq_iff {w w' : World} :
    place K w = place K w' ↔ ∃ g, Fixes g K ∧ w = wact w' g := by
  constructor
  · cases w <;> cases w' <;> simp only [ShaAvCoarseV1.place, Place.arch.injEq, Place.fin.injEq]
    · rename_i e e'
      intro h
      refine ⟨e.trans e'.symm, fun x hx => ?_, by simp [wact]; ext x; simp⟩
      exact e'.symm_apply_eq.mpr (RingHom.congr_fun h ⟨x, hx⟩)
    · rintro ⟨⟩
    · rintro ⟨⟩
    · rename_i p e q e'
      simp only [Sigma.mk.injEq]
      rintro ⟨rfl, h⟩
      refine ⟨e.trans e'.symm, fun x hx => ?_, by simp [wact]; ext x; simp⟩
      exact e'.symm_apply_eq.mpr (RingHom.congr_fun (eq_of_heq h) ⟨x, hx⟩)
  · rintro ⟨g, hg, rfl⟩
    cases w' with
    | inf e => exact congrArg Place.arch (RingHom.ext fun x => congrArg e (hg _ x.property))
    | @fin p e =>
      exact congrArg (fun v => Place.fin ⟨p, v⟩) (RingHom.ext fun x => congrArg e (hg _ x.property))

lemma over_iff {α : Type*} {f : World → α} :
    Over K f ↔ ∀ w g, Fixes g K → f (wact w g) = f w := by
  refine ⟨fun h w g hg => h (place_eq_iff.mpr ⟨g, hg, rfl⟩), fun h w w' hww' => ?_⟩
  obtain ⟨g, hg, rfl⟩ := place_eq_iff.mp hww'
  exact h _ _ hg

lemma over_place {α : Type*} (f : Place K → α) : Over K (fun w => f (place K w)) :=
  fun _ _ h => congrArg f h

lemma over_mono {α : Type*} {f : World → α} (hf : Over K f) (h : K ≤ L) : Over L f :=
  over_iff.mpr fun w g hg => over_iff.mp hf w g fun x hx => hg x (h hx)

lemma cofinite_place_iff [NumberField K] {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔
      ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, P (place K (.fin e)) := by
  rw [Pl.cofinite_place, Pl.cofinite_finPlace]
  apply eventually_congr (Eventually.of_forall _)
  intro p
  refine ⟨fun h e => h _, fun h v => ?_⟩
  haveI : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  obtain ⟨e, he⟩ := Ext.extend_pair_Cp K.val.toRingHom v
  have hv : e.toRingHom.comp K.val.toRingHom = v := RingHom.ext he
  rw [← hv]
  exact h e

def liftWorld [NumberField K] (v : Place K) : World := (place_surjective K v).choose

@[simp] lemma place_liftWorld [NumberField K] (v : Place K) : place K (liftWorld v) = v :=
  (place_surjective K v).choose_spec

lemma wf_place [NumberField K] {f : Place K → ℝ} (hf : ∀ᶠ v in cofinite, f v = 0) :
    WFinite (fun w => f (place K w)) :=
  ⟨⟨K, inferInstance, over_place f⟩, cofinite_place_iff.mp hf⟩

lemma wf_lift_cofinite {f : World → ℝ} (hf : WFinite f) [NumberField K] (hK : Over K f) :
    ∀ᶠ v : Place K in cofinite, f (liftWorld v) = 0 := by
  rw [cofinite_place_iff]
  have hlift (w : World) : f (liftWorld (place K w)) = f w := hK (place_liftWorld _)
  simp_rw [hlift]
  exact hf.fin

lemma wf_zero : WFinite (fun _ => 0) :=
  ⟨⟨⊥, inferInstance, fun _ _ _ => rfl⟩, Eventually.of_forall fun _ _ => rfl⟩

lemma wf_map₂ {f g : World → ℝ} (hf : WFinite f) (hg : WFinite g)
    (op : ℝ → ℝ → ℝ) (h : op 0 0 = 0) :
    WFinite (fun w => op (f w) (g w)) := by
  obtain ⟨K, _, hK⟩ := hf.field
  obtain ⟨L, _, hL⟩ := hg.field
  haveI : NumberField ((K ⊔ L : Amb) : Type) := NumberField.of_module_finite ℚ _
  refine ⟨⟨K ⊔ L, inferInstance, fun _ _ he =>
    congrArg₂ op (over_mono hK le_sup_left he) (over_mono hL le_sup_right he)⟩, ?_⟩
  filter_upwards [hf.fin, hg.fin] with p hf' hg' e
  rw [hf', hg', h]

lemma wf_add {f g : World → ℝ} (hf : WFinite f) (hg : WFinite g) : WFinite (fun w => f w + g w) :=
  wf_map₂ hf hg (· + ·) (by simp)
lemma wf_sub {f g : World → ℝ} (hf : WFinite f) (hg : WFinite g) : WFinite (fun w => f w - g w) :=
  wf_map₂ hf hg (· - ·) (by simp)
lemma wf_const_mul {f : World → ℝ} (hf : WFinite f) (a : ℝ) : WFinite (fun w => a * f w) :=
  wf_map₂ hf hf (fun x _ => a * x) (by simp)

lemma asum_spec (K : Amb) [NumberField K] (f : Place K → ℝ) (hf : ∀ᶠ v in cofinite, f v = 0) :
    asum (fun w => f (place K w)) = psum f := by
  haveI : NumberField (⊥ : Amb) := NumberField.of_module_finite ℚ _
  have lift_eq {g : World → ℝ} (hg : WFinite g) {A B : Amb} [NumberField A] [NumberField B]
      (hA : Over A g) (h : A ≤ B) :
      psum (fun v : Place A => g (liftWorld v)) = psum (fun v : Place B => g (liftWorld v)) := by
    rw [← psum_restrict (IntermediateField.inclusion h).toRingHom (wf_lift_cofinite hg hA)]
    exact congrArg psum (funext fun v => hA (by rw [place_liftWorld, ← restrict_place h, place_liftWorld]))
  let D : Submodule ℝ (World → ℝ) :=
    { carrier := {g | WFinite g}, zero_mem' := wf_zero, add_mem' := wf_add, smul_mem' := fun a _ h => wf_const_mul h a }
  have hex (x : D) : ∃ a, ∀ (A : Amb) [NumberField A], Over A x.val →
      a = psum (fun v : Place A => x.val (liftWorld v)) := by
    obtain ⟨A, _, hA⟩ := x.property.field
    exact ⟨_, fun B _ hB => by
      haveI : NumberField ((A ⊔ B : Amb) : Type) := NumberField.of_module_finite ℚ _
      exact (lift_eq x.property hA le_sup_left).trans (lift_eq x.property hB le_sup_right).symm⟩
  choose a ha using hex
  let l : D →ₗ[ℝ] ℝ :=
    { toFun := a
      map_add' := fun x y => by
        obtain ⟨A, _, hx⟩ := x.property.field
        obtain ⟨B, _, hy⟩ := y.property.field
        haveI : NumberField ((A ⊔ B : Amb) : Type) := NumberField.of_module_finite ℚ _
        have hx' := over_mono (L := A ⊔ B) hx le_sup_left
        have hy' := over_mono (L := A ⊔ B) hy le_sup_right
        rw [ha x (A ⊔ B) hx', ha y (A ⊔ B) hy',
          ha (x + y) (A ⊔ B) (fun _ _ h => congrArg₂ (· + ·) (hx' h) (hy' h))]
        exact Pl.psum_add (wf_lift_cofinite x.property hx') (wf_lift_cofinite y.property hy')
      map_smul' := fun b x => by
        obtain ⟨A, _, hx⟩ := x.property.field
        rw [ha x A hx, ha (b • x) A (fun _ _ h => congrArg (b * ·) (hx h))]
        simp only [RingHom.id_apply, smul_eq_mul, psum, ← mul_div_assoc, mul_finsum]
        rfl }
  obtain ⟨l', hl⟩ := l.exists_extend
  have hP := Classical.epsilon_spec (p := fun m : (World → ℝ) →ₗ[ℝ] ℝ =>
    ∀ (A : Amb) [NumberField A] (g : Place A → ℝ), (∀ᶠ v in cofinite, g v = 0) →
      m (fun w => g (place A w)) = psum g)
    ⟨l', fun A _ g hg => by
      let x : D := ⟨_, wf_place hg⟩
      exact (LinearMap.congr_fun hl x).trans ((ha x A (over_place g)).trans
        (congrArg psum (funext fun v => congrArg g (place_liftWorld v))))⟩
  exact hP K f hf

lemma asum_congr {f g : World → ℝ} (h : ∀ w, f w = g w) : asum f = asum g :=
  congrArg _ (funext h)
lemma asum_add (f g : World → ℝ) : asum (fun w => f w + g w) = asum f + asum g := map_add _ _ _
lemma asum_sub (f g : World → ℝ) : asum (fun w => f w - g w) = asum f - asum g := map_sub _ _ _
lemma asum_const_mul (a : ℝ) (f : World → ℝ) : asum (fun w => a * f w) = a * asum f := map_smul asum a f

lemma asum_nonneg {f : World → ℝ} (hf : WFinite f) (h : ∀ w, 0 ≤ f w) : 0 ≤ asum f := by
  obtain ⟨K, _, hK⟩ := hf.field
  rw [show asum f = psum (fun v : Place K => f (liftWorld v)) by
    rw [← asum_spec K _ (wf_lift_cofinite hf hK)]
    exact asum_congr fun w => (hK (place_liftWorld _)).symm]
  exact Pl.psum_nonneg fun _ => h _

lemma asum_mono {f g : World → ℝ} (hf : WFinite f) (hg : WFinite g) (h : ∀ w, f w ≤ g w) :
    asum f ≤ asum g := by
  rw [← sub_nonneg, ← asum_sub]
  exact asum_nonneg (wf_sub hg hf) fun w => sub_nonneg.mpr (h w)

lemma extendFinite {K : Amb} [NumberField K] {p : Nat.Primes} (v : FinEmb K p) :
    ∃ e : ℂ ≃+* Cp p, ∀ x : K, e x = v x := by
  obtain ⟨(_ | _), h⟩ := place_surjective K (.fin ⟨p, v⟩)
  · cases h
  · simp only [ShaAvCoarseV1.place, Place.fin.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨_, RingHom.congr_fun (eq_of_heq h)⟩

lemma integral_fin {K : Amb} [NumberField K] {x : K}
    (h : ∀ (p : Nat.Primes) (e : ℂ ≃+* Cp p), letI : Fact p.val.Prime := ⟨p.property⟩; ‖e x‖ ≤ 1) :
    IsIntegral ℤ x :=
  Pl.integral_of_fin fun p v => by
    letI : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨e, he⟩ := extendFinite v
    rw [← he]; exact h p e

end Gr

/-! ## PowerSeries truncation, Press, Copy, Tag, pairNode, Circle, LocalMat -/

namespace Jet

variable {R : Type*} [CommRing R]

def psCut (k : ℕ) : PowerSeries R →ₐ[R] Jet k R where
  toFun f := trunc k (PowerSeries.trunc k f)
  map_add' := by simp
  map_zero' := by simp
  map_mul' f g := by
    rw [← map_mul, trunc_eq_iff]
    intro i
    rw [PowerSeries.coeff_trunc, if_pos i.isLt,
      PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc _ _ i.isLt, ← Polynomial.coe_mul,
      Polynomial.coeff_coe]
  map_one' := by apply ext; intro i; simp [PowerSeries.coeff_trunc, PowerSeries.coeff_one]
  commutes' r := by apply ext; intro i; simp [PowerSeries.coeff_trunc, algebraMap_eq, PowerSeries.coeff_C]

@[simp] lemma cf_psCut {k : ℕ} (i : Fin k) (f : PowerSeries R) :
    cf i (psCut k f) = PowerSeries.coeff i.val f := by
  simp [psCut, PowerSeries.coeff_trunc]

def press {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Matrix ι ι (PowerSeries R) →+* Matrix (ι × Fin k) (ι × Fin k) R :=
  flat.comp (psCut k).toRingHom.mapMatrix

lemma press_coeff {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (M : Matrix ι ι (PowerSeries R)) (x y : ι × Fin k) :
    press k M x y = if x.2 ≤ y.2 then PowerSeries.coeff (y.2.val - x.2.val) (M x.1 y.1) else 0 := by
  change flat (M.map (psCut k)) _ _ = _
  simp [flat_coeff]

end Jet

section Helpers

def castDown (K : Amb) (z : ℂ) : K := by classical exact if h : z ∈ K then ⟨z, h⟩ else 0
@[simp] lemma coe_castDown {K : Amb} {z : ℂ} (h : z ∈ K) : (castDown K z : ℂ) = z := by
  simp [castDown, h]

def Copy {K : Amb} {ι : Type*} (A : Matrix ι ι K) (B : Matrix ι ι ℂ) : Prop :=
  ∀ x y, (A x y : ℂ) = B x y

def copy {ι : Type*} (K : Amb) (B : Matrix ι ι ℂ) : Matrix ι ι K := B.map (castDown K)

lemma copy_of_mem {K : Amb} {ι : Type*} {B : Matrix ι ι ℂ} (h : ∀ x y, B x y ∈ K) :
    Copy (copy K B) B := fun x y => coe_castDown (h x y)

lemma Copy.unique {K : Amb} {ι : Type*} {A A' : Matrix ι ι K} {B : Matrix ι ι ℂ}
    (h : Copy A B) (h' : Copy A' B) : A = A' :=
  Matrix.ext fun i j => Subtype.ext ((h i j).trans (h' i j).symm)

lemma Copy.one {K : Amb} {ι : Type*} [DecidableEq ι] : Copy (1 : Matrix ι ι K) 1 := by
  intro x y; by_cases h : x = y <;> simp [Matrix.one_apply, h]

lemma Copy.map_eq {K : Amb} {ι : Type*} {A : Matrix ι ι K} {B : Matrix ι ι ℂ}
    (h : Copy A B) : A.map K.val.toRingHom = B := Matrix.ext h

lemma Copy.unit {K : Amb} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι K} {B : Matrix ι ι ℂ} (h : Copy A B) (hb : IsUnit B) : IsUnit A := by
  rw [← h.map_eq] at hb
  change IsUnit (K.val.toRingHom.mapMatrix A) at hb
  rwa [Matrix.isUnit_iff_isUnit_det, ← K.val.toRingHom.map_det, isUnit_iff_ne_zero,
    map_ne_zero_iff _ K.val.toRingHom.injective, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det] at hb

def Tag {K : Amb} {ι : Type*} (B : Matrix ι ι K) (b : ℝ) : Prop :=
  ∃ f : World → ℝ, WFinite f ∧ (∀ w, 0 ≤ f w) ∧ asum f ≤ b ∧
    ∀ w i j, w.v (B i j) ≤ exp (f w)

def pair {B : Type*} (a b : B) : Bool → B
  | false => a
  | true => b

def pairNode (p : Nat.Primes) : Bool → ℂ[X] := pair X (X + C (p.val : ℂ))

abbrev Circle {K : Amb} [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
    (v : FinEmb K p) (τ : Gal(K/ℚ)) :=
  {σ : Gal(K/ℚ) // IsInertia v (σ * τ⁻¹)}

def rowVar (x : ℂ) : ℂ[X] := C x * (1 + X)

def LocalMat {B : Type*} [Field B] {p : Nat.Primes} {ι : Type*}
    (v : FinEmb B p) (M : Matrix ι ι B) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ∀ x y, ‖v (M x y)‖ ≤ 1

def LocalBoth {B : Type*} [Field B] {p : Nat.Primes} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (v : FinEmb B p) (M : Matrix ι ι B) : Prop :=
  LocalMat v M ∧ LocalMat v (Ring.inverse M)

end Helpers

end Conjectures.Bsd.ShaAvJetsComplete
