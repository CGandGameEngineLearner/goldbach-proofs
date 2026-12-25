import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M02ParamVTimingEncoding
import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M10bMetricFacts
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Complex.IsIntegral

/-!
Faithful verbatim port of:
  - Torus.{pos_iff, torsionEquiv, nsmul_surjective} (Torus.Basic, Torus.API)
  - AV.{auto_rest, auto_defined_of_le, auto_modest, auto_smooth_iff, auto_regular} (Twist.AV, Twist.Grid)
  - Seed.{Often.imp, Often.mono} (Seed.Often)
  - Spec.{Covers, above, lift_inertia, lifts_vertical, vertical_res, both, every, branches, sum_diffLog_le}
  - Bridge.{Protect, Branch, Pole} (ShaAV.Bridge)

Reusing Conjectures.Bsd.ShaAvCoarseV1 / ShaAvArenaV2 / M01..M10 directly.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvBridgeV1.RC Conjectures.Bsd.ShaAvBridgeV1.SF
open Conjectures.Bsd.ShaAvBridgeV1.Metric
open Filter Real Module

/-! ## Torus & AV helpers (Torus.Basic, Torus.API, Twist.AV, Twist.Grid) -/

section TorusAV

lemma torus_small_root {g : ℕ} (n : ℕ) (hn : 0 < n) (x : Torus g) :
    ∃ y : Torus g, n • y = x ∧ ‖y‖ < 1 / (n : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  choose z hz he using fun i => AddCircle.eq_coe_Ico (x i)
  refine ⟨fun i => ↑(z i / n), ?_, ?_⟩
  · funext i
    rw [Pi.smul_apply, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne', he]
  · rw [pi_norm_lt_iff (by positivity)]
    intro i
    refine QuotientAddGroup.norm_mk_le_norm.trans_lt ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hz i).1 hn'.le)]
    exact div_lt_div_of_pos_right (hz i).2 hn'

lemma torus_pos_iff {g : ℕ} {A : Type*} [AddCommGroup A] (e : A ≃+ Torus g) :
    0 < g ↔ Nontrivial A := by
  constructor
  · intro h
    haveI : Nonempty (Fin (2 * g)) := Fin.pos_iff_nonempty.mp (by omega)
    haveI : Nontrivial (AddCircle (1 : ℝ)) := (ZMod.toAddCircle_injective 2).nontrivial
    exact e.symm.injective.nontrivial
  · intro _
    obtain ⟨x, y, hxy⟩ := exists_pair_ne A
    by_contra hz
    push_neg at hz
    exact hxy <| e.injective <| funext fun i => by have := i.isLt; omega

def torusTorsionEquiv {g : ℕ} {A : Type*} [AddCommGroup A] (e : A ≃+ Torus g)
    (n : ℕ) (hn : 0 < n) :
    ((nsmulAddMonoidHom (α := A) n).ker) ≃+ (Fin (2 * g) → ZMod n) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  let f : (Fin (2 * g) → ZMod n) →+ Torus g :=
    AddMonoidHom.pi fun i => ZMod.toAddCircle.comp (Pi.evalAddMonoidHom _ i)
  have hf z : n • f z = 0 := by
    have : n • z = 0 := funext fun i => by simp [nsmul_eq_mul]
    rw [← map_nsmul, this, map_zero]
  refine AddEquiv.symm (AddEquiv.ofBijective
    ((e.symm.toAddMonoidHom.comp f).codRestrict _ ?_) ⟨?_, ?_⟩)
  · intro z
    change n • e.symm (f z) = 0
    rw [← map_nsmul, hf, map_zero]
  · intro x y he
    have he' : f x = f y := e.symm.injective (congr_arg Subtype.val he)
    funext i
    exact ZMod.toAddCircle_injective _ (congr_fun he' i)
  · rintro ⟨x, hx⟩
    change n • x = 0 at hx
    have he : n • e x = 0 := by rw [← map_nsmul, hx, map_zero]
    choose z _ hz using fun i => (AddCircle.nsmul_eq_zero_iff hn (u := e x i)).mp (congr_fun he i)
    refine ⟨fun i => z i, Subtype.ext ?_⟩
    change e.symm (f _) = x
    rw [e.symm_apply_eq]
    funext i
    change ZMod.toAddCircle (z i : ZMod n) = _
    rw [ZMod.toAddCircle_natCast]
    simpa only [mul_one] using hz i

lemma av_g_pos_iff [TorusKit] (X : AV) : 0 < X.g ↔ Nontrivial X.pts := by
  letI : AddCommGroup X.pts := X.add
  exact torus_pos_iff (TorusKit.torus X).choose

def avTorsionEquiv [TorusKit] (X : AV) (n : ℕ) (hn : 0 < n) :
    letI : AddCommGroup X.pts := X.add
    X.torsion n ≃+ (Fin (2 * X.g) → ZMod n) :=
  letI : AddCommGroup X.pts := X.add
  torusTorsionEquiv (TorusKit.torus X).choose n hn

lemma av_nsmul_surjective [TorusKit] (X : AV) (n : ℕ) (hn : 0 < n) :
    letI : AddCommGroup X.pts := X.add
    Function.Surjective fun x : X.pts => n • x := by
  letI : AddCommGroup X.pts := X.add
  intro x
  let e := (TorusKit.torus X).choose
  obtain ⟨y, hy, _⟩ := torus_small_root n hn (e x)
  exact ⟨e.symm y, e.injective <| by rw [map_nsmul, e.apply_symm_apply, hy]⟩

lemma av_torsion_finite [TorusKit] (X : AV) (n : ℕ) (hn : 0 < n) :
    letI : AddCommGroup X.pts := X.add
    (X.torsion n : Set X.pts).Finite := by
  letI : AddCommGroup X.pts := X.add
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : Finite (X.torsion n) :=
    Finite.of_equiv _ (avTorsionEquiv X n hn).toEquiv.symm
  exact Set.toFinite _

lemma av_auto_act (X : AV) {F : Amb} (d : X.Defined F) (g : fixer F) :
    (X.auto d).act g = X.toPV.act g.val := rfl

lemma av_auto_defined_of_le (X : AV) {F K : Amb} (d : X.Defined F) (h : F ≤ K) {x : X.pts} :
    (X.auto d).Defined K x ↔ X.toPV.Rat K x := by
  rw [av_defined_rat_iff X (fun _ hg => d (Fixes.mono hg h))]
  exact ⟨fun hx g hg => hx ⟨g, Fixes.mono hg h⟩ hg, fun hx g hg => hx g.val hg⟩

lemma av_auto_modest (X : AV) {F : Amb} [NumberField F] (d : X.Defined F) :
    letI : AddCommGroup X.pts := X.add
    ∀ x, {y | ∃ g : fixer F, Fixes g.val alg ∧ (X.auto d).act g x = y}.Finite →
      (X.auto d).toAction.Smooth x := by
  letI : AddCommGroup X.pts := X.add
  intro x hs
  have hmem : ∀ i, X.coord x i ∈ alg := by
    intro i
    refine mem_alg_of_finite_orbit (hs.image (fun y => X.coord y i)) ?_
    rintro g hg
    have hgF : Fixes g F := fun z hz => hg z (le_alg F hz)
    refine ⟨X.toPV.act g x, ⟨⟨g, hgF⟩, hg, rfl⟩, ?_⟩
    exact (d hgF).coord_act x i
  obtain ⟨K, _, hK⟩ := pv_rat_exists_numberField X.toPV hmem
  exact ⟨K ⊔ F, inferInstance, fun g hg =>
    (av_defined_rat_iff X (fun _ h => d (Fixes.mono h le_sup_right))).mp
      (fun i => (le_sup_left : K ≤ K ⊔ F) (hK i)) g.val hg⟩

lemma av_auto_smooth_iff (X : AV) {F : Amb} [NumberField F] (d : X.Defined F) {x : X.pts} :
    letI : AddCommGroup X.pts := X.add
    (X.auto d).toAction.Smooth x ↔ X.toPV.Rat alg x := by
  letI : AddCommGroup X.pts := X.add
  rw [← av_auto_defined_of_le X d (le_alg F)]
  refine ⟨fun hx => smooth_alg hx, fun hx => av_auto_modest X d x ((Set.finite_singleton x).subset ?_)⟩
  rintro _ ⟨g, hg, rfl⟩
  exact hx g hg

lemma av_auto_regular [TorusKit] (X : AV) {F : Amb} [NumberField F] (d : X.Defined F) :
    letI : AddCommGroup X.pts := X.add
    GActionRegular (X.auto d) := by
  letI : AddCommGroup X.pts := X.add
  exact {
    modest := av_auto_modest X d
    div := av_nsmul_surjective X
    finite := av_torsion_finite X
  }

end TorusAV

/-! ## Seed.Often helpers -/

section OftenHelpers
variable {K L : Amb} [NumberField K] [NumberField L] {p : Nat.Primes}
  {f f' : Pad p → Prop} {r r' : ℝ}

lemma often_imp (h : Often K r f) (hr : r' ≤ r) (hf : ∀ e, f e → f' e) :
    Often K r' f' := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, le_trans (by gcongr) hs, fun e he => hf _ (h e he)⟩

open scoped BigOperators in
private lemma often_cardinal {P : FinEmb K p → Prop} [DecidablePred P] :
    r * Module.finrank ℚ K ≤ (Finset.univ.filter P).card ↔
      r ≤ 𝔼 v, if P v then (1 : ℝ) else 0 := by
  have hc : Fintype.card (FinEmb K p) = Module.finrank ℚ K :=
    (congrArg (@Fintype.card (FinEmb K p)) (Subsingleton.elim _ _)).trans
      (NumberField.Embeddings.card K (Cp p))
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, hc,
    le_div_iff₀ (Nat.cast_pos.mpr Module.finrank_pos), ← Finset.sum_filter]
  simp

lemma often_mono (h : Often K r f) (hKL : K ≤ L) : Often L r f := by
  classical
  obtain ⟨s, hs, h⟩ := h
  let g := (IntermediateField.inclusion hKL).toRingHom
  refine ⟨Finset.univ.filter (fun v => v.comp g ∈ s), ?_,
    fun e he => h e (Finset.mem_filter.mp he).2⟩
  rw [often_cardinal, SF.Ram.expect_embeddings_restrict g (fun v => if v ∈ s then (1 : ℝ) else 0),
    ← often_cardinal]
  simpa using hs

end OftenHelpers

/-! ## Spec glue (Lifts, Light.sum_diffLog_le, Events) — zero Geo/MixedTate -/

namespace Spec

variable {K : Amb} {p : Nat.Primes}

def Covers (g : AutC) (σ : Gal(K/ℚ)) : Prop :=
  ∀ x : K, g x = σ x

variable {g h : AutC} {σ τ : Gal(K/ℚ)}

lemma Covers.one : Covers (K := K) 1 1 := fun _ => rfl

lemma Covers.mul (hg : Covers g σ) (hh : Covers h τ) : Covers (g * h) (σ * τ) :=
  fun x => (congrArg g (hh x)).trans (hg (τ x))

lemma Covers.inv (hg : Covers g σ) : Covers g⁻¹ σ⁻¹ :=
  fun x => g.symm_apply_eq.mpr (by rw [hg]; simp)

variable [NumberField K] {e : Pad p} {w : FinEmb K p}

def above (σ : Gal(K/ℚ)) : AutC :=
  (embC_surjective K (K.val.comp σ.toAlgHom)).choose

lemma covers_above (σ : Gal(K/ℚ)) : Covers (above σ) σ :=
  fun x => AlgHom.congr_fun (embC_surjective K (K.val.comp σ.toAlgHom)).choose_spec x

lemma vertical_res {q : Nat.Primes} (e : Pad q) (σ : Gal(K/ℚ)) :
    padRes K ((above σ).trans e) = (padRes K e).comp σ :=
  RingHom.ext fun x => congrArg e (covers_above σ x)

lemma lift_inertia (h : IsInertia (padRes K e) σ) :
    ∃ g ∈ SF.inertia e, Covers g σ := by
  have hv : (padRes K e).comp σ ∈ Ram.cluster (padRes K e) :=
    Ram.mem_cluster.mpr fun x => h _ (finEmb_norm_le_one ..)
  obtain ⟨a, ha⟩ := Ram.cluster_iff.mp hv
  obtain ⟨g, rfl⟩ := Ram.mk_surjective a
  exact ⟨g, g.property, fun x => e.injective
    ((Ram.emb_mk g x).symm.trans (RingHom.congr_fun ha x))⟩

lemma self_inertia (w : FinEmb K p) (τ : Gal(K/ℚ)) : IsInertia w (τ * τ⁻¹) := by
  rw [mul_inv_cancel]; intro x _; simp

lemma lift_vertical (he : padRes K e = w.comp τ) (h : IsInertia w (σ * τ⁻¹)) :
    ∃ g ∈ SF.inertia e, Covers g (σ⁻¹ * τ) := by
  have hi : IsInertia (padRes K e) (τ⁻¹ * σ) := by
    rw [he]
    intro x hx
    change ‖w (τ (τ⁻¹ (σ x))) - w (τ x)‖ < 1
    have a : ‖w (σ (τ⁻¹ (τ x))) - w (τ x)‖ < 1 := h _ hx
    simpa using a
  obtain ⟨g, hg, hc⟩ := lift_inertia hi
  exact ⟨g⁻¹, (SF.inertia e).inv_mem hg, by simpa using hc.inv⟩

lemma lifts_vertical (he : padRes K e = w.comp τ) :
    ∃ g : Gal(K/ℚ) → AutC, Fixes (g τ) (Ram.loc K e) ∧
      ∀ σ, IsInertia w (σ * τ⁻¹) → g σ ∈ SF.inertia e ∧ Covers (g σ) (σ⁻¹ * τ) := by
  choose! g hg hc using fun σ h => lift_vertical he (σ := σ) h
  refine ⟨g, ?_, fun σ h => ⟨hg σ h, hc σ h⟩⟩
  have h := self_inertia w τ
  have c := hc τ h
  rw [inv_mul_cancel] at c
  exact fixes_sup.mpr ⟨fun x hx => c ⟨x, hx⟩, hg τ h⟩

lemma sum_diffLog_le (L : Amb) [NumberField L] (s : Finset Nat.Primes) :
    ∑ q ∈ s, diffLog L q ≤ ShaAvCoarseV1.rdLog L := by
  classical
  obtain ⟨t, ht⟩ := out_finset (cofinite_unram L)
  change ∑ q ∈ s, diffLog L q ≤ RC.rdLog L
  rw [rdLog_sum (s ∪ t) (fun q h => ht q (fun hq => h (Finset.mem_union_right _ hq)))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ => diffLog_nonneg ..)

lemma both {f g : Pad p → Prop} {a b : ℝ}
    (hf : Often K (1 - a) f) (hg : Often K b g) :
    Often K (b - a) (fun e => f e ∧ g e) := by
  classical
  obtain ⟨s, hs, hf⟩ := hf
  obtain ⟨t, ht, hg⟩ := hg
  refine ⟨s ∩ t, ?_, fun e he => ⟨hf _ (Finset.mem_inter.mp he).1,
    hg _ (Finset.mem_inter.mp he).2⟩⟩
  have hc : Fintype.card (FinEmb K p) = Module.finrank ℚ K :=
    (congrArg (@Fintype.card (FinEmb K p)) (Subsingleton.elim _ _)).trans
      (NumberField.Embeddings.card K (Cp p))
  have h := Finset.card_le_univ (s ∪ t)
  rw [hc] at h
  have eq := Finset.card_union_add_card_inter s t
  have h' : (s.card : ℝ) + t.card = (s ∪ t).card + (s ∩ t).card := by
    exact_mod_cast eq.symm
  have hu : ((s ∪ t).card : ℝ) ≤ Module.finrank ℚ K := by exact_mod_cast h
  linarith

lemma every {ι : Type} [Fintype ι] {f : ι → Pad p → Prop} {a : ℝ}
    (h : ∀ i, Often K (1 - a) (f i)) :
    Often K (1 - Fintype.card ι * a) (fun e => ∀ i, f i e) := by
  classical
  have hc : Fintype.card (FinEmb K p) = Module.finrank ℚ K :=
    (congrArg (@Fintype.card (FinEmb K p)) (Subsingleton.elim _ _)).trans
      (NumberField.Embeddings.card K (Cp p))
  suffices ∀ s : Finset ι, Often K (1 - s.card * a) (fun e => ∀ i ∈ s, f i e) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Finset.univ, by simp [hc], by simp⟩
  | @insert i s hi ih =>
    simpa only [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, ← sub_sub, Finset.forall_mem_insert] using both (h i) ih

lemma branches [IsGalois ℚ K] {f : Pad p → Prop} {r : ℝ} (h : Often K r f) (e : Pad p) :
    ∃ s : Finset Gal(K/ℚ), r * Nat.card Gal(K/ℚ) ≤ s.card ∧
      ∀ σ ∈ s, f ((above σ).trans e) := by
  let w := padRes K e
  have hc : Fintype.card (FinEmb K p) = Module.finrank ℚ K :=
    (congrArg (@Fintype.card (FinEmb K p)) (Subsingleton.elim _ _)).trans
      (NumberField.Embeddings.card K (Cp p))
  let E : Gal(K/ℚ) ≃ FinEmb K p :=
    Equiv.ofBijective (fun σ => w.comp σ) (by
      rw [Nat.bijective_iff_injective_and_card, IsGalois.card_aut_eq_finrank,
        Nat.card_eq_fintype_card, hc]
      exact ⟨fun _ _ h => AlgEquiv.ext fun x => w.injective (RingHom.congr_fun h x), rfl⟩)
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s.map E.symm.toEmbedding, ?_, fun σ hσ => h _ ?_⟩
  · rwa [Finset.card_map, IsGalois.card_aut_eq_finrank]
  · obtain ⟨_, hw, rfl⟩ := Finset.mem_map.mp hσ
    rw [vertical_res]
    change E (E.symm _) ∈ _
    rwa [E.apply_symm_apply]

end Spec

/-! ## Bridge: Protect, Branch, Pole -/

namespace Bridge

open SF.Spec (Calm Opens batch batch_le batch_unram batch_bound)
open Spec (above covers_above Covers)

/-- Status of one request field before combining fields. -/
structure Source (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes)
    (L : Amb) [NumberField L] : Prop where
  unram : Unram L p
  logdeg : log (Module.finrank ℚ L) ≤ u.P ^ 110
  disc : ShaAvCoarseV1.rdLog L ≤ u.P ^ 900
  exc : ∀ q ∈ S, ∀ e : Pad q, localDiff L e ≤ u.L * √u.L

/-- Status of one request field inside the final common field. -/
structure Ready (u : ParamV) (K : Amb) [NumberField K] (θ : ℂ)
    (L : Amb) [NumberField L] : Prop where
  le : L ≤ K
  disc : ShaAvCoarseV1.rdLog L ≤ u.P ^ 900
  protect : ∀ q, ¬ Unram L q →
    Opens K q θ ∧ diffLog K q ≤ 2 * (log q.val + u.P ^ 110)

def Room (S : Finset Nat.Primes) (u : ParamV) : Prop :=
  (∑ _ ∈ S, 2 * (u.L * √u.L)) ≤ u.L ^ 2

lemma room (S : Finset Nat.Primes) (g : ℕ) : ∀ᶠ u in largeV g, Room S u := by
  filter_upwards [
    (pv_tendsto_L (g₀ := g)).eventually
      (Filter.eventually_ge_atTop (max 16 ((S.card : ℝ) ^ 4)))
  ] with u hu
  have h16 : (16 : ℝ) ≤ u.L := (le_max_left _ _).trans hu
  have hc4 : (S.card : ℝ) ^ 4 ≤ u.L := (le_max_right _ _).trans hu
  have hL : 0 < u.L := by linarith
  have h4 : (2 * (S.card : ℝ) * u.L * √u.L) ^ 4 ≤ (u.L ^ 2) ^ 4 := by
    have hsq : √u.L ^ 2 = u.L := sq_sqrt hL.le
    calc (2 * (S.card : ℝ) * u.L * √u.L) ^ 4
        = 16 * (S.card : ℝ) ^ 4 * u.L ^ 4 * (√u.L ^ 2) ^ 2 := by ring
      _ = 16 * (S.card : ℝ) ^ 4 * u.L ^ 6 := by rw [hsq]; ring
      _ ≤ u.L * u.L * u.L ^ 6 := by
          have h1 : 16 * (S.card : ℝ) ^ 4 ≤ u.L * u.L :=
            mul_le_mul h16 hc4 (by positivity) hL.le
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (u.L ^ 2) ^ 4 := by ring
  rw [Room, Finset.sum_const, nsmul_eq_mul]
  have hle := le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h4
  linarith

variable {S : Finset Nat.Primes} {u : ParamV} {p : Nat.Primes}

/-- Combine all request fields and adjoin the unit parameter θ. -/
lemma launch (hr : Room S u)
    {ι : Type} [Finite ι] [Nonempty ι] (L : ι → Amb) [∀ i, NumberField (L i)]
    (h : ∀ i, Source S u p (L i)) :
    ∃ (K₁ : Amb) (_ : NumberField K₁) (_ : IsGalois ℚ K₁)
      (T : Finset Nat.Primes) (θ : ℂ),
      (∀ i, L i ≤ K₁) ∧ p ∈ T ∧ θ ∈ K₁ ∧
      (∀ q (e : Pad q), ‖e θ‖ = 1) ∧ (∀ g : AutC, ‖g θ‖ ≤ exp 1) ∧
      ∀ (K : Amb) [NumberField K], (∀ q ∈ T, Calm K₁ K q) →
        Unram K p ∧ (∑ q ∈ S, diffLog K q) ≤ u.L ^ 2 ∧ ∀ i, Ready u K θ (L i) := by
  classical
  let i₀ : ι := Classical.ofNonempty
  let M := batch (L i₀) L
  have le (i) : L i ≤ M := batch_le ..
  obtain ⟨U, hU⟩ := out_finset (cofinite_unram M)
  let T := insert p (S ∪ U)
  have hp : p ∈ T := Finset.mem_insert_self ..
  obtain ⟨K₁, _, _, θ, h₁, hθ, hu, ha, ht⟩ := SF.Spec.theta M T
  refine ⟨K₁, inferInstance, inferInstance, T, θ, fun i => (le i).trans h₁,
    hp, hθ, hu, ha, ?_⟩
  intro K _ hc
  have cost {q : Nat.Primes} (hq : q ∈ T) {r : ℝ}
      (hr' : ∀ i, ∀ e : Pad q, localDiff (L i) e ≤ r) : diffLog K q ≤ 2 * r :=
    (hc q hq).cost.trans ((ht q hq).1.cost.trans (batch_bound _ _ (hr' i₀) hr'))
  refine ⟨?_, ?_, fun i => ⟨(le i).trans (h₁.trans (hc p hp).le), (h i).disc, ?_⟩⟩
  · exact (hc p hp).unram <| (ht p hp).1.unram <|
      batch_unram _ _ (h i₀).unram (fun i => (h i).unram)
  · exact le_trans (Finset.sum_le_sum fun q hq =>
      cost (by simp [T, hq]) (fun i => (h i).exc q hq)) hr
  · intro q hn
    have : Pads := pads
    have hqU : q ∈ U := by
      by_contra hq
      exact hn (Pads.unram_mono (le i) (hU q hq))
    have hq : q ∈ T := by simp [T, hqU]
    exact ⟨(hc q hq).opens (ht q hq).2, cost hq (fun j e =>
      (Pads.localDiff_bound ..).trans (add_le_add le_rfl (h j).logdeg))⟩

/-! ### Branch & Active -/

section Branch
open scoped Classical

variable {F K L : Amb} [NumberField K] {q : Nat.Primes} {σ τ : Gal(K/ℚ)}

def active (F K : Amb) [NumberField K] : Finset Gal(K/ℚ) :=
  (Set.toFinite {σ | Fixes (above σ) F}).toFinset

lemma active_iff : σ ∈ active F K ↔ Fixes (above σ) F :=
  Set.Finite.mem_toFinset _

def branch (F : Amb) (σ : Gal(K/ℚ)) : fixer F :=
  if h : Fixes (above σ) F then ⟨above σ, h⟩ else 1

lemma branch_off (h : σ ∉ active F K) : branch F σ = 1 :=
  dif_neg (mt active_iff.mpr h)

lemma branch_on (h : σ ∈ active F K) : (branch F σ).val = above σ := by
  rw [branch, dif_pos (active_iff.mp h)]

lemma covers_branch (h : σ ∈ active F K) : Covers (branch F σ).val σ :=
  branch_on h ▸ covers_above σ

lemma active_via (le : F ≤ K) {g : AutC} (hc : Covers g σ) :
    σ ∈ active F K ↔ Fixes g F := by
  rw [active_iff]
  refine forall₂_congr fun x hx => ?_
  have : above σ x = g x := (covers_above σ ⟨x, le hx⟩).trans (hc _).symm
  rw [this]

lemma active_many [NumberField F] (le : F ≤ K) :
    Nat.card Gal(K/ℚ) ≤ Module.finrank ℚ F * (active F K).card := by
  let f (σ : Gal(K/ℚ)) := embC F (above σ)
  let g := Function.invFun f
  suffices h : Nat.card Gal(K/ℚ) ≤ Nat.card ((F →ₐ[ℚ] ℂ) × active F K) by
    rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := F →ₐ[ℚ] ℂ), AlgHom.card,
      Nat.card_eq_fintype_card (α := ↥(active F K)), Fintype.card_coe] at h
  refine Nat.card_le_card_of_surjective (fun t => g t.1 * t.2.val) (fun σ => ?_)
  let τ := g (f σ)
  have ht : f τ = f σ := Function.invFun_eq ⟨σ, rfl⟩
  have ha : τ⁻¹ * σ ∈ active F K :=
    (active_via le ((covers_above τ).inv.mul (covers_above σ))).mpr (embC_eq.mp ht)
  exact ⟨(f σ, ⟨_, ha⟩), mul_inv_cancel_left τ σ⟩

lemma active_both [NumberField F] (le : F ≤ K) (hu : Unram F q)
    {w : FinEmb K q} (hi : IsInertia w (σ * τ⁻¹)) :
    σ ∈ active F K ↔ τ ∈ active F K := by
  have : Pads := pads
  obtain ⟨e, rfl⟩ := padRes_surjective K q w
  obtain ⟨g, hg, hc⟩ := Spec.lift_inertia hi
  have hf := Pads.unram_iff_inertia.mp hu e g hg
  have hc' := hc.mul (covers_above τ)
  rw [inv_mul_cancel_right] at hc'
  rw [active_via le hc', active_iff]
  exact ⟨fun h => by simpa using Fixes.mul (Fixes.inv hf) h, Fixes.mul hf⟩

variable {X : Type*}

omit [NumberField K] in
lemma act_cover {A : Action F X} {x : X} (h : A.Defined K x) {g g' : fixer F}
    (hg : Covers g.val σ) (hg' : Covers g'.val σ) :
    A.act g x = A.act g' x :=
  defined_act_congr h fun y hy => (hg ⟨y, hy⟩).trans (hg' _).symm

lemma branch_inertia {A : Action F X} {x : X}
    [NumberField F] (le : F ≤ K) (hu : Unram F q)
    (h : A.Defined K x)
    (hfix : ∀ (e : Pad q) (g i : fixer F), g.val ∈ SF.inertia e →
      A.act g (A.act i x) = A.act i x)
    {w : FinEmb K q} (hi : IsInertia w (σ * τ⁻¹)) :
    A.act (branch F σ) x = A.act (branch F τ) x := by
  obtain ⟨e, rfl⟩ := padRes_surjective K q w
  have hb := active_both le hu hi
  by_cases ha : τ ∈ active F K
  · have : Pads := pads
    obtain ⟨g, hg, hc⟩ := Spec.lift_inertia hi
    let i : fixer F := ⟨g, Pads.unram_iff_inertia.mp hu e g hg⟩
    rw [← hfix e i (branch F τ) hg, ← A.act_mul]
    have hc' := hc.mul (covers_branch ha)
    rw [inv_mul_cancel_right] at hc'
    exact act_cover h (covers_branch (hb.mpr ha)) hc'
  · rw [branch_off (mt hb.mp ha), branch_off ha]

variable [AddCommGroup X] {A : GAction F X}

/-- One horizontal and one vertical point on a twist. -/
structure Term (A : GAction F X) where
  T : Twist A
  hor : X
  ver : X

namespace Term

variable (t : Term A)

def arg (g : fixer F) : X := t.ver - t.T.act g⁻¹ t.hor

def z (σ : Gal(K/ℚ)) : X :=
  if σ ∈ active F K then t.arg (branch F σ) else 0

lemma z_off (h : σ ∉ active F K) : t.z σ = 0 := if_neg h
lemma z_on (h : σ ∈ active F K) : t.z σ = t.arg (branch F σ) := if_pos h

omit [NumberField K] in
lemma conjugate [IsGalois ℚ K] (h : t.T.toAction.Defined K t.hor) (g : fixer F) :
    t.T.toAction.Defined K (t.T.act g t.hor) :=
  SF.Ram.map_of_normal (K := K) g.val ▸ defined_act h g

omit [NumberField K] in
lemma arg_defined [IsGalois ℚ K]
    (h : t.T.toAction.Defined K t.hor) (v : t.T.toAction.Defined K t.ver) (g : fixer F) :
    A.Defined K (t.arg g) :=
  twist_defined_sub_twist v (t.conjugate h _)

lemma movement [NumberField F] (le : F ≤ K) (hu : Unram F q) (leL : L ≤ K)
    (h : t.T.toAction.Defined L t.hor)
    {e : Pad q} (hi : IsInertia (padRes K e) (σ * τ⁻¹)) (hne : t.z σ ≠ t.z τ) :
    τ ∈ active F K ∧ ∃ g ∈ SF.inertia e, ¬ Fixes g L := by
  have hb := active_both le hu hi
  have ha : τ ∈ active F K := by
    by_contra ha
    exact hne ((t.z_off (mt hb.mp ha)).trans (t.z_off ha).symm)
  obtain ⟨g, hg, hc⟩ := Spec.lift_inertia hi
  have : Pads := pads
  refine ⟨ha, g, hg, fun hf => hne ?_⟩
  let i : fixer F := ⟨g, Pads.unram_iff_inertia.mp hu e g hg⟩
  have hc' := hc.mul (covers_branch ha)
  rw [inv_mul_cancel_right] at hc'
  have eq : t.T.act (branch F σ)⁻¹ t.hor =
      t.T.act (i * branch F τ)⁻¹ t.hor :=
    act_cover (defined_mono h leL) (covers_branch (hb.mpr ha)).inv hc'.inv
  rw [t.z_on (hb.mpr ha), t.z_on ha, arg, arg, eq, mul_inv_rev,
    t.T.act_mul, h i⁻¹ (Fixes.inv hf)]

lemma difference (h : t.T.toAction.Defined K t.hor)
    (hs : σ ∈ active F K) (ht : τ ∈ active F K)
    (e : Pad q) {g : fixer F} (hg : g.val ∈ SF.inertia e) (hc : Covers g.val (σ⁻¹ * τ)) :
    let x := t.T.ctr e - t.T.act (branch F τ)⁻¹ t.hor
    t.z σ - t.z τ = A.act g x - x := by
  dsimp only
  have hc' := hc.mul (covers_branch ht).inv
  rw [mul_inv_cancel_right] at hc'
  have eq : t.T.act (g * (branch F τ)⁻¹) t.hor =
      t.T.act (branch F σ)⁻¹ t.hor := act_cover h hc' (covers_branch hs).inv
  rw [← twist_sub_act t.T, t.T.defined_ctr e g (fixes_padQ_of_inertia hg),
    ← t.T.act_mul, eq, t.z_on hs, t.z_on ht, arg, arg]
  abel

end Term
end Branch

/-! ### Pole (Bridge.Pole) -/

section Pole
open IntermediateField

/-- More than n residue classes are represented. -/
def LargeResidue (K : Amb) {q : Nat.Primes} (e : Pad q) (n : ℕ) : Prop :=
  ∃ S : Set ℂ, S.Finite ∧ n < S.ncard ∧ (∀ x ∈ S, x ∈ K ∧ ‖e x‖ ≤ 1) ∧
    S.Pairwise (fun x y => ‖e (x - y)‖ = 1)

lemma largeResidue {K : Amb} {q : Nat.Primes} (e : Pad q) (n : ℕ)
    {ζ : ℂ} (hK : ζ ∈ K) (h : ‖e ζ‖ ≤ 1)
    (ho : n < orderOf (cpRed q ⟨e ζ, h⟩)) : LargeResidue K e n := by
  let f (i : Fin (n + 1)) := ζ ^ i.val
  have sep (i j : Fin (n + 1)) (hne : i ≠ j) : ‖e (f i - f j)‖ = 1 := by
    unfold f
    rw [map_sub, map_pow, map_pow]
    exact residue_pow_sep ⟨e ζ, h⟩ (by omega : i.val < _) (by omega : j.val < _)
      (fun he => hne (Fin.ext he))
  have inj : Function.Injective f := by
    intro i j eq
    by_contra hne
    simpa [eq] using sep i j hne
  refine ⟨Set.range f, Set.finite_range f, ?_, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective inj]; simp
  · rintro _ ⟨i, rfl⟩
    refine ⟨K.pow_mem hK i.val, ?_⟩
    unfold f; rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) h
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact sep i j (fun he => hne (congrArg f he))

private lemma fresh (T : Finset Nat.Primes) : ∃ p : Nat.Primes, p ∉ T :=
  Infinite.exists_notMem_finset T

private lemma calm_root {ζ : ℂ} {N : ℕ} (h : ζ ^ N = 1)
    (L : Amb) [NumberField L] [IsGalois ℚ L] [NumberField ℚ⟮ζ⟯]
    {q : Nat.Primes} (hq : ¬ q.val ∣ N) :
    Calm L (hull (L ⊔ ℚ⟮ζ⟯)) q := by
  refine ⟨le_sup_left.trans (le_hull _), fun e g hg hf => ?_⟩
  rw [SF.Spec.fixes_hull_iff]
  intro z
  rw [fixes_sup, SF.Spec.fixes_conj, fixes_adjoin]
  refine ⟨fun _ hx => hf _ (map_mem_galois L z hx), ?_⟩
  rintro x (rfl : x = ζ)
  exact z.symm_apply_eq.mpr (hg (z x) ((le_sup_right : _ ≤ ur e) (subset_adjoin _ _
    ⟨N, hq, by rw [← map_pow, h, map_one]⟩)))

private lemma pole_bound {ι : Type*} [Fintype ι] {L : Amb} [NumberField L]
    (c : ι → ℂ) (hc : ∀ i, c i ∈ L)
    (a : ι → ℕ) (ha : Function.Injective a) (q : Nat.Primes) :
    ∃ B : ℕ, ∀ (e : Pad q) (ζ : ℂ) (h : ‖e ζ‖ ≤ 1),
      B < orderOf (cpRed q ⟨e ζ, h⟩) → ∀ i,
      ‖e (c i)‖ ≤ ‖e (∑ j, ζ ^ a j * c j)‖ := by
  classical
  letI : Fintype (FinEmb L q) := Fintype.ofFinite _
  choose N hN using fun (v : FinEmb L q) => avoid a ha (fun i => v ⟨c i, hc i⟩)
  refine ⟨Finset.univ.sup N, fun e ζ h ho i => ?_⟩
  simp only [map_sum, map_mul, map_pow]
  exact hN (padRes L e) ⟨e ζ, h⟩
    ((Finset.le_sup (f := N) (Finset.mem_univ _)).trans_lt ho) i

private lemma order_bound (l m : Nat.Primes) (hlm : l ≠ m)
    (t : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (l.val ^ t * m.val ^ t))
    {q : Nat.Primes} (e : Pad q) (h : ‖e ζ‖ ≤ 1) :
    t < orderOf (cpRed q ⟨e ζ, h⟩) := by
  have ord (l m : Nat.Primes) (neq : q ≠ l)
      (hζ : IsPrimitiveRoot ζ (l.val ^ t * m.val ^ t)) :
      t < orderOf (cpRed q ⟨e ζ, h⟩) := by
    refine lt_of_lt_of_le (b := l.val ^ t)
      ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left l.property.two_le t)) ?_
    apply residue_order_ge (b := m.val ^ t)
    · exact fun hd => neq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property l.property).mp
        (q.property.dvd_of_dvd_pow hd)))
    · exact Nat.mul_pos (pow_pos l.property.pos _) (pow_pos m.property.pos _)
    · exact hζ.map_of_injective e.injective
  by_cases he : q = l
  · exact ord m l (he ▸ hlm) (Nat.mul_comm .. ▸ hζ)
  exact ord l m he hζ

lemma pole {ι : Type*} [Fintype ι] {L : Amb} [NumberField L] [IsGalois ℚ L]
    (T : Finset Nat.Primes)
    (Z : Set (ι → ℂ)) (hf : Z.Finite) (hc : ∀ c ∈ Z, ∀ i, c i ∈ L)
    (a : ι → ℕ) (ha : Function.Injective a) (n : ℕ) :
    ∃ (K : Amb) (_ : NumberField K) (_ : IsGalois ℚ K) (ζ : ℂ),
      L ≤ K ∧ ζ ∈ K ∧ (∃ k : ℕ, 0 < k ∧ ζ ^ k = 1) ∧
      (∀ q ∈ T, Calm L K q) ∧
      ∀ q, q ∈ T ∨ ¬ Unram K q → ∀ e : Pad q,
        LargeResidue K e n ∧ ∀ c ∈ Z, ∀ i,
          ‖e (c i)‖ ≤ ‖e (∑ j, ζ ^ a j * c j)‖ := by
  classical
  obtain ⟨S, hS⟩ := out_finset (cofinite_unram L)
  obtain ⟨l, hl⟩ := fresh T
  obtain ⟨m, hm⟩ := fresh (insert l T)
  simp only [Finset.mem_insert, not_or] at hm
  let U := insert l (insert m (T ∪ S))
  letI := hf.fintype
  choose B hB using fun q (c : Z) => pole_bound _ (hc c.1 c.2) a ha q
  let t := max n (U.sup (fun q => Finset.univ.sup (B q)))
  have hpos : 0 < l.val ^ t * m.val ^ t :=
    Nat.mul_pos (pow_pos l.property.pos _) (pow_pos m.property.pos _)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (l.val ^ t * m.val ^ t) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ hpos.ne'⟩
  have haζ : ζ ∈ alg := by
    apply mem_algebraicClosure_iff.mpr
    exact .of_pow hpos (by rw [hζ.pow_eq_one]; exact isAlgebraic_one)
  haveI : NumberField ℚ⟮ζ⟯ := numberField_adjoin (Set.finite_singleton _) (by simpa using haζ)
  let K := hull (L ⊔ ℚ⟮ζ⟯)
  have mem : ζ ∈ K := adjoin_simple_le_iff.mp (le_sup_right.trans (le_hull _))
  have calm (q : Nat.Primes) (h₁ : q ≠ l) (h₂ : q ≠ m) : Calm L K q := by
    apply calm_root hζ.pow_eq_one
    intro hd
    rcases q.property.dvd_mul.mp hd with hd | hd
    · exact h₁ (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property l.property).mp
        (q.property.dvd_of_dvd_pow hd)))
    · exact h₂ (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property m.property).mp
        (q.property.dvd_of_dvd_pow hd)))
  refine ⟨K, inferInstance, inferInstance, ζ, le_sup_left.trans (le_hull _), mem,
    ⟨_, hpos, hζ.pow_eq_one⟩,
    fun q hq => calm q (ne_of_mem_of_not_mem hq hl) (ne_of_mem_of_not_mem hq hm.2), ?_⟩
  intro q hq e
  have hu : q ∈ U := by
    by_contra h
    simp only [U, Finset.mem_insert, Finset.mem_union, not_or] at h
    exact (hq.resolve_left h.2.2.1) ((calm q h.1 h.2.1).unram (hS q h.2.2.2))
  have h := (prim_norm hpos.ne' (hζ.map_of_injective e.injective)).le
  have ho := order_bound l m (Ne.symm hm.1) t ζ hζ e h
  refine ⟨largeResidue e n mem h ((le_max_left ..).trans_lt ho), fun c hcz => ?_⟩
  have hle : B q ⟨c, hcz⟩ ≤ t :=
    (Finset.le_sup (f := B q) (Finset.mem_univ _)).trans
      ((Finset.le_sup (f := fun q => Finset.univ.sup (B q)) hu).trans (le_max_right ..))
  exact hB q ⟨c, hcz⟩ e ζ h (hle.trans_lt ho)

end Pole

end Bridge
end Conjectures.Bsd.ShaAvBridgeV1
