import Conjectures.Bsd.ShaAvArenaV2BridgeNoSimpleBad.M09SpecCore

/-!
Mechanically bundled verbatim port of:
  - OAI.NumberTheory.RankCircuits.EC.Quadratic
  - OAI.NumberTheory.ShaFiniteness.Green.World (lemmas reusing ShaAvCoarseV1 defs)
  - OAI.NumberTheory.ShaFiniteness.Green.Asum (lemmas reusing ShaAvCoarseV1 defs)
  - nonpos_of_quadratic, quadratic_cauchy (from Green.Local / Green.Height)

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvBridgeV1.RC.EC

variable {G : Type*} [AddCommGroup G]

def Quadratic (f : G → ℝ) : Prop :=
  ∀ x y, f (x + y) + f (x - y) = 2 * (f x + f y)

namespace Quadratic

variable {f : G → ℝ}

lemma zero (h : Quadratic f) : f 0 = 0 := by
  have := h 0 0
  simp only [add_zero, sub_zero] at this
  linarith

lemma dbl (h : Quadratic f) (x) : f (x + x) = 4 * f x := by
  have := h x x; rw [sub_self, h.zero] at this; linarith

lemma neg (h : Quadratic f) (x) : f (-x) = f x := by
  have := h 0 x; rw [zero_add, zero_sub, h.zero] at this; linarith

lemma nsmul (h : Quadratic f) (n : ℕ) (x) : f (n • x) = n ^ 2 * f x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [h.zero]
  | one => simp
  | more n ih ih' =>
    have := h ((n + 1) • x) x
    rw [ih', show (n + 1) • x - x = n • x by simp [add_smul], ih, ← succ_nsmul] at this
    push_cast at *
    linarith

lemma zsmul (h : Quadratic f) (n : ℤ) (x) : f (n • x) = n ^ 2 * f x := by
  cases n with
  | ofNat => simpa using h.nsmul _ x
  | negSucc => simp [negSucc_zsmul, h.neg, h.nsmul]; left; ring

lemma tors (h : Quadratic f) {x} (hx : IsOfFinAddOrder x) : f x = 0 := by
  have eq := h.nsmul (addOrderOf x) x
  rw [addOrderOf_nsmul_eq_zero, h.zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hx.addOrderOf_pos.ne'))

lemma triple (h : Quadratic f) (x y z) :
    f (x + y + z) = f (x + y) + f (y + z) + f (x + z) - f x - f y - f z := by
  have a := h (x + y) z
  have b := h (y + z) x
  have c := h y (x - z)
  rw [show y + z + x = x + y + z by abel] at b
  rw [show y + (x - z) = x + y - z by abel, show y - (x - z) = y + z - x by abel] at c
  linarith [h x z]

def diff (h : Quadratic f) (x : G) : G →+ ℝ where
  toFun y := f (x + y) - f x - f y
  map_zero' := by simp [h.zero]
  map_add' y z := by rw [← add_assoc, h.triple]; ring

lemma diff_apply (h : Quadratic f) (x y) : h.diff x y = f (x + y) - f x - f y := rfl

lemma symm (h : Quadratic f) (x y) : h.diff x y = h.diff y x := by
  rw [diff_apply, diff_apply, add_comm]; ring

lemma add_tors (h : Quadratic f) (x) {y} (hy : IsOfFinAddOrder y) : f (x + y) = f x := by
  have eq : h.diff x y = 0 := by
    have e : addOrderOf y • h.diff x y = 0 := by
      rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
    exact (smul_eq_zero.mp e).resolve_left hy.addOrderOf_pos.ne'
  rw [diff_apply, h.tors hy, sub_zero] at eq
  exact sub_eq_zero.mp eq

end Quadratic

end Conjectures.Bsd.ShaAvBridgeV1.RC.EC

namespace Conjectures.Bsd.ShaAvBridgeV1.SF

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvBridgeV1
open Conjectures.Bsd.ShaAvBridgeV1.RC Conjectures.Bsd.ShaAvBridgeV1.RC.EC Filter

variable {K L : Amb} {α : Type*}

lemma v_wact (w : World) (g : AutC) (x) : (wact w g).v x = w.v (g x) := by
  cases w <;> rfl

lemma wact_mul (w : World) (g h : AutC) :
    wact w (g * h) = wact (wact w g) h := by cases w <;> rfl

lemma wact_one (w : World) : wact w 1 = w := by cases w <;> rfl

def restrictPlace {K₀ L₀ : Type*} [Field K₀] [Field L₀]
    (i : K₀ →+* L₀) : Place L₀ → Place K₀
  | .arch v => .arch (v.comp i)
  | .fin v => .fin ⟨v.1, v.2.comp i⟩

private lemma cofinite_restrict {K₀ L₀ : Type*} [Field K₀] [Field L₀]
    [NumberField K₀] [NumberField L₀] {f : Place K₀ → ℝ}
    (i : K₀ →+* L₀) (hf : ∀ᶠ v in cofinite, f v = 0) :
    ∀ᶠ v in cofinite, f (restrictPlace i v) = 0 := by
  rw [cofinite_place, cofinite_finPlace] at hf ⊢
  exact hf.mono fun p hp v => hp (v.comp i)

open scoped BigOperators in
private lemma psum_expect {K₀ : Type*} [Field K₀] [NumberField K₀] {f : Place K₀ → ℝ}
    (s : Finset Nat.Primes) (hf : ∀ p ∉ s, ∀ v, f (.fin ⟨p, v⟩) = 0) :
    psum f = (𝔼 v, f (.arch v)) + ∑ p ∈ s, 𝔼 v, f (.fin ⟨p, v⟩) := by
  rw [psum_finite s hf]
  have hcA : Fintype.card (Arch K₀) = Module.finrank ℚ K₀ :=
    (congrArg (@Fintype.card (Arch K₀)) (Subsingleton.elim _ _)).trans
      (NumberField.Embeddings.card K₀ ℂ)
  have hcF (p : Nat.Primes) : Fintype.card (FinEmb K₀ p) = Module.finrank ℚ K₀ :=
    (congrArg (@Fintype.card (FinEmb K₀ p)) (Subsingleton.elim _ _)).trans
      (NumberField.Embeddings.card K₀ (Cp p))
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, hcA, hcF, add_div, Finset.sum_div]

private lemma psum_restrict {K₀ L₀ : Type*} [Field K₀] [Field L₀]
    [NumberField K₀] [NumberField L₀] {f : Place K₀ → ℝ}
    (i : K₀ →+* L₀) (hf : ∀ᶠ v in cofinite, f v = 0) :
    psum (fun v => f (restrictPlace i v)) = psum f := by
  rw [cofinite_place, cofinite_finPlace, eventually_cofinite] at hf
  have h : ∀ p ∉ hf.toFinset, ∀ v, f (.fin ⟨p, v⟩) = 0 := by simp
  rw [psum_expect hf.toFinset (fun p hp v => h p hp (v.comp i)), psum_expect _ h]
  exact congrArg₂ (· + ·)
    (SF.Ram.expect_embeddings_restrict i fun v => f (.arch v))
    (Finset.sum_congr rfl fun p _ => SF.Ram.expect_embeddings_restrict i fun v => f (.fin ⟨p, v⟩))

lemma place_surjective (K : Amb) [NumberField K] : Function.Surjective (place K) := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  rintro (v | ⟨p, v⟩)
  · obtain ⟨e, he⟩ := extend_pair K.val.toRingHom v
    exact ⟨.inf e, congrArg Place.arch (RingHom.ext he)⟩
  · have : Fact p.val.Prime := ⟨p.property⟩
    obtain ⟨e, he⟩ := extend_pair_Cp K.val.toRingHom v
    exact ⟨.fin e, congrArg (fun u => Place.fin ⟨p, u⟩) (RingHom.ext he)⟩

lemma place_abs (w : World) (x : K) :
    (place K w).abs x = w.v x := by cases w <;> rfl

lemma restrict_place (h : K ≤ L) (w : World) :
    restrictPlace (IntermediateField.inclusion h).toRingHom (place L w) = place K w := by
  cases w <;> rfl

lemma place_wact (w : World) (g : AutC) :
    place K (wact w g) = restrictPlace (K.equivMap g.toRingHom.toRatAlgHom).toRingHom
      (place (K.map g.toRingHom.toRatAlgHom) w) := by
  cases w <;> rfl

lemma place_eq_iff {w w'} :
    place K w = place K w' ↔ ∃ g, Fixes g K ∧ w = wact w' g := by
  constructor
  · cases w <;> cases w' <;> simp only [place, Place.arch.injEq, Place.fin.injEq]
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

lemma over_iff {f : World → α} :
    Over K f ↔ ∀ w g, Fixes g K → f (wact w g) = f w := by
  refine ⟨fun h w g hg => h (place_eq_iff.mpr ⟨g, hg, rfl⟩), fun h w w' hww' => ?_⟩
  obtain ⟨g, hg, rfl⟩ := place_eq_iff.mp hww'
  exact h _ _ hg

lemma over_place (f : Place K → α) : Over K (fun w => f (place K w)) :=
  fun _ _ h => congrArg f h

lemma Over.mono {f : World → α} (hf : Over K f) (h : K ≤ L) : Over L f :=
  over_iff.mpr fun w g hg => over_iff.mp hf w g (Fixes.mono hg h)

lemma cofinite_place_iff [NumberField K] {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔
      ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, P (place K (.fin e)) := by
  rw [cofinite_place, cofinite_finPlace]
  apply eventually_congr (Eventually.of_forall _)
  intro p
  refine ⟨fun h e => h _, fun h v => ?_⟩
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨e, he⟩ := extend_pair_Cp K.val.toRingHom v
  have hv : e.toRingHom.comp K.val.toRingHom = v := RingHom.ext he
  rw [← hv]
  exact h e

def liftWorld [NumberField K] (v : Place K) : World :=
  (place_surjective K v).choose

lemma place_liftWorld [NumberField K] (v : Place K) :
    place K (liftWorld v) = v := (place_surjective K v).choose_spec

lemma Over.lift_place [NumberField K] {f : World → α} (hf : Over K f) (w) :
    f (liftWorld (place K w)) = f w := hf (place_liftWorld _)

namespace WFinite

lemma place [NumberField K] {f : Place K → ℝ} (hf : ∀ᶠ v in cofinite, f v = 0) :
    WFinite (fun w => f (place K w)) :=
  ⟨⟨K, inferInstance, over_place f⟩, cofinite_place_iff.mp hf⟩

variable {f g : World → ℝ}

lemma lift_cofinite (hf : WFinite f) [NumberField K] (hK : Over K f) :
    ∀ᶠ v : Place K in cofinite, f (liftWorld v) = 0 := by
  rw [cofinite_place_iff]
  have heq (p : Nat.Primes) (e : ℂ ≃+* Cp p) :
      f (liftWorld (ShaAvCoarseV1.place K (.fin e))) = f (.fin e) := Over.lift_place hK (.fin e)
  simp_rw [heq]
  exact hf.fin

lemma wact (hf : WFinite f) (e : AutC) : WFinite (fun w => f (ShaAvCoarseV1.wact w e)) := by
  obtain ⟨K, _, hK⟩ := hf.field
  refine ⟨⟨K.map e.toRingHom.toRatAlgHom, inferInstance, fun w w' h => hK ?_⟩,
    hf.fin.mono fun _ h _ => h _⟩
  rw [place_wact, place_wact, h]

lemma congr (hf : WFinite f) (h : ∀ w, f w = g w) : WFinite g := funext h ▸ hf

lemma zero : WFinite (fun _ => 0) :=
  ⟨⟨⊥, inferInstance, fun _ _ _ => rfl⟩, Eventually.of_forall fun _ _ => rfl⟩

lemma field₂ (hf : WFinite f) (hg : WFinite g) :
    ∃ K : Amb, NumberField K ∧ Over K f ∧ Over K g := by
  obtain ⟨K, _, hK⟩ := hf.field
  obtain ⟨L, _, hL⟩ := hg.field
  exact ⟨K ⊔ L, inferInstance, Over.mono hK le_sup_left, Over.mono hL le_sup_right⟩

lemma map₂ (hf : WFinite f) (hg : WFinite g) (op : ℝ → ℝ → ℝ) (h : op 0 0 = 0) :
    WFinite (fun w => op (f w) (g w)) := by
  obtain ⟨K, _, hf', hg'⟩ := WFinite.field₂ hf hg
  refine ⟨⟨K, inferInstance, fun _ _ h => congrArg₂ op (hf' h) (hg' h)⟩, ?_⟩
  filter_upwards [hf.fin, hg.fin] with p hf hg e
  rw [hf, hg, h]

lemma add (hf : WFinite f) (hg : WFinite g) : WFinite (fun w => f w + g w) :=
  map₂ hf hg (· + ·) (by simp)

lemma sub (hf : WFinite f) (hg : WFinite g) : WFinite (fun w => f w - g w) :=
  map₂ hf hg (· - ·) (by simp)

lemma max (hf : WFinite f) (hg : WFinite g) : WFinite (fun w => f w ⊔ g w) :=
  map₂ hf hg (· ⊔ ·) (by simp)

lemma min (hf : WFinite f) (hg : WFinite g) : WFinite (fun w => f w ⊓ g w) :=
  map₂ hf hg (· ⊓ ·) (by simp)

lemma mul (hf : WFinite f) (hg : WFinite g) : WFinite (fun w => f w * g w) :=
  map₂ hf hg (· * ·) (by simp)

lemma neg (hf : WFinite f) : WFinite (fun w => -f w) :=
  map₂ hf hf (fun x _ => -x) (by simp)

lemma const_mul (hf : WFinite f) (a : ℝ) : WFinite (fun w => a * f w) :=
  map₂ hf hf (fun x _ => a * x) (by simp)

lemma mul_const (hf : WFinite f) (a : ℝ) : WFinite (fun w => f w * a) :=
  map₂ hf hf (fun x _ => x * a) (by simp)

lemma sum {ι : Type*} {f : ι → World → ℝ} {s : Finset ι}
    (hf : ∀ i ∈ s, WFinite (f i)) :
    WFinite (fun w => ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    simp only [Finset.sum_insert hi]
    exact add hf.1 (ih hf.2)

lemma finite_range (hf : WFinite f) : (Set.range f).Finite := by
  obtain ⟨K, _, hK⟩ := hf.field
  have h : {v : Place K | f (liftWorld v) ≠ 0}.Finite := lift_cofinite hf hK
  apply ((h.image (fun v => f (liftWorld v))).insert 0).subset
  rintro _ ⟨w, rfl⟩
  rw [← Over.lift_place hK w]
  by_cases h0 : f (liftWorld (ShaAvCoarseV1.place K w)) = 0
  · exact Or.inl h0
  · exact Or.inr ⟨ShaAvCoarseV1.place K w, h0, rfl⟩

end WFinite

/-! ## Asum lemmas -/

variable {f g : World → ℝ}

private lemma lift_psum_le_field (hf : WFinite f) [NumberField K] [NumberField L]
    (hK : Over K f) (h : K ≤ L) :
    psum (fun v : Place K => f (liftWorld v)) =
      psum (fun v : Place L => f (liftWorld v)) := by
  rw [← psum_restrict (IntermediateField.inclusion h).toRingHom (WFinite.lift_cofinite hf hK)]
  exact congrArg psum (funext fun v => hK (by rw [place_liftWorld, ← restrict_place h,
    place_liftWorld]))

lemma asum_spec :
    ∀ (K : Amb) [NumberField K] (f : Place K → ℝ), (∀ᶠ v in cofinite, f v = 0) →
      asum (fun w => f (place K w)) = psum f := by
  let D : Submodule ℝ (World → ℝ) :=
    { carrier := {f | WFinite f}, zero_mem' := WFinite.zero, add_mem' := WFinite.add,
      smul_mem' := fun a _ h => WFinite.const_mul h a }
  have hf (x : D) : WFinite x.val := x.property
  have hex (x : D) : ∃ a, ∀ (K : Amb) [NumberField K], Over K x.val →
      a = psum (fun v : Place K => x.val (liftWorld v)) := by
    obtain ⟨K, _, hK⟩ := (hf x).field
    exact ⟨_, fun L _ hL => (lift_psum_le_field (hf x) hK (L := K ⊔ L) le_sup_left).trans
      (lift_psum_le_field (hf x) hL le_sup_right).symm⟩
  choose a ha using hex
  let l : D →ₗ[ℝ] ℝ :=
    { toFun := a
      map_add' := fun x y => by
        obtain ⟨K, _, hx, hy⟩ := WFinite.field₂ (hf x) (hf y)
        rw [ha x K hx, ha y K hy, ha (x + y) K (fun _ _ h => congrArg₂ (· + ·) (hx h) (hy h))]
        exact psum_add (WFinite.lift_cofinite (hf x) hx) (WFinite.lift_cofinite (hf y) hy)
      map_smul' := fun b x => by
        obtain ⟨K, _, hx⟩ := (hf x).field
        rw [ha x K hx, ha (b • x) K (fun _ _ h => congrArg (b * ·) (hx h))]
        simp only [RingHom.id_apply, smul_eq_mul, psum, ← mul_div_assoc, mul_finsum]
        rfl }
  obtain ⟨l', hl⟩ := l.exists_extend
  let P (l : (World → ℝ) →ₗ[ℝ] ℝ) :=
    ∀ (K : Amb) [NumberField K] (f : Place K → ℝ), (∀ᶠ v in cofinite, f v = 0) →
      l (fun w => f (place K w)) = psum f
  refine Classical.epsilon_spec (p := P) ⟨l', fun K _ f h => ?_⟩
  let x : D := ⟨_, WFinite.place h⟩
  exact (LinearMap.congr_fun hl x).trans ((ha x K (over_place f)).trans (congrArg psum
    (funext fun v => congrArg f (place_liftWorld v))))

lemma asum_congr (h : ∀ w, f w = g w) : asum f = asum g :=
  congrArg _ (funext h)

lemma asum_zero : asum (fun _ => 0) = 0 := map_zero _

lemma asum_add (f g) :
    asum (fun w => f w + g w) = asum f + asum g := map_add ..

lemma asum_neg (f) : asum (fun w => -f w) = -asum f := map_neg ..

lemma asum_sub (f g) :
    asum (fun w => f w - g w) = asum f - asum g := map_sub ..

lemma asum_const_mul (a : ℝ) (f) : asum (fun w => a * f w) = a * asum f :=
  map_smul asum a f

lemma asum_mul_const (f) (a : ℝ) : asum (fun w => f w * a) = asum f * a := by
  simp_rw [mul_comm _ a]; exact asum_const_mul ..

lemma asum_sum {ι : Type*} (s : Finset ι) (f : ι → World → ℝ) :
    asum (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, asum (f i) := by
  rw [← map_sum]; exact asum_congr fun _ => (Finset.sum_apply ..).symm

lemma asum_lift (hf : WFinite f) [NumberField K] (hK : Over K f) :
    asum f = psum (fun v : Place K => f (liftWorld v)) := by
  rw [← asum_spec K _ (WFinite.lift_cofinite hf hK)]
  exact asum_congr fun w => (Over.lift_place hK w).symm

lemma asum_nonneg (hf : WFinite f) (h : ∀ w, 0 ≤ f w) : 0 ≤ asum f := by
  obtain ⟨K, _, hK⟩ := hf.field
  rw [asum_lift hf hK]
  exact psum_nonneg fun _ => h _

lemma asum_mono (hf : WFinite f) (hg : WFinite g) (h : ∀ w, f w ≤ g w) :
    asum f ≤ asum g := by
  rw [← sub_nonneg, ← asum_sub]
  exact asum_nonneg (WFinite.sub hg hf) fun w => sub_nonneg.mpr (h w)

lemma asum_wact (hf : WFinite f) (e : AutC) :
    asum (fun w => f (wact w e)) = asum f := by
  obtain ⟨K, _, hK⟩ := hf.field
  let i := (K.equivMap e.toRingHom.toRatAlgHom).toRingHom
  rw [asum_lift hf hK, ← psum_restrict i (WFinite.lift_cofinite hf hK),
    ← asum_spec _ _ (cofinite_restrict i (WFinite.lift_cofinite hf hK))]
  exact asum_congr fun w => hK ((place_wact w e).trans (place_liftWorld _).symm)

lemma over_v {x} (hx : x ∈ K) : Over K (fun w => w.v x) :=
  over_iff.mpr (fun w g hg => by simp [v_wact, hg x hx])

lemma cofinite_v_le_one {x} (hx : x ∈ alg) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, (World.fin e).v x ≤ 1 := by
  obtain ⟨K, _, hK⟩ := exists_numberField hx
  exact cofinite_place_iff.mp (cofinite_abs_le_one (⟨x, hK⟩ : K))

lemma cofinite_v_eq_one {x} (hx : x ∈ alg) (hx0 : x ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, (World.fin e).v x = 1 := by
  obtain ⟨K, _, hK⟩ := exists_numberField hx
  exact cofinite_place_iff.mp (cofinite_abs_eq_one (x := (⟨x, hK⟩ : K))
    (fun h => hx0 (congrArg Subtype.val h)))

lemma WFinite.log_v {x} (hx : x ∈ alg) : WFinite (fun w => Real.log (w.v x)) := by
  obtain ⟨K, _, hK⟩ := exists_numberField hx
  exact WFinite.congr (WFinite.place (cofinite_log (⟨x, hK⟩ : K))) fun w =>
    congrArg Real.log (place_abs w ⟨x, hK⟩)

lemma asum_log_v {x} (hx : x ∈ alg) : asum (fun w => Real.log (w.v x)) = 0 := by
  obtain ⟨K, _, hK⟩ := exists_numberField hx
  rw [← psum_log (⟨x, hK⟩ : K), ← asum_spec K _ (cofinite_log _)]
  exact asum_congr fun w => congrArg Real.log (place_abs w ⟨x, hK⟩).symm

def wbase {α : Type*} (x : α) (f : Nat.Primes → α) : World → α
  | .inf _ => x
  | .fin (p := p) _ => f p

lemma over_wbase {α : Type*} (x : α) (f : Nat.Primes → α) : Over K (wbase x f) :=
  over_iff.mpr fun w _ _ => by cases w <;> rfl

lemma WFinite.wbase (x : ℝ) {f : Nat.Primes → ℝ} (hf : ∀ᶠ p in cofinite, f p = 0) :
    WFinite (wbase x f) :=
  ⟨⟨⊥, inferInstance, over_wbase ..⟩, hf.mono fun _ h _ => h⟩

lemma asum_wbase (x : ℝ) (s : Finset Nat.Primes)
    {f : Nat.Primes → ℝ} (hf : ∀ p ∉ s, f p = 0) :
    asum (wbase x f) = x + ∑ p ∈ s, f p := by
  let g : Place (⊥ : Amb) → ℝ
    | .arch _ => x
    | .fin v => f v.1
  have hg : ∀ᶠ v in cofinite, g v = 0 := by
    rw [cofinite_place, cofinite_finPlace]
    filter_upwards [s.finite_toSet.eventually_cofinite_notMem] with p hp v
    exact hf p hp
  rw [asum_congr (g := fun w => g (place ⊥ w)) (fun w => by cases w <;> rfl),
    asum_spec _ _ hg, psum_expect s (fun p hp _ => hf p hp)]
  simp [g]

def winf (x : ℝ) : World → ℝ := wbase x fun _ => 0

lemma WFinite.winf (x : ℝ) : WFinite (winf x) :=
  WFinite.wbase _ (Eventually.of_forall fun _ => rfl)

lemma asum_winf (x : ℝ) : asum (winf x) = x := by
  rw [winf, asum_wbase _ ∅ (fun _ _ => rfl), Finset.sum_empty, add_zero]

/-! ## Quadratic global inequalities (from Green.Local & Green.Height) -/

lemma nonpos_of_quadratic {G : Type*} [AddCommGroup G] {q : G → ℝ}
    (hq : Quadratic q) {C : ℝ} (hbd : ∀ x, q x ≤ C) (x : G) : q x ≤ 0 := by
  by_contra hx
  push_neg at hx
  obtain ⟨n, hn⟩ := exists_nat_gt (C / q x)
  have h1 : (n : ℝ) ^ 2 * q x ≤ C := by rw [← hq.nsmul]; exact hbd (n • x)
  have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  have : C < (n : ℝ) ^ 2 * q x := by
    calc C < n * q x := (div_lt_iff₀ hx).mp hn
      _ ≤ (n : ℝ) ^ 2 * q x := mul_le_mul_of_nonneg_right h2 hx.le
  linarith

lemma quadratic_cauchy {G : Type*} [AddCommGroup G] {q : G → ℝ}
    (hq : Quadratic q) (hnn : ∀ x, 0 ≤ q x) (x y : G) :
    (q (x + y) - q x - q y) ^ 2 ≤ 4 * q x * q y := by
  have expand (n m : ℤ) :
      0 ≤ (n : ℝ) ^ 2 * q x + (m : ℝ) ^ 2 * q y + (n : ℝ) * (m : ℝ) * hq.diff x y := by
    have hd := hnn (n • x + m • y)
    have hdiff := hq.diff_apply (n • x) (m • y)
    have h1 : hq.diff (n • x) (m • y) = (n : ℝ) * (m : ℝ) * hq.diff x y := by
      have ha : hq.diff (n • x) (m • y) = m • hq.diff (n • x) y := map_zsmul _ _ _
      have hb : hq.diff (n • x) y = hq.diff y (n • x) := hq.symm _ _
      have hc : hq.diff y (n • x) = n • hq.diff y x := map_zsmul _ _ _
      rw [ha, hb, hc, hq.symm y x]
      simp [zsmul_eq_mul]; ring
    rw [hq.zsmul, hq.zsmul, h1] at hdiff
    linarith
  have rat (r : ℚ) : 0 ≤ (r : ℝ) ^ 2 * q x + q y + (r : ℝ) * hq.diff x y := by
    have hd := expand r.num r.den
    have hdpos : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have hr : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
      simpa using Rat.cast_def (K := ℝ) r
    have hdiv : 0 ≤ ((r.num : ℝ) ^ 2 * q x + (r.den : ℝ) ^ 2 * q y +
        (r.num : ℝ) * (r.den : ℝ) * hq.diff x y) / (r.den : ℝ) ^ 2 :=
      div_nonneg hd (sq_nonneg _)
    rw [hr]
    have eq : ((r.num : ℝ) / r.den) ^ 2 * q x + q y + ((r.num : ℝ) / r.den) * hq.diff x y =
        ((r.num : ℝ) ^ 2 * q x + (r.den : ℝ) ^ 2 * q y +
          (r.num : ℝ) * (r.den : ℝ) * hq.diff x y) / (r.den : ℝ) ^ 2 := by
      field_simp [hdpos.ne']
    rw [eq]; exact hdiv
  have real (t : ℝ) : 0 ≤ t ^ 2 * q x + q y + t * hq.diff x y := by
    have hc : IsClosed {t : ℝ | 0 ≤ t ^ 2 * q x + q y + t * hq.diff x y} :=
      isClosed_le continuous_const (by fun_prop)
    have hsub : Set.range (fun r : ℚ => (r : ℝ)) ⊆
        {t : ℝ | 0 ≤ t ^ 2 * q x + q y + t * hq.diff x y} := by
      rintro _ ⟨r, rfl⟩; exact rat r
    have hcl := closure_minimal hsub hc
    rw [Rat.denseRange_cast.closure_range] at hcl
    exact hcl (Set.mem_univ t)
  change (hq.diff x y) ^ 2 ≤ 4 * q x * q y
  by_cases ha : q x = 0
  · have hb : hq.diff x y = 0 := by
      by_contra hne
      have := real (-(q y + 1) / hq.diff x y)
      rw [ha, mul_zero, zero_add] at this
      have : (-(q y + 1) / hq.diff x y) * hq.diff x y = -(q y + 1) := by field_simp [hne]
      linarith
    simp [ha, hb]
  · have hpos : 0 < q x := lt_of_le_of_ne (hnn x) (Ne.symm ha)
    have := real (-hq.diff x y / (2 * q x))
    have eq : (-hq.diff x y / (2 * q x)) ^ 2 * q x + q y +
        (-hq.diff x y / (2 * q x)) * hq.diff x y =
        (4 * q x * q y - (hq.diff x y) ^ 2) / (4 * q x) := by
      field_simp [hpos.ne']; ring
    rw [eq] at this
    have : 0 ≤ 4 * q x * q y - (hq.diff x y) ^ 2 := by
      have := mul_nonneg this (show 0 ≤ 4 * q x by positivity)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    linarith

end Conjectures.Bsd.ShaAvBridgeV1.SF
