import Conjectures.Bsd.ShaAvCoarsePoincareDescent.M03PoincareDescent

/-!
Isolated port part 4/5 (23 upstream modules).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarsePoincareDescent

-- === BEGIN OAI.NumberTheory.RankCircuits.Place.Uniformizer ===
section
/-! # Uniformizers -/


noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open Real

def padRadius (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : ℝ :=
  exp (-log p.val / padE K p)

lemma padRadius_pos : 0 < padRadius K p := exp_pos _

variable [IsGalois ℚ K]

lemma padRadius_lt : padRadius K p < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (log_pos (by exact_mod_cast p.prop.one_lt)))
    (by exact_mod_cast (padE_pos (K := K) (p := p))))

lemma padRadius_pow : padRadius K p ^ padE K p = ‖(p.val : Cp p)‖ := by
  have he : (padE K p : ℝ) ≠ 0 := by exact_mod_cast (padE_pos (K := K) (p := p)).ne'
  rw [padRadius, ← exp_nat_mul, mul_div_cancel₀ _ he, exp_neg, exp_log, cp_norm_p]
  exact_mod_cast p.prop.pos


lemma padCenter_factor (v : FinEmb K p) :
    ∃ I, Ideal.span {(p.val : 𝓞 K)} = padCenter v ^ padE K p * I ∧ ¬ I ≤ padCenter v := by
  have m : (padBase p).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(p.val : 𝓞 K)} := by
    simp [padBase, Ideal.map_span]
  have hn : (padBase p).map (algebraMap ℤ (𝓞 K)) ≠ ⊥ := by rw [m]; simp [p.prop.ne_zero]
  have hu : ¬ IsUnit (padCenter v) := by rw [Ideal.isUnit_iff]; exact Ideal.IsPrime.ne_top inferInstance
  rw [padE, Ideal.ramificationIdxIn_eq_ramificationIdx _ (padCenter v) Gal(K/ℚ),
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity _ _ hn, ← m]
  simp only [← Ideal.dvd_iff_le]
  exact (FiniteMultiplicity.of_not_isUnit hu hn).exists_eq_pow_mul_and_not_dvd

lemma le_padRadius_int (v : FinEmb K p) (x : 𝓞 K) (hx : x ∈ padCenter v) :
    ‖v x‖ ≤ padRadius K p := by
  obtain ⟨I,hi,hn⟩ := padCenter_factor v
  obtain ⟨y,hy,hy'⟩ : ∃ y ∈ I, y ∉ padCenter v := Set.not_subset.mp hn
  rw [mem_padCenter, not_lt] at hy'
  have hz : x ^ padE K p * y ∈ Ideal.span {(p.val : 𝓞 K)} :=
    hi.symm ▸ Ideal.mul_mem_mul (Ideal.pow_mem_pow hx _) hy
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hz
  apply le_of_pow_le_pow_left₀ (padE_pos (K := K) (p := p)).ne' padRadius_pos.le
  rw [padRadius_pow]
  have h := congrArg (fun t : 𝓞 K => ‖v t‖) hz
  simp [norm_mul] at h
  calc
    _ ≤ _ * ‖v y‖ := le_mul_of_one_le_right (by positivity) hy'
    _ ≤ _ := h.le.trans (mul_le_of_le_one_right (norm_nonneg _) (finEmb_norm_le_one ..))

lemma exists_uniform_int (v : FinEmb K p) :
    ∃ x : 𝓞 K, ‖v x‖ = padRadius K p := by
  by_contra! hn
  have h : ∀ n : ℕ, n ≠ 0 → ∀ x ∈ padCenter v ^ n, ‖v (x : 𝓞 K)‖ < padRadius K p ^ n := by
    intro n hp
    induction n, Nat.pos_of_ne_zero hp using Nat.le_induction with
    | base => simpa only [pow_one] using fun x hx => (le_padRadius_int v x hx).lt_of_ne (hn x)
    | succ n hp ih =>
      rw [pow_succ, pow_succ]
      intro x hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro y hy z hz
        have := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (ih (by omega) y hy)
          (le_padRadius_int v z hz) (norm_nonneg _) padRadius_pos
        simpa [norm_mul] using this
      · intro y z h₁ h₂
        change ‖v (↑y + ↑z)‖ < _
        rw [map_add]
        exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..) (max_lt h₁ h₂)
  obtain ⟨I,hi,_⟩ := padCenter_factor v
  have m : (p.val : 𝓞 K) ∈ padCenter v ^ padE K p :=
    (Ideal.mul_le_left (J := I)) (by rw [← hi]; exact Ideal.mem_span_singleton_self _)
  simpa [padRadius_pow] using h _ padE_pos.ne' _ m

lemma le_padRadius (v : FinEmb K p) {x : K} (hx : ‖v x‖ < 1) :
    ‖v x‖ ≤ padRadius K p := by
  obtain ⟨y,hy,_⟩ := weak_single v x hx.le (fun _ => padRadius K p) (fun _ => padRadius_pos)
  have hy' : y ∈ padCenter v := by
    rw [mem_padCenter, ← sub_add_cancel (v y) (v x)]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..)
      (max_lt ((hy v rfl).trans padRadius_lt) hx)
  rw [← sub_add_cancel (v x) (v y)]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  rw [norm_sub_rev]
  exact max_le (hy v rfl).le (le_padRadius_int v y hy')

lemma Unram.le_inv_p (h : Unram K p) (v : FinEmb K p) {x : K} (hx : ‖v x‖ < 1) :
    ‖v x‖ ≤ (p.val : ℝ)⁻¹ := by
  rw [← cp_norm_p, ← padRadius_pow (K := K), unram_iff_padE.mp h, pow_one]
  exact le_padRadius v hx


lemma cp_norm_eq_of_sub_lt {x y : Cp p} (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  apply le_antisymm
  · rw [← sub_add_cancel x y]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h.le le_rfl)
  · have h' := IsUltrametricDist.norm_add_le_max (y - x) x
    rw [sub_add_cancel, norm_sub_rev] at h'
    exact (le_max_iff.mp h').resolve_left h.not_ge

lemma exists_uniform_all (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (p : Nat.Primes) :
    ∃ x : 𝓞 K, ∀ v : FinEmb K p, ‖v x‖ = padRadius K p := by
  let f (u : AbsoluteValue K ℝ) := Classical.epsilon fun x : 𝓞 K => u x = padRadius K p
  have hf (v : FinEmb K p) : ‖v (f (padAV v))‖ = padRadius K p :=
    Classical.epsilon_spec (exists_uniform_int v)
  obtain ⟨x,hx⟩ := weak_int (fun v : FinEmb K p => f (padAV v)) (by intros _ _ h; rw [h])
    (fun _ => finEmb_norm_le_one ..) _ (fun _ => padRadius_pos (K := K) (p := p))
  exact ⟨x, fun v => (cp_norm_eq_of_sub_lt ((hx v).trans_eq (hf v).symm)).trans (hf v)⟩

end OAI.NumberTheory.RankCircuits
end
end
-- === END OAI.NumberTheory.RankCircuits.Place.Uniformizer ===

-- === BEGIN OAI.NumberTheory.ShaAV.Metric.Slack ===
section
/-!
# Slack functions

Multiplicative constants for adelic estimates. Equivalently, a real number
at each place of ℚ which is ≥ 1, equal to one at almost all places. Pointwise
order, product and max.
-/

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Filter

namespace SAV

/-- A slack factor at each place of ℚ, ≥ 1 and trivial almost everywhere. -/
structure Slack where
  toFun : World → ℝ
  one_le' : ∀ w, 1 ≤ toFun w
  wact' : ∀ w g, toFun (OAI.NumberTheory.ShaFiniteness.wact w g) = toFun w
  cofinite' : ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, toFun (.fin e) = 1

namespace Slack

instance : CoeFun Slack (fun _ => World → ℝ) := ⟨toFun⟩

lemma ext {c d : Slack} (h : ∀ w, c w = d w) : c = d := by
  cases c; cases d; congr; exact funext h

variable (c d : Slack)

lemma one_le (w : World) : 1 ≤ c w := c.one_le' w

lemma pos (w : World) : 0 < c w := zero_lt_one.trans_le (c.one_le w)

lemma nonneg (w : World) : 0 ≤ c w := (c.pos w).le

@[simp] lemma wact (w : World) (g : AutC) : c (OAI.NumberTheory.ShaFiniteness.wact w g) = c w := c.wact' w g

lemma cofinite :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, c (.fin e) = 1 :=
  c.cofinite'


lemma same_inf (e e' : AutC) : c (.inf e) = c (.inf e') := by
  have : Conjectures.Bsd.ShaAvCoarseV1.World.inf e = OAI.NumberTheory.ShaFiniteness.wact (.inf e') (e.trans e'.symm) :=
    congrArg Conjectures.Bsd.ShaAvCoarseV1.World.inf (RingEquiv.ext fun x => by simp)
  rw [this, wact]

lemma same_fin {p : Nat.Primes} (e e' : ℂ ≃+* Cp p) : c (.fin e) = c (.fin e') := by
  have : Conjectures.Bsd.ShaAvCoarseV1.World.fin e = OAI.NumberTheory.ShaFiniteness.wact (.fin e') (e.trans e'.symm) :=
    congrArg Conjectures.Bsd.ShaAvCoarseV1.World.fin (RingEquiv.ext fun x => by simp)
  rw [this, wact]

lemma isOver (K : Amb) : Over K c := over_iff.mpr fun _ _ _ => c.wact ..

lemma wFinite_log : WFinite (fun w => Real.log (c w)) := by
  refine ⟨⟨⊥, inferInstance, fun _ _ h => congrArg _ (c.isOver ⊥ h)⟩, ?_⟩
  filter_upwards [c.cofinite] with p hp e
  rw [hp, Real.log_one]

def map₂ (f : ℝ → ℝ → ℝ) (hf : f 1 1 = 1)
    (hle : ∀ w, 1 ≤ f (c w) (d w)) : Slack where
  toFun w := f (c w) (d w)
  one_le' := hle
  wact' w g := by rw [wact, wact]
  cofinite' := by
    filter_upwards [c.cofinite, d.cofinite] with p hc hd e
    rw [hc, hd, hf]

lemma toFun_injective : Function.Injective toFun :=
  fun _ _ h => ext fun w => congrFun h w

instance : PartialOrder Slack := PartialOrder.lift toFun toFun_injective

variable {c d} in
lemma le_def : c ≤ d ↔ ∀ w, c w ≤ d w := .rfl

instance : One Slack :=
  ⟨⟨1, fun _ => le_rfl, fun _ _ => rfl, Eventually.of_forall fun _ _ => rfl⟩⟩


instance : Inhabited Slack := ⟨1⟩

instance : Mul Slack :=
  ⟨fun c d => c.map₂ d (· * ·) (one_mul _) fun w => one_le_mul_of_one_le_of_one_le
    (c.one_le w) (d.one_le w)⟩

instance : Pow Slack ℕ :=
  ⟨fun c n => c.map₂ c (fun x _ => x ^ n) (one_pow _) fun w => one_le_pow₀ (c.one_le w)⟩

instance : CommMonoid Slack :=
  Function.Injective.commMonoid toFun toFun_injective rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : IsOrderedMonoid Slack where
  mul_le_mul_left _ _ h c w := mul_le_mul_of_nonneg_right (h w) (c.nonneg w)

instance : OrderBot Slack where
  bot := 1
  bot_le c := c.one_le

instance : SemilatticeSup Slack where
  sup c d := c.map₂ d max (max_self 1) fun w => le_max_of_le_left (c.one_le w)
  le_sup_left _ _ _ := le_max_left ..
  le_sup_right _ _ _ := le_max_right ..
  sup_le _ _ _ hc hd w := max_le (hc w) (hd w)

@[simp] lemma one_apply (w : World) : (1 : Slack) w = 1 := rfl

@[simp] lemma mul_apply (w : World) : (c * d) w = c w * d w := rfl

@[simp] lemma pow_apply (n : ℕ) (w : World) : (c ^ n) w = (c w) ^ n := rfl

@[simp] lemma sup_apply (w : World) : (c ⊔ d) w = max (c w) (d w) := rfl

@[simp] lemma bot_apply (w : World) : (⊥ : Slack) w = 1 := rfl


@[simp] lemma prod_apply {ι : Type*} (s : Finset ι) (f : ι → Slack) (w : World) :
    (∏ i ∈ s, f i) w = ∏ i ∈ s, f i w := map_prod (⟨⟨(· w), rfl⟩, fun _ _ => rfl⟩ :
      Slack →* ℝ) f s

/-- Archimedean loss `r`, or 1 if larger. -/
def arch (r : ℝ) : Slack where
  toFun w := max 1 (w.loss r)
  one_le' _ := le_max_left ..
  wact' w g := by cases w <;> rfl
  cofinite' := .of_forall fun _ _ => max_self 1

@[simp] lemma arch_apply (r : ℝ) (w : World) :
    arch r w = max 1 (w.loss r) := rfl

lemma loss_le_arch (w : World) (r : ℝ) : w.loss r ≤ arch r w := le_max_right ..


lemma wf_finite_range {f : World → ℝ} (hf : WFinite f) :
    (Set.range f).Finite := by
  obtain ⟨K, _, hK⟩ := hf.field
  have h : {v : OAI.NumberTheory.RankCircuits.Place K | f (liftWorld v) ≠ 0}.Finite := hf.lift_cofinite hK
  apply ((h.image (fun v => f (liftWorld v))).insert 0).subset
  rintro _ ⟨w, rfl⟩
  rw [← Over.lift_place hK w]
  by_cases h0 : f (liftWorld (place K w)) = 0
  · exact Or.inl h0
  · exact Or.inr ⟨place K w, h0, rfl⟩

lemma finite_range : (Set.range c).Finite := by
  apply ((wf_finite_range c.wFinite_log).image Real.exp).subset
  rintro _ ⟨w, rfl⟩
  exact ⟨_, ⟨w, rfl⟩, Real.exp_log (c.pos w)⟩

/-- A bound uniform across all worlds. -/
def bound : ℝ := ⨆ w, c w

lemma le_bound (w : World) : c w ≤ c.bound :=
  le_ciSup c.finite_range.bddAbove w

lemma one_le_bound : 1 ≤ c.bound :=
  (c.one_le (.inf 1)).trans (c.le_bound _)

lemma bound_pos : 0 < c.bound := zero_lt_one.trans_le c.one_le_bound

lemma uniform {ι : Sort*} [Finite ι] (f : ι → Slack) : ∃ c, ∀ i, f i ≤ c :=
  (Set.finite_range f).bddAbove.imp fun _ h i => h ⟨i, rfl⟩


/-- Assemble from place bounds, taking max with 1. -/
def ofBounds (a : ℝ) (b : Nat.Primes → ℝ) (hb : ∀ᶠ p in Filter.cofinite, b p ≤ 1) :
    Slack where
  toFun w := max 1 (wbase a b w)
  one_le' _ := le_max_left ..
  wact' w g := by cases w <;> rfl
  cofinite' := hb.mono fun _ hp _ => max_eq_left hp

lemma ofBounds_inf (a b hb) (e : AutC) : ofBounds a b hb (.inf e) = max 1 a := rfl

lemma ofBounds_fin (a b hb) {p : Nat.Primes} (e : ℂ ≃+* Cp p) :
    ofBounds a b hb (.fin e) = max 1 (b p) := rfl

lemma exists_majorant {f : World → ℝ} (hb : BddAbove (Set.range f))
    (hf : ∀ᶠ p : Nat.Primes in Filter.cofinite, ∀ e : ℂ ≃+* Cp p, f (.fin e) ≤ 1) :
    ∃ c : Slack, ∀ w, f w ≤ c w := by
  classical
  obtain ⟨a, ha⟩ := hb
  let b (p : Nat.Primes) := if ∀ e : ℂ ≃+* Cp p, f (.fin e) ≤ 1 then 1 else a
  have hb : ∀ᶠ p in Filter.cofinite, b p ≤ 1 := hf.mono fun p hp => by simp [b, hp]
  refine ⟨ofBounds a b hb, ?_⟩
  rintro (e|e)
  · rw [ofBounds_inf]
    exact le_max_of_le_right (ha (Set.mem_range_self _))
  · rw [ofBounds_fin]
    apply le_max_of_le_right
    unfold b
    split
    · rename_i h; exact h e
    · exact ha (Set.mem_range_self _)


lemma exists_majorant_exp {f : World → ℝ} (hf : WFinite f) :
    ∃ c : Slack, ∀ w, Real.exp (f w) ≤ c w := by
  apply exists_majorant
  · rw [show (fun w => Real.exp (f w)) = Real.exp ∘ f from rfl, Set.range_comp]
    exact ((wf_finite_range hf).image _).bddAbove
  · filter_upwards [hf.fin] with p hp e
    simp [hp]

lemma exists_majorant_v {x : ℂ} (hx : x ∈ alg) :
    ∃ c : Slack, ∀ w, w.v x ≤ c w := by
  obtain ⟨c, hc⟩ := exists_majorant_exp (.log_v hx)
  refine ⟨c, fun w => ?_⟩
  rcases eq_or_ne x 0 with rfl | h
  · simpa using c.nonneg w
  · simpa only [Real.exp_log (w.v.pos h)] using hc w

lemma exists_majorant_v_finite {ι : Sort*} [Finite ι] {x : ι → ℂ} (hx : ∀ i, x i ∈ alg) :
    ∃ c : Slack, ∀ w i, w.v (x i) ≤ c w := by
  choose c hc using fun i => exists_majorant_v (hx i)
  obtain ⟨d, hd⟩ := uniform c
  exact ⟨d, fun w i => (hc i w).trans (hd i w)⟩

end Slack
end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Metric.Slack ===

-- === BEGIN OAI.NumberTheory.RankCircuits.XL.North.Neck ===
section
/-! Place label attached to an embedding; norm characterization. -/

noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Neck
open Function Filter Topology

variable (p : Nat.Primes)
open Seed NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

lemma ord_p (v : V K) : v.ord (v.p : ℕ) = v.e := by
  have he : (v.asIdeal.under ℤ).map (algebraMap ℤ (𝓞 K)) =
      Ideal.span {((v.p : ℕ) : 𝓞 K)} := by
    rw [v.under_eq, Ideal.map_span, Set.image_singleton, map_natCast]
  have hi : Ideal.span {((v.p : ℕ) : 𝓞 K)} ≠ ⊥ := by simp [v.p.2.ne_zero]
  rw [v.ord_count (Nat.cast_ne_zero.mpr v.p.2.ne_zero), V.e,
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (v.asIdeal.under ℤ) v.asIdeal
      (by rwa [he]), he,
    ← map_natCast (algebraMap (𝓞 K) K), ← FractionalIdeal.coeIdeal_span_singleton,
    FractionalIdeal.count_coe K v hi]
  have h := congrArg Ideal.absNorm (v.maxPowDividing_eq_pow_multiplicity hi)
  rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, map_pow, map_pow] at h
  exact congrArg _ ((pow_right_strictMono₀ v.one_lt_q).injective h)

abbrev here (a : Emb K) : K →+* QL p := (via p).comp a.hom

section
omit [NumberField K]

lemma bound_here (a : Emb K) (x : 𝓞 K) : ‖here p a x‖ ≤ 1 :=
  (integral_iff p _).mp (IsIntegral.tower_top
    ((isIntegral_algHom_iff (here p a).toIntAlgHom (here p a).injective).mpr x.2))

def spot (a : Emb K) : 𝓞 K →+* kL p :=
  (red p).comp (OL.restrict p ((here p a).comp (algebraMap _ K)) (bound_here p a))

lemma spot_eq (a : Emb K) (x : 𝓞 K) : spot p a x = small p (here p a x) := by
  unfold spot
  rw [RingHom.comp_apply, ← small_coe, OL.coe_restrict]; rfl

lemma here_smul (a : Emb K) (g : GLoc p) (x : K) :
    here p (loc p g • a) x = g (here p a x) := via_loc p g _

lemma spot_smul (a : Emb K) (g : GLoc p) (x : 𝓞 K) :
    spot p (loc p g • a) x = air p g (spot p a x) := by
  rw [spot_eq, spot_eq, here_smul, air_small]

end

omit [NumberField K] in
private lemma p_mem (a : Emb K) : ((p : ℕ) : 𝓞 K) ∈ RingHom.ker (spot p a) := by
  rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]

def label (a : Emb K) : V K :=
  ⟨RingHom.ker (spot p a), RingHom.ker_isPrime _, by
    intro h
    have := p_mem p a
    rw [h, Ideal.mem_bot] at this
    exact Nat.cast_ne_zero.mpr p.2.ne_zero this⟩

lemma label_ideal (a : Emb K) : (label p a).asIdeal = RingHom.ker (spot p a) := by rfl

lemma label_smul (a : Emb K) (g : GLoc p) : label p (loc p g • a) = label p a := by
  ext x
  rw [label_ideal, label_ideal, RingHom.mem_ker, RingHom.mem_ker, spot_smul, map_eq_zero]

lemma prime_label (a : Emb K) : (label p a).p = p :=
  Subtype.ext (((Nat.dvd_prime p.2).mp (((label p a).mem_asIdeal_natCast _).mp
    (p_mem p a))).resolve_left (label p a).p.2.ne_one)

lemma unit_integral (a : Emb K) {x : K} (hx : x ≠ 0)
    (hi : 0 ≤ divisor x) (h : divisor x (label p a) = 0) : ‖here p a x‖ = 1 := by
  obtain ⟨z,rfl⟩ := lat_zero.mp ((lat_iff hx).mpr hi)
  rw [← small_ne_zero, ← spot_eq, Ne, ← RingHom.mem_ker, ← label_ideal, V.mem_iff _ hx]
  exact not_lt.mpr h.le

lemma unit (a : Emb K) {x : K} (hx : x ≠ 0) (h : (label p a).ord x = 0) :
    ‖here p a x‖ = 1 := by
  change divisor x (label p a) = 0 at h
  obtain ⟨y,hy,e⟩ := hit (0 ⊔ -divisor x) {label p a}
  have e0 : divisor (y : K) (label p a) = 0 := by
    simp [e _ (Finset.mem_singleton_self _), h]

  have wy := unit_integral p a y.ne_zero (le_sup_left.trans hy) e0
  have wx : ‖here p a (x*y)‖ = 1 := by
    apply unit_integral p a (mul_ne_zero hx y.ne_zero) <;> rw [divisor_mul hx y.ne_zero]
    · exact neg_le_iff_add_nonneg'.mp (le_sup_right.trans hy)
    · simp [e0, h]
  rwa [map_mul, norm_mul, wy, mul_one] at wx

theorem norm_pow_p (a : Emb K) {x : K} (hx : x ≠ 0) :
    ‖here p a x‖ ^ (label p a).e =
      ‖((p : ℕ) : QL p)‖ ^ (label p a).ord x := by
  let v := label p a
  have he : divisor ((p : ℕ) : K) v = v.e := by
    have := ord_p (label p a)
    rw [prime_label] at this
    exact this
  have h₁ := pow_ne_zero v.e hx
  have h₂ := zpow_ne_zero (v.ord x) (show ((p : ℕ) : K) ≠ 0 from Nat.cast_ne_zero.mpr p.2.ne_zero)
  have u := unit p a (div_ne_zero h₁ h₂) (by
    change divisor _ v = 0
    rw [divisor_div h₁ h₂, divisor_pow, divisor_zpow]
    simp [he, V.ord, mul_comm])
  rw [map_div₀, map_pow, map_zpow₀, map_natCast, norm_div, norm_pow, norm_zpow] at u
  exact (div_eq_one_iff_eq (zpow_ne_zero _ (norm_p_pos p).ne')).mp u
end OAI.NumberTheory.RankCircuits.XL.North.Neck
end
end
-- === END OAI.NumberTheory.RankCircuits.XL.North.Neck ===

-- === BEGIN OAI.NumberTheory.ShaAV.Descent.Choose ===
section
/-!
# Covariant choice of local centers

If a twisted action allows points defined over each p-adic field,
one can choose the centers compatibly. Pick orbit representatives
for the embedded copies of ℚ_p.
-/



namespace SAV.Descent

open OAI.NumberTheory.ShaFiniteness

variable {F : Amb} {X : Type*} {p : Nat.Primes}

/-- Choose centers and transport. -/
lemma choose_ctr (A : Action F X) (h : ∀ e : Pad p, ∃ x, A.Defined (padQ e) x) :
    ∃ c : Pad p → X,
      (∀ (e e' : Pad p) (g : fixer F), (∀ z, ‖e' (g.val z)‖ = ‖e z‖) → A.act g (c e) = c e') ∧
      ∀ e, A.Defined (padQ e) (c e) := by
  choose x hx using h
  let r : Setoid (Pad p) :=
    { r := fun e e' => ∃ g : fixer F, ∀ y, g.val (padMap e y) = padMap e' y
      iseqv := {
        refl := fun _ => ⟨1, fun _ => rfl⟩
        symm := by
          rintro e e' ⟨g, hg⟩
          exact ⟨g⁻¹, fun y => by rw [← hg]; exact g.val.symm_apply_apply _⟩
        trans := by
          rintro _ _ _ ⟨g, hg⟩ ⟨k, hk⟩
          exact ⟨k * g, fun y => (congrArg k.val (hg y)).trans (hk y)⟩
      } }
  let rep (e) := (Quotient.mk r e).out
  have hr (e) : ∃ g : fixer F, ∀ y, g.val (padMap (rep e) y) = padMap e y :=
    Quotient.exact (Quotient.out_eq (Quotient.mk r e))
  choose f hf using hr
  let c (e) := A.act (f e) (x (rep e))
  have hcov (e e') (g : fixer F) (hg : ∀ y, g.val (padMap e y) = padMap e' y) :
      A.act g (c e) = c e' := by
    have hq : Quotient.mk r e = Quotient.mk r e' := Quotient.sound ⟨g, hg⟩
    have he : rep e = rep e' := congrArg Quotient.out hq
    unfold c
    rw [← Action.act_mul, ← he]
    apply (hx _).act_congr
    rintro _ ⟨y, rfl⟩
    change g.val ((f e).val (padMap (rep e) y)) = (f e').val (padMap (rep e) y)
    rw [hf, hg, he, hf]
  refine ⟨c, ?_, fun e g hg => hcov e e g (fixes_padQ.mp hg)⟩
  intro e e' g hg
  refine hcov e e' g fun y => ?_
  -- As in `ShaFiniteness`, the norm records the embedded ℚ_p.
  rw [← padMap_eq (e := g.val.trans e') hg]
  exact g.val.apply_symm_apply _

end SAV.Descent
end
-- === END OAI.NumberTheory.ShaAV.Descent.Choose ===

-- === BEGIN OAI.NumberTheory.ShaAV.Descent.Inflate ===
section
/-!
# Inflation into the ambient field

Imitating the descent strategy of `ShaFiniteness.Descent`, inflate
a cocycle into the ambient framework, detect triviality, construct
the twisted action, and lift local solubility.
-/


noncomputable section


namespace SAV.Descent

open OAI.NumberTheory.ShaFiniteness

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
  (A : AbVar k) (i : AlgebraicClosure K →ₐ[k] ℂ)

abbrev action := ambient A (base i)

def inflateZ : A.Z K →+ (fixer (ground i) → A.Point ℂ) where
  toFun z g := A.map i (z.val (cut i g))
  map_zero' := funext fun _ => map_zero (A.map i)
  map_add' _ _ := funext fun _ => map_add (A.map i) _ _

lemma inflateZ_apply (z) (g) : inflateZ A i z g = A.map i (z.val (cut i g)) := rfl

lemma map_act (g) (P) : A.map i (A.act (cut i g) P) = (action A i).act g (A.map i P) := by
  have h : i.comp (galHom k (cut i g)) = (gEquiv (base i) g).toAlgHom.comp i :=
    AlgHom.ext (cut_apply i g)
  rw [AbVar.act, ← A.map_comp, h, A.map_comp]
  rfl

lemma inflate_d (P) :
    inflateZ A i (A.d K P) = (action A i).boundary (A.map i P) := by
  funext g
  rw [inflateZ_apply, A.d_apply, map_sub, map_act]
  rfl


/-- Inflation into the ambient class group. -/
def inflate : A.H1 K →+ (action A i).Class :=
  QuotientAddGroup.map _ _ (inflateZ A i) (by
    rintro _ ⟨P, rfl⟩
    exact ⟨_, (inflate_d A i P).symm⟩)

lemma inflate_mkClass (z) :
    inflate A i (A.mkClass K z) = (action A i).mkClass (inflateZ A i z) := rfl

omit [Algebra k ℂ] in
lemma z_one (z : A.Z K) : z.val 1 = 0 := by
  have h := z.property.2 1 1
  rw [mul_one, A.act_one] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma inflate_injective [NumberField K] : Function.Injective (inflate A i) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨z, rfl⟩ := A.mkClass_surjective K x
  rw [inflate_mkClass] at hx
  obtain ⟨Q, hQ⟩ := (QuotientAddGroup.eq_zero_iff _).mp hx
  obtain ⟨P, rfl⟩ := (ambient_descent A i Q).mp (by
    intro g
    let g' : fixer (ground i) := ⟨g.val, by
      rintro _ ⟨x, rfl⟩
      exact g.property _ ⟨_, rfl⟩⟩
    have h1 : cut i g' = 1 := by
      ext x
      exact i.injective ((cut_apply i g' x).trans (g.property _ ⟨x, rfl⟩))
    change (action A i).act g' Q = Q
    rw [← sub_eq_zero]
    refine (congrFun hQ g').trans ?_
    rw [inflateZ_apply, h1, z_one, map_zero])
  rw [← inflate_d] at hQ
  refine (A.mkClass_eq_zero z).mpr ⟨P, Subtype.ext ?_⟩
  funext σ
  obtain ⟨g, rfl⟩ := cut_surjective i σ
  exact A.map_injective i (congrFun hQ g)

/-- The twisted action. -/
def twisted (z : A.Z K) : Action (ground i) (A.Point ℂ) where
  act g P := inflateZ A i z g + (action A i).act g P
  act_one P := by rw [inflateZ_apply, map_one, z_one, map_zero, zero_add, Action.act_one]
  act_mul g h P := by
    rw [Action.act_mul, GAction.act_add, inflateZ_apply, map_mul, z.property.2, map_add,
      map_act, add_assoc]
    rfl

lemma twisted_add (z) (g) (P Q) :
    (twisted A i z).act g (P + Q) = (twisted A i z).act g P + (action A i).act g Q := by
  unfold twisted
  simp only [GAction.act_add, add_assoc]

lemma twisted_zero (z) (g) :
    (twisted A i z).act g 0 = inflateZ A i z g :=
  by unfold twisted; simp


open Filter Topology

lemma twisted_smooth [NumberField K] (z) : (twisted A i z).Smooth 0 := by
  have h : ∀ᶠ σ in 𝓝 1, z.val σ = z.val 1 :=
    (IsLocallyConstant.iff_eventually_eq _).mp z.property.1 1
  obtain ⟨E, hE, h⟩ := (krullTopology_mem_nhds_one_iff ..).mp h
  haveI := NumberField.of_module_finite K E
  refine ⟨image (i.comp (E.val.restrictScalars k)), inferInstance, ?_⟩
  intro g hg
  have h0 : z.val (cut i g) = z.val 1 :=
    h ((E.mem_fixingSubgroup_iff _).mpr fun x hx =>
      i.injective ((cut_apply i g x).trans (hg _ ⟨⟨x, hx⟩, rfl⟩)))
  rw [twisted_zero, inflateZ_apply, h0, z_one, map_zero]

variable {L : Type} [Field L] [Algebra k L]

lemma inflateZ_res (j : AlgebraicClosure L →ₐ[k] ℂ)
    (f : Lift k K L) (h : j.comp f.top = i) (z)
    (g : fixer (ground i)) (hg : g.val ∈ fixer (ground j)) :
    inflateZ A j (A.resZ f z) ⟨g.val, hg⟩ = inflateZ A i z g := by
  rw [inflateZ_apply, A.resZ_apply, cut_compatible i j f h, ← A.map_comp, h]
  rfl


/-- If the class dies over a field, the twisted action has a point defined there. -/
lemma twisted_has_point (z : A.Z K) (f : Lift k K L)
    (b : L →ₐ[k] ℂ) (hb : b.comp f.base = base i)
    (hz : A.res f (A.mkClass K z) = 0) :
    ∃ Q, (twisted A i z).Defined (image b) Q := by
  obtain ⟨j, hj⟩ := extend_embedding b
  have ej : base j = b := AlgHom.ext hj
  subst b
  obtain ⟨f', hf', h⟩ := compatible i j _ hb
  rw [← A.res_eq f' f hf', A.res_mkClass, A.mkClass_eq_zero] at hz
  obtain ⟨P, hP⟩ := hz
  refine ⟨-(A.map j P), ?_⟩
  intro g hg
  have e : inflateZ A i z g = (action A i).act g (A.map j P) - A.map j P := by
    rw [← inflateZ_res A i j f' h z g hg, ← hP, inflate_d]
    rfl
  change inflateZ A i z g + (action A i).act g _ = _
  rw [e, GAction.act_neg]
  abel

end SAV.Descent
end
end
-- === END OAI.NumberTheory.ShaAV.Descent.Inflate ===

-- === BEGIN OAI.NumberTheory.ShaAV.Descent.Model ===
section
/-!
# Transfer between scheme points and classical models

Use the projectivization result to obtain an equivariant equivalence
for the ambient action over the fixed ground field.
-/



namespace SAV.Descent

open OAI.NumberTheory.ShaFiniteness

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma exists_embedding (k K : Type) [Field k] [Field K] [NumberField K] [Algebra k K] :
    ∃ (_ : Algebra k ℂ), Nonempty (AlgebraicClosure K →ₐ[k] ℂ) := by
  let j : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  letI := (j.toRingHom.comp (algebraMap k K)).toAlgebra
  let f : K →ₐ[k] ℂ := { j.toRingHom with commutes' := fun _ => rfl }
  obtain ⟨i, -⟩ := extend_embedding f
  exact ⟨_, ⟨i⟩⟩

variable [Algebra k ℂ] (A : AbVar k) (f : K →ₐ[k] ℂ)

lemma model [HasProjectiveModel] :
    ∃ (X : AV) (_ : X.Defined (image f)) (e : A.Point ℂ ≃+ X),
      ∀ g P, e ((ambient A f).act g P) = X.act g.val (e P) := by
  obtain ⟨X, e, h⟩ := HasProjectiveModel.exists_model A
  have he (g : fixer (image f)) (P) :
      e ((ambient A f).act g P) = X.act g.val (e P) :=
    (PV.act_eq (h (gEquiv f g) P)).symm
  have d : X.toPV.Defined (image f) := by
    apply PV.defined_of_exists
    intro g hg x
    obtain ⟨P, rfl⟩ := e.surjective x
    exact ⟨_, h (gEquiv f ⟨g, hg⟩) P⟩
  refine ⟨X, d.up ?_, e, he⟩
  intro g hg x y
  obtain ⟨P, rfl⟩ := e.surjective x
  obtain ⟨Q, rfl⟩ := e.surjective y
  specialize he ⟨g, hg⟩
  change ∀ P, _ = X.act g (e P) at he
  rw [← map_add, ← he, ← he, ← he, GAction.act_add, map_add]

lemma mw_transfer (h : Module.Finite ℤ ((ambient A f).fixed (image f))) :
    Module.Finite ℤ (A.Point K) := by
  let j := (A.map f).codRestrict ((ambient A f).fixed (image f)) fun Q =>
    Action.defined_iff.mpr ((ambient_descent A f _).mpr ⟨Q, rfl⟩)
  exact Module.Finite.of_injective j.toIntLinearMap fun _ _ he =>
    A.map_injective f (congrArg Subtype.val he)

end SAV.Descent
end
-- === END OAI.NumberTheory.ShaAV.Descent.Model ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.Field ===
section
/-!
# Fields of definition

For smooth points and a number field base, there is a minimal field of definition
(over any larger field). Its fixing subgroup is the stabilizer, so relative degree
is orbit size.

Also: finite orbit implies smoothness in the presence of coordinates, and the same
holds after twisting.

Adapted from `ShaFiniteness.Twist.Field`.
-/

noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness Module

variable {F K L : Amb} {X Y : Type*} {x y : X}

namespace Action

variable (A : Action F X)

lemma mem_orbit : y ∈ A.orbit K x ↔ ∃ g : fixer F, Fixes g.val K ∧ A.act g x = y :=
  Iff.rfl

lemma self_mem_orbit (K : Amb) (x : X) : x ∈ A.orbit K x :=
  ⟨1, Fixes.one _, act_one ..⟩

lemma act_mem_orbit (g : fixer F) (hg : Fixes g.val K) (h : y ∈ A.orbit K x) :
    A.act g y ∈ A.orbit K x := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨g*i, hg.mul hi, A.act_mul ..⟩

lemma orbit_mono (h : K ≤ L) : A.orbit L x ⊆ A.orbit K x := by
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g, hg.mono h, rfl⟩

lemma orbit_subset_F : A.orbit K x ⊆ A.orbit F x := by
  rintro _ ⟨g, _, rfl⟩
  exact ⟨g, g.property, rfl⟩

lemma card_orbit_pos (h : (A.orbit K x).Finite) : 0 < (A.orbit K x).ncard :=
  (Set.ncard_pos h).mpr ⟨x, A.self_mem_orbit ..⟩

variable {A}

lemma Defined.orbit_factor (hx : A.Defined L x) :
    ∃ f : (L →ₐ[ℚ] ℂ) → X, A.orbit K x ⊆ Set.range f := by
  have : Nonempty X := ⟨x⟩
  have h : Function.FactorsThrough (fun g => A.act g x) (fun g => embC L g.val) :=
    fun _ _ he => hx.act_congr (mem_fixer_iff.mp (embC_eq.mp he))
  obtain ⟨f, he⟩ := (Function.factorsThrough_iff _).mp h
  refine ⟨f, ?_⟩
  rintro _ ⟨g, _, rfl⟩
  exact ⟨_, (congrFun he g).symm⟩

lemma Smooth.finite_orbit (hx : A.Smooth x) (K : Amb) : (A.orbit K x).Finite := by
  obtain ⟨_, _, hx⟩ := hx
  obtain ⟨f, hf⟩ := hx.orbit_factor (K := K)
  exact (Set.finite_range f).subset hf

lemma Defined.card_orbit_le [NumberField L] (hx : A.Defined L x) (K : Amb) :
    (A.orbit K x).ncard ≤ finrank ℚ L := by
  obtain ⟨f, hf⟩ := hx.orbit_factor (K := K)
  refine (Set.ncard_le_ncard hf (Set.finite_range f)).trans ?_
  rw [← AlgHom.card ℚ L ℂ, ← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← Set.image_univ]
  exact Set.ncard_image_le Set.finite_univ

variable (A)

/-- Stabilizer as subgroup of all automorphisms. -/
def stabilizer (x : X) : Subgroup AutC where
  carrier := {g | ∃ h : Fixes g F, A.act ⟨g,h⟩ x = x}
  one_mem' := ⟨Fixes.one _, A.act_one _⟩
  mul_mem' := by
    rintro g i ⟨h, hg⟩ ⟨h', hi⟩
    exact ⟨h.mul h', (A.act_mul ⟨g,h⟩ ⟨i,h'⟩ x).trans (by rw [hi,hg])⟩
  inv_mem' := by
    rintro g ⟨h, hg⟩
    exact ⟨h.inv, A.act_injective ⟨g,h⟩ ((A.act_act_inv ..).trans hg.symm)⟩

lemma mem_stabilizer (g : fixer F) :
    g.val ∈ A.stabilizer x ↔ A.act g x = x :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨g.property, h⟩⟩

lemma inv_mul_mem_stabilizer (g h : fixer F) :
    (g⁻¹ * h).val ∈ A.stabilizer x ↔ A.act g x = A.act h x := by
  rw [mem_stabilizer, act_mul, ← (A.act_injective g).eq_iff, act_act_inv, eq_comm]

lemma fixer_le_stabilizer :
    fixer K ≤ A.stabilizer x ↔ F ≤ K ∧ A.Defined K x := by
  refine ⟨fun h => ⟨fixer_le.mp (fun _ hg => ?_),
    fun g hg => (A.mem_stabilizer g).mp (h hg)⟩, ?_⟩
  · obtain ⟨h', _⟩ := h hg
    exact h'
  · rintro ⟨h, hx⟩ g hg
    exact ⟨fixer_le.mpr h hg, hx ⟨g,_⟩ hg⟩

lemma ncard_orbit (h : F ≤ K) (x : X) :
    (A.orbit K x).ncard = (A.stabilizer x).relIndex (fixer K) := by
  have : A.orbit K x = Set.range (fun g => A.act (incl h g) x) :=
    Set.ext fun _ => ⟨fun ⟨g,hg,e⟩ => ⟨⟨g.val,hg⟩,e⟩,
      fun ⟨g,e⟩ => ⟨incl h g,g.property,e⟩⟩
  rw [this, ← Nat.card_coe_set_eq]
  exact (index_range ((A.stabilizer x).subgroupOf (fixer K)) _
    (fun g i => (A.inv_mul_mem_stabilizer (incl h g) (incl h i)).symm)).symm

lemma le_field (K : Amb) (x : X) : K ≤ A.field K x :=
  le_iInf fun _ => le_iInf fun _ => le_iInf fun h => le_iInf fun _ => h

lemma base_le_field (K : Amb) (x : X) : F ≤ A.field K x :=
  le_iInf fun _ => le_iInf fun h => le_iInf fun _ => le_iInf fun _ => h

variable {A}

lemma Defined.field_le (hx : A.Defined L x) (hF : F ≤ L) (hK : K ≤ L) :
    A.field K x ≤ L :=
  iInf_le_of_le L (iInf_le_of_le hF (iInf_le_of_le hK (iInf_le _ hx)))

namespace Smooth

variable [NumberField F]

lemma numberField_field (hx : A.Smooth x) (K : Amb) [NumberField K] :
    NumberField (A.field K x) := by
  obtain ⟨L, _, hx⟩ := hx
  refine numberField_mono (L := F ⊔ K ⊔ L) ?_
  exact (hx.mono le_sup_right).field_le
    (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_left)

lemma fixer_field (hx : A.Smooth x) (K : Amb) :
    fixer (A.field K x) = fixer K ⊓ A.stabilizer x := by
  obtain ⟨L, _, hx⟩ := hx
  let P := invariants (A.stabilizer x)
  have e : fixer P = A.stabilizer x :=
    fixer_invariants _ (F ⊔ L)
      (A.fixer_le_stabilizer.mpr ⟨le_sup_left, hx.mono le_sup_right⟩)
  obtain ⟨hF, hd⟩ := A.fixer_le_stabilizer.mp e.le
  suffices A.field K x = K ⊔ P by rw [this, fixer_sup, e]
  refine le_antisymm ((hd.mono le_sup_right).field_le (hF.trans le_sup_right) le_sup_left) ?_
  exact le_iInf fun _ => le_iInf fun h => le_iInf fun h' => le_iInf fun h'' =>
    sup_le h' (invariants_le (A.fixer_le_stabilizer.mpr ⟨h, h''⟩))

lemma fixes_field_iff (hx : A.Smooth x) (g : fixer F) :
    Fixes g.val (A.field K x) ↔ Fixes g.val K ∧ A.act g x = x := by
  rw [← mem_fixer, hx.fixer_field, ← A.mem_stabilizer]
  rfl

lemma defined_field (hx : A.Smooth x) (K : Amb) : A.Defined (A.field K x) x :=
  fun g hg => ((hx.fixes_field_iff g).mp hg).2

lemma field_le (hx : A.Smooth x) :
    A.field K x ≤ L ↔ F ≤ L ∧ K ≤ L ∧ A.Defined L x :=
  ⟨fun h => ⟨(A.base_le_field ..).trans h, (A.le_field ..).trans h, (hx.defined_field K).mono h⟩,
    fun h => h.2.2.field_le h.1 h.2.1⟩

lemma finrank_field [NumberField K] (hx : A.Smooth x) (h : F ≤ K) :
    finrank ℚ (A.field K x) = (A.orbit K x).ncard * finrank ℚ K := by
  have := hx.numberField_field K
  rw [A.ncard_orbit h, ← index_fixer, ← index_fixer, hx.fixer_field K,
    ← Subgroup.relIndex_mul_index (H := fixer K ⊓ _) inf_le_left,
    Subgroup.inf_relIndex_left]

end Smooth

/-- Smoothness can be detected by finiteness of orbit, even after base change
to the algebraic numbers. -/
def Modest (A : Action F X) : Prop :=
  ∀ x, (A.orbit alg x).Finite → A.Smooth x

lemma Modest.smooth (hm : A.Modest) [NumberField K] (h : (A.orbit K x).Finite) :
    A.Smooth x :=
  hm _ (h.subset (A.orbit_mono (le_alg _)))

lemma modest_of_coord [NumberField F] {ι : Type*} [Finite ι]
    (coord : X → ι → ℂ) (inj : Function.Injective coord)
    (cov : ∀ g x i, coord (A.act g x) i = g.val (coord x i)) : A.Modest := by
  intro x hx
  have h (i) : coord x i ∈ alg :=
    mem_alg_of_finite_orbit (hx.image (fun y => coord y i)) fun g hg =>
      ⟨_, ⟨⟨g,hg.mono (le_alg F)⟩, hg, rfl⟩, cov _ x i⟩
  choose K hK hmem using fun i => exists_numberField (h i)
  refine ⟨⨆ i, K i, inferInstance, fun g hg => inj (funext fun i => ?_)⟩
  rw [cov, hg _ ((le_iSup K i) (hmem i))]

lemma modest_rest_iff [NumberField K] (h : F ≤ K) :
    (A.rest h).Modest ↔ A.Modest := by
  have he (x) : (A.rest h).orbit alg x = A.orbit alg x :=
    Set.ext fun _ => ⟨fun ⟨g,hg,e⟩ => ⟨incl h g,hg,e⟩,
      fun ⟨g,hg,e⟩ => ⟨⟨_, hg.mono (le_alg K)⟩,hg,e⟩⟩
  simp only [Modest, he, smooth_rest_iff]

lemma modest_of_injective {B : Action F Y} (hm : B.Modest) (f : X → Y)
    (inj : Function.Injective f) (hf : ∀ g x, f (A.act g x) = B.act g (f x)) :
    A.Modest := by
  intro x hx
  have sub : B.orbit alg (f x) ⊆ f '' A.orbit alg x := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, ⟨g,hg,rfl⟩, hf g x⟩
  obtain ⟨K, _, hd⟩ := hm _ ((hx.image f).subset sub)
  exact ⟨K, inferInstance, fun g hg => inj ((hf g x).trans (hd g hg))⟩

end Action

lemma Twist.modest [AddCommGroup X] {A : GAction F X} (T : Twist A) (hm : A.Modest) :
    T.Modest := by
  intro x hx
  apply T.smooth_iff.mpr
  apply hm x
  apply hx.subset
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨g,hg,by rw [T.act_apply, show T.coc g = 0 from T.smooth_zero.alg g hg, zero_add]⟩

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.Field ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.Ops ===
section
/-!
# Operations on twists

Adapted from `ShaFiniteness.Descent.Class`.
-/

noncomputable section
namespace SAV.Twist

open OAI.NumberTheory.ShaFiniteness

variable {F K : Amb} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
variable {A : GAction F X} (T : Twist A) {p : Nat.Primes}

/-- Construct a twist from a cocycle with its smoothness and local-solubility data. -/
def ofCoc (A : GAction F X)
    (c : fixer F → X)
    (coc : ∀ g h, c (g*h) = c g + A.act g (c h))
    (smooth : ∃ K : Amb, NumberField K ∧ ∀ g : fixer F, Fixes g.val K → c g = 0)
    (ctr : ∀ {p : Nat.Primes}, Pad p → X)
    (cov : ∀ {p} (e e' : Pad p) (g : fixer F), (∀ z, ‖e' (g.val z)‖ = ‖e z‖) →
      c g + A.act g (ctr e) = ctr e')
    (fix : ∀ {p} (e : Pad p) (g : fixer F), Fixes g.val (padQ e) →
      c g + A.act g (ctr e) = ctr e) : Twist A where
  act g x := c g + A.act g x
  act_one x := by
    have : c 1 = 0 := by simpa [A.act_one] using (coc 1 1).symm
    simp [this, A.act_one]
  act_mul g h x := by rw [coc, A.act_mul, A.act_add, add_assoc]
  act_add_auto g x y := by rw [A.act_add, add_assoc]
  smooth_zero := by
    obtain ⟨K, _, h⟩ := smooth
    exact ⟨K, inferInstance, fun g hg => by change c g + _ = _; rw [h g hg, A.act_zero, add_zero]⟩
  ctr := ctr
  cov := cov
  defined_ctr := fix

lemma ofCoc_coc (c coc smooth ctr cov fix) :
    (ofCoc A c coc smooth ctr cov fix).coc = c :=
  funext fun g => by change c g + _ = _; rw [A.act_zero, add_zero]

/-- Trivial twist. -/
def trivial (A : GAction F X) : Twist A where
  toAction := A.toAction
  act_add_auto := A.act_add
  smooth_zero := A.smooth_zero
  ctr _ := 0
  cov _ _ g _ := A.act_zero g
  defined_ctr _ := A.defined_zero _

lemma trivial_coc : (trivial A).coc = 0 :=
  funext fun g => A.act_zero g

/-- Base change. -/
def rest (h : F ≤ K) : Twist (A.rest h) where
  toAction := T.toAction.rest h
  act_add_auto g := T.act_add_auto (incl h g)
  smooth_zero := T.smooth_zero.rest h
  ctr := T.ctr
  cov e e' g := T.cov e e' (incl h g)
  defined_ctr e := (T.defined_ctr e).rest h

lemma rest_coc (h : F ≤ K) (g) : (T.rest h).coc g = T.coc (incl h g) := rfl

lemma rest_ctr (h : F ≤ K) (e : Pad p) : (T.rest h).ctr e = T.ctr e := rfl

lemma Killed.rest {T : Twist A} {n} (k : T.Killed n) (h : F ≤ K) :
    (T.rest h).Killed n :=
  fun g => k (incl h g)

/-- Shift coordinates by a smooth point (and so the cocycle by its coboundary). -/
def shift (x : X) (hx : A.Smooth x) : Twist A where
  act g y := T.act g (y - x) + x
  act_one y := by rw [T.act_one, sub_add_cancel]
  act_mul g h y := by rw [T.act_mul, add_sub_cancel_right]
  act_add_auto g y z := by
    rw [add_sub_right_comm, T.act_add_auto, add_right_comm]
  smooth_zero := by
    obtain ⟨K, _, h⟩ := T.smooth_iff.mpr hx.neg
    exact ⟨K, inferInstance, fun g hg => by
      change T.act g (0 - x) + _ = _
      rw [zero_sub, h g hg, neg_add_cancel]⟩
  ctr e := T.ctr e + x
  cov e e' g h := by rw [add_sub_cancel_right, T.cov e e' g h]
  defined_ctr e g h := by
    change T.act g (_ - _) + _ = _
    rw [add_sub_cancel_right, T.defined_ctr e g h]

lemma shift_coc (x hx) : (T.shift x hx).coc = T.coc - A.boundary x :=
  funext fun g => by
    change T.act g (0 - x) + _ = T.coc g - (A.act g x - x)
    rw [zero_sub, act_apply, A.act_neg]
    abel

section Map

variable (B : GAction F Y) (f : X →+ Y) (hf : ∀ g x, f (A.act g x) = B.act g (f x))

/-- Push along an equivariant additive map. -/
def map : Twist B :=
  ofCoc B (fun g => f (T.coc g))
    (fun g h => by rw [coc_mul, map_add, hf])
    (by
      obtain ⟨K, _, h⟩ := T.smooth_zero
      exact ⟨K, inferInstance, fun g hg => by
        rw [show T.coc g = 0 from h g hg, map_zero]⟩)
    (fun e => f (T.ctr e))
    (fun e e' g h => by rw [← hf, ← map_add, ← act_apply, T.cov e e' g h])
    (fun e g h => by rw [← hf, ← map_add, ← act_apply, T.defined_ctr e g h])

lemma map_coc (g : fixer F) : (T.map B f hf).coc g = f (T.coc g) := by
  unfold map
  rw [ofCoc_coc]

lemma map_ctr (e : Pad p) : (T.map B f hf).ctr e = f (T.ctr e) := rfl

lemma map_act (g : fixer F) (x : X) : (T.map B f hf).act g (f x) = f (T.act g x) := by
  rw [act_apply, map_coc, ← hf, ← map_add, ← act_apply]

lemma Killed.map {T : Twist A} {n} (k : T.Killed n) : (T.map B f hf).Killed n :=
  fun g => by rw [map_coc, ← map_nsmul, k g, map_zero]

end Map

/-- Multiply a twist. -/
def scale (n : ℤ) : Twist A :=
  T.map A (n • AddMonoidHom.id X) (fun g x => (A.act_zsmul g n x).symm)

lemma scale_coc (n g) : (T.scale n).coc g = n • T.coc g := by
  unfold scale
  rw [map_coc]
  rfl

lemma scale_ctr (n) (e : Pad p) : (T.scale n).ctr e = n • T.ctr e := rfl

lemma scale_act (n g) (x : X) : (T.scale n).act g (n • x) = n • T.act g x := by
  rw [act_apply, scale_coc, A.act_zsmul, ← smul_add, ← act_apply]

lemma Killed.scale {T : Twist A} {n} (k : T.Killed n) (z) : (T.scale z).Killed n :=
  k.map A (z • AddMonoidHom.id X) (fun g x => (A.act_zsmul g z x).symm)

end SAV.Twist
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.Ops ===

-- === BEGIN OAI.NumberTheory.ShaAV.Metric.Inertia ===
section
/-! ## Inertia preserves residue disks -/

noncomputable section

namespace SAV.PV

open OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

lemma Rat.chord_inertia [Pads] {X : PV} {p : Nat.Primes} {e : Pad p} {x : X} {g : AutC}
    (hx : X.Rat (padAlg e) x) (hg : X.Stable g) (hi : g ∈ inertia e) :
    X.chord (.fin e) (X.act g x) x < 1 := by
  obtain ⟨i,hp⟩ := X.exists_peak (.fin e) x
  have hn : X.coord (X.act g x) i ≠ 0 := by simpa [hg.coord_act] using hp.ne
  apply (X.chord_le_aff _ hn x).trans_lt
  rw [World.loss_ultra, one_mul]
  apply World.sup_lt _ one_pos
  intro j
  rw [Pi.sub_apply, show X.aff (X.act g x) i j = g (X.aff x i j) by
    simp [aff, hg.coord_act]]
  exact Pads.residue hi (div_mem (hx j) (hx i)) (hp.aff_le j)

end SAV.PV
end
end
-- === END OAI.NumberTheory.ShaAV.Metric.Inertia ===

-- === BEGIN OAI.NumberTheory.ShaAV.Metric.API ===
section
/-!
# Canonical metrics: definitions and local theorems interface

The evaluation frame is the normalized homogeneous coordinate vector.
A linear form of the coordinates evaluated in that frame is measured
by multiplying its absolute value by `X.weight w x`.

The result `MetricKit` records the existence of canonical metrics at
all worlds, and adelic control versus the naive metrics (in particular
exact agreement at almost all primes). We bundle with these theorems
some local bounds on group operations, ensuring that a single concrete
`X.slack` suffices for several uses.
-/

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

namespace SAV

namespace AV

/-- Local metric properties and bounds with constant `C ≥ 1`. -/
structure MetricLaws (X : AV) (w : World) (C : ℝ) (wt : X → ℝ) : Prop where
  one_le : 1 ≤ C
  pos : ∀ x, 0 < wt x
  zero : wt 0 = 1
  upper : ∀ x, wt x * X.size w x ≤ C
  lower : ∀ x, C⁻¹ ≤ wt x * X.size w x
  normer : ∀ (n : ℤ) x,
    w.v (X.normer n x) * wt x ^ (n.natAbs ^ 2) = wt (n • x)
  para : ∀ x y, w.v (X.para x y) * wt x ^ 2 * wt y ^ 2 = wt (x + y) * wt (x - y)
  const : ∀ [Mist.Ultra w.v], ∀ x y, X.chord w x y < C⁻¹ →
    wt x * X.size w x = wt y * X.size w y

  dup : ∀ i d, w.v ((X.dup i).coeff d) ≤ C
  addPoly : ∀ i j d, w.v ((X.addPoly i j).coeff d) ≤ C
  add : ∀ x y x' y', X.chord w (x + y) (x' + y') ≤ C * max (X.chord w x x') (X.chord w y y')
  nsmul : ∀ [Mist.Ultra w.v], C = 1 → ∀ n : ℕ, w.v n = 1 →
    ∀ x, X.chord w x 0 < 1 → X.chord w (n • x) 0 = X.chord w x 0
  surj : ∀ [Mist.Ultra w.v], C = 1 → ∀ n : ℕ, w.v n = 1 →
    ∀ x, X.chord w x 0 < 1 → ∃ y, X.chord w y 0 < 1 ∧ n • y = x

variable (X : AV)

/-- Choose an adelic slack for local estimates, common to the metric
and the chordal bounds. -/
def slack : Slack :=
  Classical.epsilon (fun c : Slack => ∀ w, ∃ wt, X.MetricLaws w (c w) wt)

/-- Metric weight in the normalized frame. Used for standard algebraic AVs only. -/
def weight (w : World) : X → ℝ :=
  Classical.epsilon (X.MetricLaws w (X.slack w))

/-- Height associated to the canonical metrics. Used for algebraic points
of standard algebraic AVs only. -/
def height (x : X) : ℝ :=
  -asum (fun w => Real.log (X.weight w x))

end AV

/-- Existence of adelic metrics with adelic bounds. -/
class MetricKit : Prop where
  exists_laws (X : AV) [X.Standard] [X.Algebraic] :
    ∃ c : Slack, ∀ w, ∃ wt, X.MetricLaws w (c w) wt


namespace AV

variable [MetricKit] (X : AV) [X.Standard] [X.Algebraic]

lemma metricLaws (w : World) : X.MetricLaws w (X.slack w) (X.weight w) :=
  Classical.epsilon_spec (Classical.epsilon_spec (MetricKit.exists_laws X) w)

lemma weight_pos (w : World) (x : X) : 0 < X.weight w x :=
  (X.metricLaws w).pos x

@[simp] lemma weight_zero (w : World) : X.weight w 0 = 1 :=
  (X.metricLaws w).zero

lemma weight_upper (w : World) (x : X) :
    X.weight w x * X.size w x ≤ X.slack w :=
  (X.metricLaws w).upper x

lemma weight_lower (w : World) (x : X) :
    (X.slack w)⁻¹ ≤ X.weight w x * X.size w x :=
  (X.metricLaws w).lower x

lemma weight_const (w : World) [Mist.Ultra w.v] {x y : X}
    (h : X.chord w x y < (X.slack w)⁻¹) :
    X.weight w x * X.size w x = X.weight w y * X.size w y :=
  (X.metricLaws w).const x y h

lemma weight_normer (w : World) (n : ℤ) (x : X) :
    w.v (X.normer n x) * X.weight w x ^ (n.natAbs ^ 2) = X.weight w (n • x) :=
  (X.metricLaws w).normer n x

lemma weight_para (w : World) (x y : X) :
    w.v (X.para x y) * X.weight w x ^ 2 * X.weight w y ^ 2 =
      X.weight w (x + y) * X.weight w (x - y) :=
  (X.metricLaws w).para x y


lemma weight_normer_nat (w : World) (n : ℕ) (x : X) :
    w.v (X.normer n x) * X.weight w x ^ (n ^ 2) = X.weight w (n • x) := by
  simpa using X.weight_normer w n x

lemma weight_le (w : World) (x : X) : X.weight w x ≤ X.slack w :=
  (le_mul_of_one_le_right (X.weight_pos w x).le (X.one_le_size w x)).trans (X.weight_upper w x)

lemma weight_coord_le (w : World) (x : X) (i : X.ι) :
    X.weight w x * w.v (X.coord x i) ≤ X.slack w :=
  (mul_le_mul_of_nonneg_left (X.le_size w x i) (X.weight_pos w x).le).trans (X.weight_upper w x)

lemma weight_eq {w : World} (hs : X.slack w = 1) (x : X) :
    X.weight w x = (X.size w x)⁻¹ := by
  have h1 := X.weight_lower w x; have h2 := X.weight_upper w x
  rw [hs, inv_one] at h1; rw [hs] at h2
  exact eq_inv_of_mul_eq_one_left (le_antisymm h2 h1)

lemma dup_coeff_le (w : World) (i d) : w.v ((X.dup i).coeff d) ≤ X.slack w :=
  (X.metricLaws w).dup i d

lemma addPoly_coeff_le (w : World) (i j d) : w.v ((X.addPoly i j).coeff d) ≤ X.slack w :=
  (X.metricLaws w).addPoly i j d

lemma chord_add_le (w : World) (x y x' y' : X) :
    X.chord w (x + y) (x' + y') ≤ X.slack w * max (X.chord w x x') (X.chord w y y') :=
  (X.metricLaws w).add x y x' y'

end AV

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Metric.API ===

-- === BEGIN OAI.NumberTheory.RankCircuits.XL.North.Spot ===
section
/-!
# Finite place bridge

`Neck` labels embeddings in QB by a finite place at p: take
the kernel of reduction after embedding to QL(p). There we show
the norm rule using the divisor at that place.

Here we complete the interface needed by Seed, with
`bridge : Seed.NFBridge`.

Counting: to count the embeddings with given label w, find a
principal divisor equal at all places above p to w. Field norm has
p-adic valuation f(w) on it. But each embedding with label w
contributes 1/e(w) and the others zero; hence the count is e(w) f(w).

For the orbit description, the inertia orbit has size at least
e by our inertia bound applied to a uniformizer. Residue action
shows that its first f Frobenius shifts are disjoint. But all these
still have the same place label. The count forces equality.

Approximation in the fixed field of the embedding stabilizer
is immediate via topological closure (contains ℚp) and Galois theory.
-/

noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Neck
open Function Filter Topology

variable (p : Nat.Primes)
open Seed NumberField
open scoped Classical
variable {K : Type} [Field K] [NumberField K]

private lemma tail_unit {I : D K} (h : ∀ v ∈ above K p, I v = 0) :
    ‖(I.norm : QL p)‖ = 1 := by
  refine D.span_ind (motive := fun J => ‖(J.norm : QL p)‖ = 1) I (by simp) ?_ ?_ ?_
  · intro J L hj hl
    rw [D.norm_add, Rat.cast_mul, norm_mul, hj, hl, mul_one]
  · intro J hj
    rw [D.norm_neg, Rat.cast_inv, norm_inv, hj, inv_one]
  · intro v hv
    have ne : ¬ (p : ℕ) ∣ (v.p : ℕ) := by
      intro d
      have : p = v.p := Subtype.ext (((Nat.dvd_prime v.p.2).mp d).resolve_left p.2.ne_one)
      exact (Finsupp.mem_support_iff.mp hv) (h v (mem_above.mpr this.symm))
    rw [D.norm_atom, Rat.cast_natCast, v.q_eq, Nat.cast_pow, norm_pow, norm_nat_unit p ne, one_pow]

private lemma norm_product (x : Kˣ) :
    ‖((divisor (x : K)).norm : QL p)‖ = ∏ a : Emb K, ‖here p a x‖ := by
  rw [D.norm_divisor]
  have abs' (q : ℚ) : ‖((|q| : ℚ) : QL p)‖ = ‖(q : QL p)‖ := by
    rcases abs_choice q with h|h <;> simp [h]

  rw [abs', ← map_ratCast (via p)]
  change ‖via p (algebraMap ℚ QB (Algebra.norm ℚ (x : K)))‖ = _
  rw [Algebra.norm_eq_prod_embeddings, map_prod, norm_prod]
  exact (Fintype.prod_equiv Emb.alg _ _ (fun _ => rfl)).symm

theorem count (v : V K) (hv : v.p = p) :
    Set.ncard {a : Emb K | label p a = v} = v.e * v.f := by
  obtain ⟨x,_,hx⟩ := hit v.atom (above K p)
  have t := tail_unit p (I := divisor (x : K) - v.atom)
    (fun w hw => sub_eq_zero.mpr (hx w hw))
  rw [D.norm_sub, D.norm_atom, Rat.cast_div, Rat.cast_natCast,
    v.q_eq, hv, Nat.cast_pow, norm_div, norm_pow,
    div_eq_one_iff_eq (pow_ne_zero _ (norm_p_pos p).ne'), norm_product] at t
  have h (a : Emb K) : ‖here p a (x : K)‖ ^ v.e =
      if label p a = v then ‖((p : ℕ) : QL p)‖ else 1 := by
    have val : (label p a).ord x = _ := hx _ (mem_above.mpr (prime_label p a))
    split
    · rename_i eq
      subst v
      rw [norm_pow_p p a x.ne_zero, val, V.atom_apply, ite_eq_left rfl, zpow_one]
    · rename_i ne
      rw [unit p a x.ne_zero (by rw [val, V.atom_apply, ite_eq_right (Ne.symm ne)]), one_pow]
  have u := congrArg (· ^ v.e) t
  rw [← Finset.prod_pow] at u
  simp only [h, ← Finset.prod_filter, Finset.prod_const, ← pow_mul] at u
  have : {a : Emb K | label p a = v} = (↑(Finset.univ.filter fun a => label p a = v) : Set (Emb K)) := by
    ext; simp
  rw [this, Set.ncard_coe_finset, mul_comm]
  exact (pow_right_strictAnti₀ (norm_p_pos p) (norm_p_lt_one p)).injective u

lemma count_spot (a : Emb K) :
    (Set.range (spot p a)).ncard = (p : ℕ) ^ (label p a).f := by
  rw [← Nat.card_coe_set_eq]
  calc
    _ = Nat.card (𝓞 K ⧸ RingHom.ker (spot p a)) :=
      (Nat.card_congr (RingHom.quotientKerEquivRange _).toEquiv).symm
    _ = (label p a).q := by rw [V.q, label_ideal]; exact (Ideal.absNorm_eq_index _).symm
    _ = _ := by rw [V.q_eq, prime_label]

open Polynomial

lemma spot_exponent (a : Emb K) {i j : ℕ} (hi : i < (label p a).f) (hj : j < (label p a).f)
    (h : ∀ z, spot p a z ^ (p : ℕ)^i = spot p a z ^ (p : ℕ)^j) :
    i = j := by
  by_contra ne
  have lt := pow_right_strictMono₀ p.2.one_lt
  let P : Polynomial (kL p) := X ^ (p : ℕ)^i - X ^ (p : ℕ)^j
  have pn : P ≠ 0 := fun he => ne (lt.injective (by
      have := congrArg natDegree (sub_eq_zero.mp he)
      simpa using this))
  have le : (Set.range (spot p a)).ncard ≤ P.natDegree := by
    have : Set.range (spot p a) ⊆ (P.roots.toFinset : Set (kL p)) := by
      rintro _ ⟨z,rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots pn]
      simp [IsRoot.def, P, h]
    refine (Set.ncard_le_ncard this).trans ?_
    rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans (card_roots' P)

  rw [count_spot] at le
  apply le.not_gt
  refine (natDegree_sub_le ..).trans_lt ?_
  rw [natDegree_X_pow, natDegree_X_pow]
  exact max_lt (lt hi) (lt hj)

private abbrev ringlet (a : Emb K) := {b | ∃ g ∈ inertia p, loc p g • a = b}

private lemma ringlet_card (a : Emb K) : (label p a).e ≤ (ringlet p a).ncard := by
  obtain ⟨x,hx,hv⟩ := V.exists_at (label p a) 1
  refine (orbit_lower (p := p) (x := here p a x) ?_).trans ?_
  · have : (label p a).ord x = 1 := hv
    rw [norm_pow_p p _ hx, this, zpow_one]
  · have sub : Set.range (fun g : inertia p => (g : GLoc p) (here p a x)) ⊆
        (fun b => here p b x) '' ringlet p a := by
      rintro _ ⟨g,rfl⟩
      exact ⟨_, ⟨g,g.2,rfl⟩, here_smul p a g x⟩
    exact (Set.ncard_le_ncard sub ((ringlet p a).toFinite.image _)).trans Set.ncard_image_le

private lemma wraps (a : Emb K) :
    (ringlet p a).ncard = (label p a).e ∧
    ∀ b, label p a = label p b → ∃ g, loc p g • a = b := by
  obtain ⟨φ,hφ⟩ := exists_froben p
  let d := (label p a).f
  let f (t : ringlet p a × Fin d) := loc p (φ ^ t.2.val) • t.1.val
  have act (t) (x : 𝓞 K) : spot p (f t) x = spot p a x ^ (p : ℕ)^t.2.val := by
    rcases t with ⟨⟨_,g,hg,rfl⟩,i⟩
    change spot p (loc p (φ ^ i.val) • (loc p g • a)) x = _
    rw [spot_smul, spot_smul, (air_eq_one p).mpr hg, map_pow, (air_eq_drift p).mpr hφ, drift_pow]
    rfl
  have inj : Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    have : i.val = j.val := spot_exponent p a i.isLt j.isLt fun x =>
      (act (b,i) x).symm.trans (h.symm ▸ act (c,j) x)
    obtain rfl := Fin.ext this
    exact Prod.ext (Subtype.ext (smul_left_cancel _ h)) rfl
  have reached (t) : ∃ g, loc p g • a = f t := by
    obtain ⟨g,_,h⟩ := t.1.2
    exact ⟨φ ^ t.2.val * g, by rw [map_mul, mul_smul, h]⟩

  have c : (Set.range f).ncard = (ringlet p a).ncard * d := by
    rw [Set.ncard_range_of_injective inj, Nat.card_prod, Nat.card_coe_set_eq, Nat.card_fin]
  have all : Set.range f = {b | label p b = label p a} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨t,rfl⟩
      obtain ⟨g,h⟩ := reached t
      exact Set.mem_ofPred.mpr (by rw [← h, label_smul])
    · rw [count p _ (prime_label p a), c]
      exact Nat.mul_le_mul_right _ (ringlet_card p a)
  constructor
  · rw [all, count p _ (prime_label p a)] at c
    exact Nat.eq_of_mul_eq_mul_right (label p a).f_pos c.symm
  intro b h
  obtain ⟨t,rfl⟩ := show b ∈ Set.range f by rw [all]; exact h.symm
  exact reached t

theorem places : IsPlaceMap p (label (K := K) p) where
  prime := prime_label p
  norm_pow a x hx := by
    change ‖here p a x‖ ^ _ = _
    rw [norm_pow_p p a hx, norm_p, inv_zpow, zpow_neg]
  fiber a b := ⟨(wraps p a).2 b, by rintro ⟨g,rfl⟩; rw [label_smul]⟩
  count := count p
  inertia_count a := (wraps p a).1

theorem bridge : NFBridge where
  places _ _ _ p := ⟨_, places p⟩
  approx {K} _ _ p a y h ε he := by
    let S := Set.range (here p a)
    have base (x : ℚ_[p]) : algebraMap ℚ_[p] (QL p) x ∈ closure S := by
      refine (Padic.denseRange_ratCast p).induction_on x
        (isClosed_closure.preimage (continuous_algebraMap ℚ_[p] (QL p))) ?_
      exact fun q => subset_closure ⟨q, by simp⟩
    let F : IntermediateField ℚ_[p] (QL p) :=
      (here p a).fieldRange.topologicalClosure.toIntermediateField base
    have hy : y ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F, IntermediateField.mem_fixedField_iff]
      intro g hg
      refine h g (Emb.ext fun x => (via p).injective ?_)
      change here p (loc p g • a) x = here p a x
      rw [here_smul]
      exact (IntermediateField.mem_fixingSubgroup_iff ..).mp hg _
        (subset_closure (s := S) ⟨x,rfl⟩)
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := Metric.mem_closure_iff.mp (show y ∈ closure S from hy) ε he
    rw [dist_comm, dist_eq_norm] at hx
    exact ⟨x,hx⟩
end OAI.NumberTheory.RankCircuits.XL.North.Neck
end
end
-- === END OAI.NumberTheory.RankCircuits.XL.North.Spot ===

-- === BEGIN OAI.NumberTheory.ShaAV.Descent.Bridge ===
section
/-!
# Lifting Sha to twists

Any cocycle whose class lies in Sha yields a `Twist`. Therefore,
to show Sha finite it suffices to show there are only finitely many
twist classes in the ambient framework.
-/



namespace SAV.Descent

open OAI.NumberTheory.ShaFiniteness
open scoped OAI.NumberTheory.RankCircuits

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [NumberField K] [Algebra k K]
  {p : Nat.Primes}

/-- A completion embeds into the ambient local field generated by
the base and the embedded ℚ_p. -/
private lemma completion_span_mem {q : ℕ} [Fact q.Prime] {k K : Type}
    [Field k] [Algebra k ℂ] [Field K] [NumberField K] [Algebra k K]
    (f : K →ₐ[k] ℂ) (e : ℂ ≃+* PadicComplex q) (Q : Amb)
    (hQ : ∀ a : ℚ_[q], e.symm (algebraMap ℚ_[q] (PadicComplex q) a) ∈ Q)
    (v : Place K) (g : v.Completion →+* PadicComplex q) (hc : Continuous g)
    (hg : ∀ x : K, g (algebraMap K v.Completion x) = e (f x)) (x : v.Completion) :
    e.symm (g x) ∈ (image f ⊔ Q) := by
  let j := e.toRingHom.comp f.toRingHom
  let S := LinearMap.range j.toRatAlgHom.toLinearMap
  let V := Submodule.span ℚ_[q] (S : Set (PadicComplex q))
  have hS : S.FG := Module.Finite.iff_fg.mp inferInstance
  haveI : Module.Finite ℚ_[q] V := Module.Finite.iff_fg.mpr hS.span
  let L := image f ⊔ Q
  have hV (z) (hz : z ∈ V) : e.symm z ∈ L := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, rfl⟩ := hz
      change e.symm (e (f y)) ∈ L
      rw [e.symm_apply_apply]
      exact (show image f ≤ L from le_sup_left) ⟨y, rfl⟩
    | zero => rw [map_zero]; exact L.zero_mem
    | add _ _ _ _ ih ih' => rw [map_add]; exact L.add_mem ih ih'
    | smul a z _ ih =>
      rw [Algebra.smul_def, map_mul]
      exact L.mul_mem ((show Q ≤ L from le_sup_right) (hQ a)) ih
  apply hV (g x)
  refine v.denseRange_completionMap.induction_on x (V.closed_of_finiteDimensional.preimage hc) ?_
  intro y
  exact Submodule.subset_span ⟨y, (hg y).symm⟩

lemma completion (f : K →ₐ[k] ℂ) (e : Pad p) :
    ∃ (v : Place K) (b : v.Completion →ₐ[k] ℂ),
      b.comp (v.lift k).base = f ∧ image b ≤ image f ⊔ padQ e := by
  let j := e.toRingHom.comp f.toRingHom
  obtain ⟨v, g, hc, hg⟩ := exists_place_cp j
  let r := e.symm.toRingHom.comp g
  have hr (x) : r (algebraMap K _ x) = f x :=
    (congrArg e.symm (hg x)).trans (e.symm_apply_apply _)
  have hrk (x : k) : r (algebraMap k _ x) = algebraMap k _ x :=
    (congrArg r (IsScalarTower.algebraMap_apply k K v.Completion x)).trans
      ((hr _).trans (f.commutes _))
  refine ⟨v, { r with commutes' := hrk }, AlgHom.ext hr, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact completion_span_mem f e (padQ e) (fun a => ⟨a, rfl⟩) v g hc hg x

variable (A : AbVar k) (i : AlgebraicClosure K →ₐ[k] ℂ)

lemma local_point (z : A.Z K) (hz : A.mkClass K z ∈ A.Sha K) (e : Pad p) :
    ∃ Q, (twisted A i z).Defined (padQ e) Q := by
  obtain ⟨v, b, hb, him⟩ := completion (base i) e
  obtain ⟨Q, hQ⟩ := twisted_has_point A i z (v.lift k) b hb ((A.mem_Sha_iff _).mp hz v)
  exact ⟨Q, fun g hg => hQ.mono him g (fixes_sup.mpr ⟨g.property, hg⟩)⟩

lemma represents (x : A.H1 K) (hx : x ∈ A.Sha K) :
    ∃ T : Twist (action A i), T.toClass = inflate A i x := by
  obtain ⟨z, rfl⟩ := A.mkClass_surjective K x
  choose c hcov hdef using fun p : Nat.Primes =>
    choose_ctr (twisted A i z) (local_point A i z hx (p := p))
  let T : Twist (action A i) := {
    toAction := twisted A i z
    act_add_auto := twisted_add A i z
    smooth_zero := twisted_smooth A i z
    ctr := c _
    cov := hcov _
    defined_ctr := hdef _
  }
  have h : T.coc = inflateZ A i z := funext (twisted_zero A i z)
  exact ⟨T, congrArg (action A i).mkClass h⟩

theorem finite_of_twists
    (h : (Set.range (Twist.toClass (A := action A i))).Finite) :
    Finite (A.Sha K) := by
  have hpre := h.preimage (inflate_injective A i).injOn
  exact (hpre.subset (show (A.Sha K : Set (A.H1 K)) ⊆ _ from
    fun x hx => represents A i x hx)).to_subtype

end SAV.Descent
end
-- === END OAI.NumberTheory.ShaAV.Descent.Bridge ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.AV ===
section
/-!
# The points of an abelian variety with action
-/

noncomputable section
namespace SAV.AV

open OAI.NumberTheory.ShaFiniteness

variable (X : AV) {F K : Amb} (d : X.Defined F)

/-- Action by conjugating coordinates, over any field of definition. -/
def auto (d : X.Defined F) : GAction F X where
  act g := X.act g.val
  act_one := X.act_one
  act_mul g h := (d g.property).act_mul (d h.property)
  act_add g := (d g.property).act_add

lemma auto_act (g : fixer F) : (X.auto d).act g = X.act g.val := rfl

lemma auto_rest (h : F ≤ K) : (X.auto d).rest h = X.auto (d.mono h) := rfl

lemma auto_defined_iff (K : Amb) (x : X) :
    (X.auto d).Defined K x ↔ X.Rat (F ⊔ K) x := by
  rw [(d.mono le_sup_left).rat_iff]
  exact ⟨fun hx g hg => hx ⟨g, (fixes_sup.mp hg).1⟩ (fixes_sup.mp hg).2,
    fun hx g hg => hx _ (fixes_sup.mpr ⟨g.property, hg⟩)⟩

lemma auto_defined_of_le (h : F ≤ K) {x : X} :
    (X.auto d).Defined K x ↔ X.Rat K x := by
  rw [auto_defined_iff, sup_eq_right.mpr h]

variable [NumberField F]

lemma auto_modest : (X.auto d).Modest :=
  Action.modest_of_coord X.coord X.coord_injective fun g => (d g.property).coord_act

lemma auto_smooth_iff {x : X} : (X.auto d).Smooth x ↔ X.Rat alg x := by
  rw [← X.auto_defined_of_le d (le_alg _)]
  refine ⟨fun hx => hx.alg, fun hx => X.auto_modest d x ?_⟩
  apply (Set.finite_singleton x).subset
  rintro _ ⟨g, hg, rfl⟩
  exact hx g hg

end SAV.AV
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.AV ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.Class ===
section
/-!
# Twist classes and period

The period divides every finite orbit size, by tracing. Also restrict the action
to automorphisms over a number field: relative orbit size multiplied by absolute
field degree bounds full orbit size.

Adapted from `ShaFiniteness.Descent.Class`, `ShaFiniteness.Twist.Hard`.
-/

noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness Module

variable {F K : Amb} {X : Type*} [AddCommGroup X]

namespace GAction

variable (A : GAction F X)

lemma boundary_apply (x : X) (g) : A.boundary x g = A.act g x - x := rfl

lemma mkClass_eq_zero (a : fixer F → X) :
    A.mkClass a = 0 ↔ ∃ x, A.boundary x = a :=
  QuotientAddGroup.eq_zero_iff _

lemma mkClass_boundary (x : X) : A.mkClass (A.boundary x) = 0 :=
  (A.mkClass_eq_zero _).mpr ⟨x,rfl⟩

end GAction

namespace Twist

variable {A : GAction F X} (T : Twist A) {x : X} {n : ℕ}

lemma toClass_eq_iff (U : Twist A) :
    T.toClass = U.toClass ↔ ∃ x, A.boundary x = T.coc - U.coc := by
  rw [← sub_eq_zero, toClass, toClass, ← map_sub, A.mkClass_eq_zero]

lemma period_dvd_iff :
    T.period ∣ n ↔ ∃ x, ∀ g, n • T.coc g = A.act g x - x := by
  rw [period, addOrderOf_dvd_iff_nsmul_eq_zero, toClass, ← map_nsmul, A.mkClass_eq_zero]
  refine exists_congr fun x => ?_
  rw [eq_comm, funext_iff]
  rfl

lemma Killed.dvd {T : Twist A} (k : T.Killed n) : T.period ∣ n :=
  T.period_dvd_iff.mpr ⟨0, fun g => by rw [k, A.act_zero, sub_zero]⟩

lemma period_dvd_orbit (h : (T.orbit F x).Finite) :
    T.period ∣ (T.orbit F x).ncard := by
  have mem (g : fixer F) (y) (hy : y ∈ h.toFinset) : T.act g y ∈ h.toFinset :=
    h.mem_toFinset.mpr (T.act_mem_orbit g g.property (h.mem_toFinset.mp hy))
  rw [← h.coe_toFinset, Set.ncard_coe_finset, T.period_dvd_iff]
  refine ⟨-∑ y ∈ h.toFinset, y, fun g => ?_⟩
  have e : ∑ y ∈ h.toFinset, T.act g y = ∑ y ∈ h.toFinset, y :=
    Finset.sum_bij _ (mem g) (fun _ _ _ _ hxy => T.act_injective g hxy)
      (fun y hy => ⟨_, mem g⁻¹ y hy, T.act_act_inv ..⟩) (fun _ _ => rfl)
  simp only [T.act_apply, Finset.sum_add_distrib, Finset.sum_const] at e
  rw [A.act_neg, neg_sub_neg, eq_sub_iff_add_eq, ← A.actHom_apply, map_sum]
  exact e

lemma period_pos : 0 < T.period := by
  have h := T.smooth_zero.finite_orbit F
  exact Nat.pos_of_dvd_of_pos (T.period_dvd_orbit h) (T.card_orbit_pos h)

lemma period_le_orbit (h : (T.orbit F x).Finite) :
    T.period ≤ (T.orbit F x).ncard :=
  Nat.le_of_dvd (T.card_orbit_pos h) (T.period_dvd_orbit h)

lemma period_le_finrank [NumberField K] (h : T.Defined K x) :
    T.period ≤ finrank ℚ K :=
  (T.period_le_orbit (h.smooth.finite_orbit F)).trans (h.card_orbit_le F)

lemma hard {r : ℝ} (h : r ≤ T.period) : T.Hard r := by
  intro x S horb
  have sub : T.orbit F x ⊆ (S : Set X) := by
    rintro _ ⟨g, _, rfl⟩
    exact horb g
  have fin := S.finite_toSet.subset sub
  apply h.trans
  rw [Nat.cast_le, ← Set.ncard_coe_finset]
  exact (T.period_le_orbit fin).trans (Set.ncard_le_ncard sub S.finite_toSet)

lemma Hard.mono {T : Twist A} {r r' : ℝ} (h : T.Hard r) (hr : r' ≤ r) : T.Hard r' :=
  fun x S hx => hr.trans (h x S hx)

lemma toClass_shift (x hx) : (T.shift x hx).toClass = T.toClass := by
  rw [toClass, shift_coc, map_sub, A.mkClass_boundary, sub_zero, toClass]

lemma scale_toClass (n : ℤ) : (T.scale n).toClass = n • T.toClass := by
  have : (T.scale n).coc = n • T.coc := funext (T.scale_coc n)
  rw [toClass, this, map_zsmul, toClass]

lemma scale_period (n : ℤ) :
    (T.scale n).period = T.period / T.period.gcd n.natAbs := by
  have ht : IsOfFinAddOrder T.toClass := addOrderOf_pos_iff.mp T.period_pos
  unfold period
  rw [scale_toClass, ← ht.addOrderOf_nsmul, ← natCast_zsmul T.toClass, Int.natCast_natAbs]
  rcases abs_choice n with h|h
  · rw [h]
  · rw [h, neg_smul, addOrderOf_neg]

lemma period_le_scale {n : ℤ} (hn : n ≠ 0) :
    T.period ≤ n.natAbs * (T.scale n).period := by
  rw [scale_period]
  have : T.period.gcd n.natAbs ≤ n.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Nat.gcd_dvd_right ..)
  exact (Nat.mul_div_cancel' (Nat.gcd_dvd_left T.period n.natAbs)).symm.le.trans
    (Nat.mul_le_mul_right _ this)

end Twist

/-- A small set of automorphisms representing all cosets over the extension. -/
lemma exists_reps (F K : Amb) [NumberField K] :
    ∃ R : Finset (fixer F), R.card ≤ finrank ℚ K ∧
      ∀ g : fixer F, ∃ r ∈ R, Fixes (r⁻¹ * g).val K := by
  classical
  let f (g : fixer F) := embC K g.val
  refine ⟨Finset.univ.image (Function.invFun f), ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, AlgHom.card]
  · intro g
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (f g)),
      embC_eq.mp (Function.invFun_eq (f := f) ⟨g,rfl⟩)⟩

namespace Twist

variable {A : GAction F X} {r : ℝ}

lemma Hard.le_mul_card {T : Twist A} (hard : T.Hard r)
    (K : Amb) [NumberField K] (S : Finset X) (x : X)
    (h : ∀ g : fixer F, Fixes g.val K → T.act g x ∈ S) :
    r ≤ (finrank ℚ K : ℝ) * S.card := by
  classical
  obtain ⟨R, hc, hf⟩ := exists_reps F K
  refine (hard x ((R ×ˢ S).image (fun z => T.act z.1 z.2)) (fun g => ?_)).trans ?_
  · obtain ⟨r, hr, hg⟩ := hf g
    exact Finset.mem_image.mpr ⟨(r,_), Finset.mem_product.mpr ⟨hr, h _ hg⟩,
      by dsimp; rw [← T.act_mul, mul_inv_cancel_left]⟩
  · rw [← Nat.cast_mul, Nat.cast_le]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul_right _ hc

lemma not_hard (T : Twist A) (K : Amb) [NumberField K] (S : Finset X) (x : X)
    (h : ∀ g : fixer F, Fixes g.val K → T.act g x ∈ S)
    (hr : (finrank ℚ K : ℝ) * S.card < r) :
    ¬ T.Hard r :=
  fun hard => hr.not_ge (hard.le_mul_card K S x h)

end Twist

end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.Class ===

-- === BEGIN OAI.NumberTheory.ShaAV.Metric.Group ===
section
/-!
# Group operations and chordal distance

We record elementary consequences of `MetricKit`: Lipschitz translations,
which are actually isometries in the good case, where we also have separation
of prime-to-residue-characteristic torsion.

We also introduce `gap`, the supremum of the translated chordal distances:
invariant everywhere and bounded by a constant times the chordal distance.
This can simplify long chains of estimates in the ultrametric case. In
particular, *all* integer multiplications are uniformly Lipschitz there.
-/

noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV.AV

variable (X : AV) (w : World)

section

variable (x y z : X)

/-- Invariant version of the chordal distance. -/
def gap : ℝ :=
  ⨆ z, X.chord w (x + z) (y + z)

lemma gap_le {x y : X} {r : ℝ} (h : ∀ z, X.chord w (x + z) (y + z) ≤ r) :
    X.gap w x y ≤ r :=
  ciSup_le h

lemma le_gap : X.chord w (x + z) (y + z) ≤ X.gap w x y :=
  le_ciSup (f := fun z => X.chord w (x + z) (y + z)) (by
    use w.loss 2
    rintro _ ⟨z, rfl⟩
    exact X.chord_le ..) z

lemma chord_le_gap : X.chord w x y ≤ X.gap w x y := by
  simpa using X.le_gap w x y 0

lemma gap_nonneg : 0 ≤ X.gap w x y := (X.chord_nonneg w x y).trans (X.chord_le_gap w x y)

lemma gap_comm : X.gap w x y = X.gap w y x :=
  iSup_congr fun _ => X.chord_comm ..

@[simp] lemma gap_self : X.gap w x x = 0 := by simp [gap]

@[simp] lemma gap_eq_zero : X.gap w x y = 0 ↔ x = y := by
  refine ⟨fun h => ?_, by rintro rfl; exact X.gap_self ..⟩
  exact (X.chord_eq_zero w).mp (le_antisymm ((X.chord_le_gap w x y).trans h.le) (X.chord_nonneg w x y))

lemma gap_le_loss : X.gap w x y ≤ w.loss 2 :=
  X.gap_le w fun _ => X.chord_le ..

@[simp] lemma gap_add_right : X.gap w (x + z) (y + z) = X.gap w x y := by
  apply le_antisymm
  · refine X.gap_le w fun u => ?_
    rw [add_assoc, add_assoc]
    exact X.le_gap ..
  · refine X.gap_le w fun u => ?_
    simpa [add_assoc] using X.le_gap w (x+z) (y+z) (-z+u)

@[simp] lemma gap_add_left : X.gap w (x + y) (x + z) = X.gap w y z := by
  rw [add_comm x, add_comm x, gap_add_right]

@[simp] lemma gap_sub_zero : X.gap w (x - y) 0 = X.gap w x y := by
  rw [← X.gap_add_right w _ _ y, sub_add_cancel, zero_add]

lemma gap_eq {x y z t : X} (h : x - y = z - t) : X.gap w x y = X.gap w z t := by
  rw [← gap_sub_zero, h, gap_sub_zero]

@[simp] lemma gap_neg : X.gap w (-x) (-y) = X.gap w x y := by
  rw [gap_comm]
  exact X.gap_eq w (by abel)

@[simp] lemma gap_neg_zero : X.gap w (-x) 0 = X.gap w x 0 := by
  simpa using X.gap_neg w x 0

end

section

variable [Mist.Ultra w.v] (x y z t : X)

lemma gap_triangle :
    X.gap w x z ≤ max (X.gap w x y) (X.gap w y z) :=
  X.gap_le w fun u => (X.chord_triangle_ultra w _ (y+u) _).trans
    (max_le_max (X.le_gap ..) (X.le_gap ..))

lemma gap_add :
    X.gap w (x + y) (z + t) ≤ max (X.gap w x z) (X.gap w y t) := by
  simpa using X.gap_triangle w (x+y) (z+y) (z+t)

lemma gap_sub :
    X.gap w (x - y) (z - t) ≤ max (X.gap w x z) (X.gap w y t) := by
  simpa only [sub_eq_add_neg, gap_neg] using X.gap_add w x (-y) z (-t)

lemma gap_nsmul (n : ℕ) (x y : X) :
    X.gap w (n • x) (n • y) ≤ X.gap w x y := by
  induction n with
  | zero => simpa using X.gap_nonneg w x y
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (X.gap_add ..).trans (max_le ih le_rfl)

lemma gap_zsmul (n : ℤ) (x y : X) :
    X.gap w (n • x) (n • y) ≤ X.gap w x y := by
  cases n with
  | ofNat m => simpa using X.gap_nsmul w m x y
  | negSucc m =>
    rw [negSucc_zsmul, negSucc_zsmul, gap_neg]
    exact X.gap_nsmul ..

end

variable [MetricKit] [X.Standard] [X.Algebraic]

section

variable (x y z t : X)

lemma chord_add_right_le :
    X.chord w (x + z) (y + z) ≤ X.slack w * X.chord w x y := by
  simpa [max_eq_left (X.chord_nonneg w x y)] using X.chord_add_le w x z y z

lemma chord_add_left_le :
    X.chord w (x + y) (x + z) ≤ X.slack w * X.chord w y z := by
  rw [add_comm x, add_comm x]
  exact X.chord_add_right_le ..

lemma gap_le_chord : X.gap w x y ≤ X.slack w * X.chord w x y :=
  X.gap_le w (X.chord_add_right_le w x y)

lemma chord_of_sub_eq {x y z t : X} (h : x - y = z - t) :
    X.chord w x y ≤ X.slack w * X.chord w z t :=
  (X.chord_le_gap ..).trans ((X.gap_eq w h).le.trans (X.gap_le_chord ..))

lemma chord_neg_le :
    X.chord w (-x) (-y) ≤ X.slack w * X.chord w x y := by
  rw [X.chord_comm]; exact X.chord_of_sub_eq w (by abel)

lemma chord_sub_zero_le :
    X.chord w (x - y) 0 ≤ X.slack w * X.chord w x y :=
  X.chord_of_sub_eq w (sub_zero _)

lemma chord_le_sub_zero :
    X.chord w x y ≤ X.slack w * X.chord w (x - y) 0 :=
  X.chord_of_sub_eq w (sub_zero _).symm

lemma chord_sub_le :
    X.chord w (x - y) (z - t) ≤ X.slack w ^ 2 *
      max (X.chord w x z) (X.chord w y t) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine (X.chord_add_le ..).trans ?_
  calc X.slack w * max (X.chord w x z) (X.chord w (-y) (-t))
      ≤ X.slack w * max (X.chord w x z) (X.slack w * X.chord w y t) :=
        mul_le_mul_of_nonneg_left (max_le_max_left _ (X.chord_neg_le w y t)) (X.slack.pos w).le
    _ ≤ X.slack w * (X.slack w * max (X.chord w x z) (X.chord w y t)) :=
        mul_le_mul_of_nonneg_left (max_le
          ((le_mul_of_one_le_left (X.chord_nonneg ..) (X.slack.one_le w)).trans
            (mul_le_mul_of_nonneg_left (le_max_left ..) (X.slack.pos w).le))
          (mul_le_mul_of_nonneg_left (le_max_right ..) (X.slack.pos w).le)) (X.slack.pos w).le
    _ = X.slack w ^ 2 * max (X.chord w x z) (X.chord w y t) := by ring

end

lemma chord_nsmul_le [Mist.Ultra w.v] (n : ℕ) (x y : X) :
    X.chord w (n • x) (n • y) ≤ X.slack w * X.chord w x y :=
  (X.chord_le_gap ..).trans ((X.gap_nsmul w n x y).trans (X.gap_le_chord ..))

lemma chord_zsmul_le [Mist.Ultra w.v] (n : ℤ) (x y : X) :
    X.chord w (n • x) (n • y) ≤ X.slack w * X.chord w x y :=
  (X.chord_le_gap ..).trans ((X.gap_zsmul w n x y).trans (X.gap_le_chord ..))

section Good

variable {w} (hs : X.slack w = 1)
include hs

lemma gap_eq_chord (x y : X) : X.gap w x y = X.chord w x y := by
  have h1 := X.gap_le_chord w x y
  rw [hs, one_mul] at h1; exact le_antisymm h1 (X.chord_le_gap w x y)

lemma chord_add_right (x y z : X) : X.chord w (x + z) (y + z) = X.chord w x y := by
  simp [← X.gap_eq_chord hs]

lemma chord_add_left (x y z : X) : X.chord w (x + y) (x + z) = X.chord w y z := by
  simp [← X.gap_eq_chord hs]

lemma chord_sub_zero (x y : X) : X.chord w (x - y) 0 = X.chord w x y := by
  simp [← X.gap_eq_chord hs]

lemma chord_neg (x y : X) : X.chord w (-x) (-y) = X.chord w x y := by
  simp [← X.gap_eq_chord hs]

variable [Mist.Ultra w.v] {n : ℕ} (hn : w.v n = 1) {x y : X}
include hn

lemma chord_nsmul_zero (hx : X.chord w x 0 < 1) :
    X.chord w (n • x) 0 = X.chord w x 0 :=
  (X.metricLaws w).nsmul hs n hn x hx

lemma chord_nsmul (hx : X.chord w x y < 1) :
    X.chord w (n • x) (n • y) = X.chord w x y := by
  rw [← X.chord_sub_zero hs, ← smul_sub,
      X.chord_nsmul_zero hs hn (by rwa [X.chord_sub_zero hs]),
      X.chord_sub_zero hs]

lemma eq_of_nsmul_eq (h : n • x = n • y) (hx : X.chord w x y < 1) : x = y :=
  (X.chord_eq_zero w).mp (by rw [← X.chord_nsmul hs hn hx, h, X.chord_self])

/-- Prime-to-residue-characteristic torsion is separated. -/
lemma torsion_sep (hne : x ≠ y) (h : n • x = n • y) : X.chord w x y = 1 :=
  le_antisymm (by exact (X.chord_le w _ _).trans_eq (w.loss_ultra 2)) (not_lt.mp fun hx => hne (X.eq_of_nsmul_eq hs hn h hx))

lemma exists_nsmul_eq_of_chord (h : X.chord w x (n • y) < 1) :
    ∃ z, n • z = x ∧ X.chord w z y = X.chord w x (n • y) := by
  rw [← X.chord_sub_zero hs] at h
  obtain ⟨u, hu, he⟩ := (X.metricLaws w).surj hs n hn _ h
  refine ⟨u+y, by rw [smul_add, he, sub_add_cancel], ?_⟩
  rw [← X.chord_sub_zero hs, add_sub_cancel_right,
      ← X.chord_nsmul_zero hs hn hu, he, X.chord_sub_zero hs]

lemma exists_nsmul_eq_near_zero (h : X.chord w x 0 < 1) :
    ∃ y, n • y = x ∧ X.chord w y 0 = X.chord w x 0 := by
  simpa using X.exists_nsmul_eq_of_chord hs hn (x := x) (y := 0) (by simpa)

lemma exists_torsion_near (h : X.chord w (n • x) 0 < 1) :
    ∃ t, n • t = 0 ∧ X.chord w x t = X.chord w (n • x) 0 := by
  rw [X.chord_comm] at h
  obtain ⟨t, ht, hxt⟩ := X.exists_nsmul_eq_of_chord hs hn h
  exact ⟨t, ht, by rw [X.chord_comm, hxt, X.chord_comm]⟩

end Good
end SAV.AV
end
end
-- === END OAI.NumberTheory.ShaAV.Metric.Group ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Pad.North ===
section
/-!
# XL bridge for ramification

Use OAI.NumberTheory.RankCircuits.XL.North to req the unramified norm bound, a
uniformizer theorem and a bound for the number of embeddings inducing
a fixed residue map.

The latter argument uses Spot's counting formula, residue cardinality
(`spot_exponent`) and Frobenius-translation trick (as in Spot's `wraps`);
we need an upper bound directly on a *residue* fiber rather than an
inertia orbit count.
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes}

open XL.North

private def qe (p : Nat.Primes) : QL p ≃ₐ[ℚ_[p.val]] PadicAlgCl p.val :=
  IsAlgClosure.equiv _ _ _

private def j (p : Nat.Primes) : QL p →ₐ[ℚ_[p.val]] Cp p :=
  (IsScalarTower.toAlgHom _ _ _).comp (qe p).toAlgHom


private lemma j_norm (x : QL p) : ‖j p x‖ = ‖x‖ := by
  change ‖algebraMap _ _ (qe p x)‖ = _
  rw [norm_algebraMap, norm_one, mul_one, NormedAlgebra.norm_eq_spectralNorm ℚ_[p.val],
      NormedAlgebra.norm_eq_spectralNorm ℚ_[p.val]]
  simp [spectralNorm]

private lemma j_lift {e : Pad p} {x : ℂ} (hx : x ∈ padAlg e) : ∃ y, j p y = e x := by
  obtain ⟨z,hz⟩ := exists_coe_padicAlgCl (mem_padAlg.mp hx)
  obtain ⟨y,rfl⟩ := (qe p).surjective z
  exact ⟨y,hz⟩

lemma ur_le (e : Pad p) : ur e ≤ padAlg e := by
  refine sup_le (padQ_le e) (adjoin_le_iff.mpr ?_)
  rintro x ⟨m,hm,hx⟩
  have h : 0 < m := Nat.pos_of_ne_zero fun h => hm (h ▸ dvd_zero _)
  exact alg_le_padAlg e (mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow h (by rw [hx]; exact isAlgebraic_one)))

lemma root_mem_ur (e : Pad p) {x : ℂ} {m : ℕ} (hm : ¬ p.val ∣ m)
    (hx : x ^ m = 1) : x ∈ ur e :=
  (show adjoin ℚ _ ≤ ur e from le_sup_right) (subset_adjoin _ _ ⟨m,hm,hx⟩)

lemma ur_bound {e : Pad p} {x : ℂ} (hx : x ∈ ur e) (hn : ‖e x‖ < 1) :
    ‖e x‖ ≤ (p.val : ℝ)⁻¹ := by
  let F := fixedField (XL.North.inertia p)
  have h : ur e ≤ (((F.map (j p)).restrictScalars ℚ).comap e.toRingHom.toRatAlgHom) := by
    refine sup_le ?_ (adjoin_le_iff.mpr ?_)
    · rintro _ ⟨z,rfl⟩
      exact ⟨_, F.algebraMap_mem z, ((j p).commutes z).trans (apply_padMap e z).symm⟩
    rintro z ⟨m,hm,hz⟩
    obtain ⟨y,hy⟩ := j_lift (ur_le e (root_mem_ur _ hm hz))
    have hy' : y ^ m = 1 := (j p).injective (show j p _ = j p _ by
      rw [map_pow, hy, ← map_pow, hz, map_one, map_one])
    exact ⟨y, (mem_fixedField_iff ..).mpr (fun g hg => inertia_root p hg hy' hm), hy⟩
  obtain ⟨y,hy,he⟩ := h hx
  change j p y = e x at he
  rw [← he, j_norm] at hn ⊢
  exact (unram_bound ((mem_fixedField_iff ..).mp hy) hn).trans_eq (norm_p p)


lemma residue_lift {e : Pad p} {x : ℂ} (hx : x ∈ padAlg e) (hi : ‖e x‖ ≤ 1) :
    ∃ z ∈ ur e, ‖e (x - z)‖ < 1 := by
  rcases hi.lt_or_eq with hi'|hi'
  · exact ⟨0, zero_mem _, by simpa⟩
  obtain ⟨y,hy⟩ := j_lift hx
  rw [← hy, j_norm] at hi hi'
  have hy0 := (small_ne_zero p).mpr hi'
  obtain ⟨n,hn,h⟩ := residue_torsion p hy0
  obtain ⟨z,hz,hzn⟩ := lift_root p h hn
  refine ⟨e.symm (j p z), root_mem_ur e hn ?_, ?_⟩
  · rw [← map_pow, ← map_pow, hzn, map_one, map_one]
  rw [map_sub, e.apply_symm_apply, ← hy, ← map_sub, j_norm]
  exact (small_eq_iff p hi ((small_ne_zero p).mp (hz ▸ hy0)).le).mp hz.symm

lemma residue {e : Pad p} {g : AutC} (hg : g ∈ OAI.NumberTheory.ShaFiniteness.inertia e)
    {x : ℂ} (hx : x ∈ padAlg e) (hi : ‖e x‖ ≤ 1) :
    ‖e (g x - x)‖ < 1 := by
  obtain ⟨z,hz,h⟩ := residue_lift hx hi
  rw [show g x - x = g (x - z) - (x - z) by rw [map_sub, (show Fixes g _ from hg) z hz]; ring, map_sub]
  rw [sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans_lt
  rw [(fixes_padQ_of_inertia hg).pad_norm (sub_mem hx (ur_le e hz)), norm_neg, max_self]
  exact h


open XL.Seed XL.North.Neck
variable {K : Type} [Field K] [NumberField K]

private def push (p : Nat.Primes) (a : Emb K) : FinEmb K p :=
  (j p).toRingHom.comp (here p a)


private lemma surj : Function.Surjective (push (K := K) p) :=
  (@Fintype.bijective_iff_injective_and_card _ _ _ (Embeddings.instFintypeRingHom K (Cp p)) _ |>.mpr
    ⟨fun _ _ h => Emb.ext fun x =>
      (via p).injective ((j p).injective (DFunLike.congr_fun h x)),
      (Emb.card K).trans (Embeddings.card K (Cp p)).symm⟩).2

open scoped Classical in
def cluster (v : FinEmb K p) : Finset (FinEmb K p) :=
  Finset.univ.filter fun w => ∀ x : 𝓞 K, ‖w x - v x‖ < 1

lemma mem_cluster {v w : FinEmb K p} :
    w ∈ cluster v ↔ ∀ x : 𝓞 K, ‖w x - v x‖ < 1 := by
  simp [cluster]

private lemma cluster_bound (a : Emb K) :
    (cluster (push p a)).card ≤ (label p a).e := by
  obtain ⟨φ,hφ⟩ := exists_froben p
  let c := cluster (push p a)
  choose b hb using fun w : c => surj w.val
  have sb (w : c) : spot p (b w) = spot p a := by
    refine RingHom.ext fun x => ?_
    rw [spot_eq, spot_eq, small_eq_iff p (bound_here ..) (bound_here ..), ← j_norm, map_sub]
    change ‖push p (b w) _ - _‖ < 1
    rw [hb]
    exact mem_cluster.mp w.property x
  let v := label p a
  have lb (w : c) : label p (b w) = label p a := by
    ext; rw [label_ideal, label_ideal, sb]
  let s := {x : Emb K | label p x = v}
  let f (t : c × Fin v.f) : s :=
    ⟨loc p (φ ^ t.2.val) • b t.1, (label_smul ..).trans (lb _)⟩
  have hit (t) (x : 𝓞 K) : spot p (f t) x = spot p a x ^ p.val ^ t.2.val := by
    dsimp only [f]
    rw [spot_smul, sb, map_pow, (air_eq_drift p).mpr hφ, drift_pow]
  have hf : Function.Injective f := by
    rintro ⟨w,i⟩ ⟨z,k⟩ h
    obtain rfl : i = k := Fin.ext (spot_exponent p a i.isLt k.isLt fun x =>
      (hit (w,i) x).symm.trans (h.symm ▸ hit (z,k) x))
    have he : b w = b z := smul_left_cancel _ (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (by rw [← hb w, ← hb z, he])) rfl
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_finsetCard, Nat.card_coe_set_eq] at hc
  rw [show s.ncard = _ from count p _ (prime_label p a)] at hc
  exact Nat.le_of_mul_le_mul_right hc v.f_pos

lemma exists_uniform_aux (v : FinEmb K p) :
    ∃ x : K, ∃ n ≥ (cluster v).card, ‖v x‖ ^ n = (p.val : ℝ)⁻¹ := by
  obtain ⟨a,rfl⟩ := surj v
  obtain ⟨x,h0,hx⟩ := V.exists_at (label p a) 1
  refine ⟨x,_,cluster_bound a,?_⟩
  change ‖j p (here p a x)‖ ^ _ = _
  rw [j_norm, norm_pow_p p a h0, show (label p a).ord x = 1 from hx, zpow_one, norm_p]

end OAI.NumberTheory.ShaFiniteness.Ram
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Pad.North ===

-- === BEGIN OAI.NumberTheory.ShaAV.NoBad ===
section
namespace SAV
open OAI.NumberTheory.ShaFiniteness

class NoBad : Prop where
  ok (X : AV) (F : Amb) [NumberField F] (h : X.Defined F) : ¬ (X.auto h).Unbounded

end SAV
end
-- === END OAI.NumberTheory.ShaAV.NoBad ===

-- === BEGIN OAI.NumberTheory.ShaAV.Torus.Division ===
section
/-!
# Division preserves algebraicity

Use finiteness of torsion to check finiteness of a Galois orbit.
-/


namespace SAV.AV

open OAI.NumberTheory.ShaFiniteness

variable [TorusKit] (X : AV) [X.Algebraic] {x : X} {n : ℕ}

theorem alg_of_nsmul (hn : 0 < n) (hx : X.Rat alg (n • x)) : X.Rat alg x := by
  obtain ⟨F, _, d⟩ := Algebraic.exists_defined (X := X)
  haveI : NeZero n := ⟨hn.ne'⟩
  apply (X.auto_smooth_iff d).mp
  apply X.auto_modest d
  refine (Set.finite_range (fun y : X.torsion n => y.val + x)).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  have : (X.auto d).act g x - x ∈ X.torsion n := by
    rw [mem_torsion, smul_sub, ← (X.auto d).act_nsmul, sub_eq_zero]
    exact hx.act hg
  exact ⟨⟨_, this⟩, sub_add_cancel ..⟩

theorem alg_torsion (hn : 0 < n) (hx : n • x = 0) : X.Rat alg x := by
  obtain ⟨F, _, d⟩ := Algebraic.exists_defined (X := X)
  apply X.alg_of_nsmul hn
  rw [hx]
  exact (d.mono (le_alg F)).rat_zero

theorem alg_of_finOrder (hx : IsOfFinAddOrder x) : X.Rat alg x := by
  obtain ⟨_, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  exact X.alg_torsion hn hx

end SAV.AV
end
-- === END OAI.NumberTheory.ShaAV.Torus.Division ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.Unbounded ===
section
/-!
# Transport of unbounded periods

Unboundedness is stable under a fixed finite extension of the base and descends
to one of the factors in a decomposition up to isogeny.
-/

noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness Module

variable {F K : Amb} {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
variable {A : GAction F X} {B : GAction F Y} {C : GAction F Z}

/-- Base change decreases the period by at most the (absolute) degree.
Indeed a suitable multiple of the twist has a point after base change, so use
its orbit. -/
lemma Twist.period_le_rest [NumberField K] (T : Twist A) (h : F ≤ K) :
    T.period ≤ (T.rest h).period * finrank ℚ K := by
  let n := (T.rest h).period
  have hn : 0 < n := (T.rest h).period_pos
  obtain ⟨x, hx⟩ := ((T.rest h).period_dvd_iff (n := n)).mp (dvd_refl _)
  have hd : (T.scale n).Defined K (-x) := by
    intro g hg
    have e : n • T.coc g = A.act g x - x := hx ⟨g.val, hg⟩
    rw [Twist.act_apply, Twist.scale_coc, natCast_zsmul, e, A.act_neg]
    abel
  have hle := T.period_le_scale (n := n) (by positivity)
  rw [Int.natAbs_natCast] at hle
  exact hle.trans (Nat.mul_le_mul_left _ ((T.scale n).period_le_finrank hd))

namespace GAction

lemma not_unbounded_iff :
    ¬ A.Unbounded ↔ ∃ m : ℕ, 0 < m ∧ ∀ T : Twist A, T.period ∣ m := by
  constructor
  · intro h
    unfold Unbounded at h
    push Not at h
    obtain ⟨n, hn⟩ := h
    exact ⟨n.factorial, Nat.factorial_pos _, fun T => Nat.dvd_factorial T.period_pos (hn T).le⟩
  · rintro ⟨m, hm, h⟩ u
    obtain ⟨T, hT⟩ := u (m+1)
    exact (Nat.not_succ_le_self m) (hT.trans (Nat.le_of_dvd hm (h T)))

lemma equivariant_symm (f : X ≃+ Y)
    (hf : ∀ σ x, f (A.act σ x) = B.act σ (f x)) (σ y) :
    f.symm (B.act σ y) = A.act σ (f.symm y) :=
  f.injective (by rw [hf, f.apply_symm_apply, f.apply_symm_apply])

namespace Unbounded

lemma infinite (u : A.Unbounded) : Infinite X := by
  by_contra! h
  obtain ⟨T, hT⟩ := u (Nat.card X + 1)
  have hf := T.smooth_zero.finite_orbit F
  have hle := hT.trans (T.period_le_orbit hf)
  exact (Nat.not_succ_le_self _) (hle.trans (Set.ncard_le_card _))

lemma extend [NumberField K] (u : A.Unbounded) (h : F ≤ K) : (A.rest h).Unbounded := by
  intro n
  obtain ⟨T, hT⟩ := u (n * finrank ℚ K)
  exact ⟨T.rest h, le_of_mul_le_mul_right (hT.trans (T.period_le_rest h)) finrank_pos⟩

/-- Passage to one of two factors using equivariant maps in both directions. -/
lemma via_two (u : A.Unbounded)
    (f : X →+ Y) (f' : Y →+ X) (g : X →+ Z) (g' : Z →+ X)
    (hf : ∀ σ x, f (A.act σ x) = B.act σ (f x))
    (hf' : ∀ σ y, f' (B.act σ y) = A.act σ (f' y))
    (hg : ∀ σ x, g (A.act σ x) = C.act σ (g x))
    (hg' : ∀ σ z, g' (C.act σ z) = A.act σ (g' z))
    (n : ℕ) (pos : 0 < n) (h : ∀ x, f' (f x) + g' (g x) = n • x) :
    B.Unbounded ∨ C.Unbounded := by
  by_contra! hBC
  obtain ⟨b, hb, hB⟩ := not_unbounded_iff.mp hBC.1
  obtain ⟨c, hc, hC⟩ := not_unbounded_iff.mp hBC.2
  apply not_unbounded_iff.mpr _ u
  refine ⟨b*c*n, by positivity, fun T => ?_⟩
  obtain ⟨y, hy⟩ := ((T.map B f hf).period_dvd_iff (n := b*c)).mp (dvd_mul_of_dvd_left (hB _) _)
  obtain ⟨z, hz⟩ := ((T.map C g hg).period_dvd_iff (n := b*c)).mp (dvd_mul_of_dvd_right (hC _) _)
  simp only [Twist.map_coc] at hy hz
  refine T.period_dvd_iff.mpr ⟨f' y + g' z, fun σ => ?_⟩
  rw [mul_smul, ← h, smul_add, ← map_nsmul f', ← map_nsmul g', hy, hz,
    map_sub, map_sub, hf', hg', A.act_add]
  abel

lemma via_iso (u : A.Unbounded) (f : X ≃+ Y)
    (hf : ∀ σ x, f (A.act σ x) = B.act σ (f x)) : B.Unbounded := by
  have hs := equivariant_symm f hf
  exact or_self_iff.mp (u.via_two f f.symm f f.symm hf hs hf hs 2 (by decide)
    (fun x => by simp [two_smul]))

end Unbounded

end GAction
end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.Unbounded ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Pad.Orbit ===
section
/-!
# Absolute inertia orbits

We use the finite coset space of embeddings under absolute inertia.
-/


noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes}

section
variable (K : Amb) (e : Pad p)

/-- Base change to the unramified field. -/
def loc : Amb := K ⊔ ur e

/-- Stabilizer on K. -/
def stab : Subgroup (inertia e) := (fixer K).subgroupOf _

/-- Orbit under inertia. -/
abbrev Orbit := inertia e ⧸ stab K e

def mk {e : Pad p} (g : inertia e) : Orbit K e := g

/-- Ramification index. -/
def idx : ℕ := (stab K e).index

end

variable {K L : Amb} {e : Pad p}


instance [NumberField K] : (stab K e).FiniteIndex :=
  Subgroup.instFiniteIndex_subgroupOf _ _

scoped instance [NumberField K] : Fintype (Orbit K e) :=
  Fintype.ofFinite _

lemma le_loc : K ≤ loc K e := le_sup_left
lemma ur_le_loc : ur e ≤ loc K e := le_sup_right

lemma mem_loc {x : ℂ} :
    x ∈ loc K e ↔ ∀ g : inertia e, g ∈ stab K e → g.val x = x := by
  rw [mem_iff_fixed]
  exact ⟨fun h g hg => h _ (fixes_sup.mpr ⟨hg,g.property⟩),
    fun h g hg => h ⟨g,(fixes_sup.mp hg).2⟩ (fixes_sup.mp hg).1⟩

lemma loc_mono (h : K ≤ L) : loc K e ≤ loc L e :=
  sup_le_sup_right h _

lemma stab_anti (h : K ≤ L) : stab L e ≤ stab K e :=
  fun _ hg => fixer_le.mpr h hg

lemma mk_surjective : Function.Surjective (mk K (e := e)) :=
  QuotientGroup.mk_surjective

lemma mk_out (a : Orbit K e) : mk K a.out = a :=
  Quotient.out_eq a

scoped instance : One (Orbit K e) := ⟨mk K 1⟩

lemma mk_one : mk K (1 : inertia e) = 1 := rfl

lemma mk_eq {g h : inertia e} :
    mk K g = mk K h ↔ g⁻¹ * h ∈ stab K e :=
  QuotientGroup.eq

lemma mk_eq_one {g : inertia e} : mk K g = 1 ↔ g ∈ stab K e := by
  rw [eq_comm, ← mk_one, mk_eq, inv_one, one_mul]

lemma smul_mk (g h : inertia e) : g • mk K h = mk K (g * h) := rfl

def rep (a : Orbit K e) : AutC := a.out.val

lemma rep_mk (g : inertia e) {x : ℂ} (hx : x ∈ loc K e) :
    rep (mk K g) x = g.val x := by
  have h := mem_loc.mp hx _ (mk_eq.mp (mk_out (mk K g)))
  exact (rep (mk K g)).eq_symm_apply.mp h.symm

lemma rep_one {x : ℂ} (hx : x ∈ loc K e) : rep (1 : Orbit K e) x = x :=
  rep_mk 1 hx

lemma rep_smul (g : inertia e) (a : Orbit K e) {x : ℂ} (hx : x ∈ loc K e) :
    rep (g • a) x = g.val (rep a x) := by
  obtain ⟨h,rfl⟩ := mk_surjective a
  rw [smul_mk, rep_mk _ hx, rep_mk _ hx]; rfl

def emb (a : Orbit K e) : FinEmb K p :=
  padRes K ((rep a).trans e)

lemma emb_one : emb (1 : Orbit K e) = padRes K e :=
  RingHom.ext fun x => congrArg e (rep_one (le_loc x.property))

lemma emb_mk (g : inertia e) (x : K) :
    emb (mk K g) x = e (g.val x) :=
  congrArg e (rep_mk g (le_loc x.property))

lemma emb_injective : Function.Injective (emb (K := K) (e := e)) := by
  intro a b h
  rw [← mk_out a, ← mk_out b, mk_eq]
  change a.out.val⁻¹ * b.out.val ∈ fixer K
  exact mem_fixer_iff.mpr fun x hx => e.injective (DFunLike.congr_fun h ⟨x,hx⟩)


variable [NumberField K]

lemma card_orbit : Fintype.card (Orbit K e) = idx K e :=
  Nat.card_eq_fintype_card.symm

lemma idx_pos : 0 < idx K e := by
  rw [← card_orbit]; exact Fintype.card_pos

lemma loc_le : loc K e ≤ padAlg e :=
  sup_le ((le_alg K).trans (alg_le_padAlg e)) (ur_le e)

lemma rep_mem (a : Orbit K e) {x : ℂ} (hx : x ∈ loc K e) : rep a x ∈ padAlg e :=
  (fixes_padQ_of_inertia a.out.property).map_mem_padAlg (loc_le hx)

lemma rep_norm (a : Orbit K e) {x : ℂ} (hx : x ∈ loc K e) :
    ‖e (rep a x)‖ = ‖e x‖ :=
  (fixes_padQ_of_inertia a.out.property).pad_norm (loc_le hx)

lemma emb_mem (a : Orbit K e) : emb a ∈ cluster (padRes K e) := by
  refine mem_cluster.mpr fun x => ?_
  change ‖e (rep a x) - e x‖ < 1
  rw [← map_sub]
  exact residue a.out.property (loc_le (le_loc (x : K).property))
    (finEmb_norm_le_one (padRes K e) x)

end OAI.NumberTheory.ShaFiniteness.Ram
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Pad.Orbit ===

-- === BEGIN OAI.NumberTheory.ShaAV.Twist.Descent ===
section
/-!
# Finite-level descent

We isolate two conditions:
* good behavior of multiplication and of smooth points;
* at each torsion level, all twists with cocycle valued in that torsion are
  split (at the cocycle level, not just on classes) by a single finite extension.

The former permits normalizing a twist of given period so its cocycle takes
values in the corresponding torsion. The latter then gives finiteness at every
fixed period. This is the bridge to working with unbounded periods.

Adapted from `ShaFiniteness.Descent`.
-/

noncomputable section
namespace SAV

open OAI.NumberTheory.ShaFiniteness

variable {F K : Amb} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
variable {A : GAction F X} {B : GAction F Y} {m : ℕ}

namespace GAction

structure Regular (A : GAction F X) : Prop where
  modest : A.Modest
  div (m : ℕ) (pos : 0 < m) (x : X) : ∃ y, m • y = x
  finite (m : ℕ) (pos : 0 < m) : {x : X | m • x = 0}.Finite

def LevelFinite (A : GAction F X) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ L : Amb, NumberField L ∧
    ∀ T : Twist A, T.Killed m → T.Defined L 0

lemma Regular.of_iso (r : B.Regular) (f : X ≃+ Y)
    (hf : ∀ g x, f (A.act g x) = B.act g (f x)) : A.Regular where
  modest := Action.modest_of_injective r.modest f f.injective hf
  div m pos x := by
    obtain ⟨y, hy⟩ := r.div m pos (f x)
    exact ⟨f.symm y, f.injective (by rw [map_nsmul, f.apply_symm_apply, hy])⟩
  finite m pos := by
    refine Set.Finite.of_finite_image ?_ f.injective.injOn
    apply (r.finite m pos).subset
    rintro _ ⟨x, (hx : m • x = 0), rfl⟩
    show m • f x = 0
    rw [← map_nsmul, hx, map_zero]

lemma LevelFinite.of_rest [NumberField K] (h : F ≤ K) (s : (A.rest h).LevelFinite) :
    A.LevelFinite := by
  intro m pos
  obtain ⟨L, _, hL⟩ := s m pos
  exact ⟨K ⊔ L, inferInstance, fun T k =>
    (Action.defined_rest_iff h).mp (hL (T.rest h) (k.rest h))⟩

lemma LevelFinite.of_injective (s : B.LevelFinite) (f : X →+ Y)
    (inj : Function.Injective f) (hf : ∀ g x, f (A.act g x) = B.act g (f x)) :
    A.LevelFinite := by
  intro m pos
  obtain ⟨L, _, hL⟩ := s m pos
  refine ⟨L, inferInstance, fun T k g hg => inj ?_⟩
  have hd := hL _ (k.map B f hf)
  rw [← T.map_act B f hf, map_zero]
  exact hd g hg

lemma orbit_division {x : X} (hx : A.Defined K (m • x)) :
    A.orbit K x ⊆ (· + x) '' {t : X | m • t = 0} := by
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨A.act g x - x, ?_, sub_add_cancel _ _⟩
  show m • (A.act g x - x) = 0
  rw [smul_sub, ← A.act_nsmul, hx g hg, sub_self]

lemma Regular.smooth_nsmul_iff (r : A.Regular) (pos : 0 < m) {x : X} :
    A.Smooth (m • x) ↔ A.Smooth x := by
  refine ⟨fun hx => r.modest x ?_, fun hx => hx.nsmul m⟩
  exact ((r.finite m pos).image _).subset (orbit_division hx.alg)

end GAction

/-- Normalize the cocycle so it takes values in the torsion of the specified level. -/
lemma Twist.exists_killed (T : Twist A) (r : A.Regular)
    (pos : 0 < m) (h : T.period ∣ m) :
    ∃ U : Twist A, U.toClass = T.toClass ∧ U.Killed m := by
  obtain ⟨x, hx⟩ := T.period_dvd_iff.mp h
  have hs : A.Smooth x := by
    obtain ⟨L, _, hd⟩ := T.smooth_zero
    exact ⟨L, inferInstance, fun g hg => sub_eq_zero.mp (by
      rw [← hx, show T.coc g = 0 from hd g hg, smul_zero])⟩
  obtain ⟨y, rfl⟩ := r.div m pos x
  have hy := (r.smooth_nsmul_iff pos).mp hs
  refine ⟨T.shift y hy, T.toClass_shift y hy, fun g => ?_⟩
  rw [T.shift_coc, Pi.sub_apply, A.boundary_apply, smul_sub, hx, smul_sub, A.act_nsmul, sub_self]

lemma Twist.exists_normalized (T : Twist A) (r : A.Regular) :
    ∃ U : Twist A, U.period = T.period ∧ U.Killed U.period := by
  obtain ⟨U, e, k⟩ := T.exists_killed r T.period_pos dvd_rfl
  have he : U.period = T.period := congrArg addOrderOf e
  exact ⟨U, he, he.symm ▸ k⟩

namespace GAction

def killedSet (A : GAction F X) (m : ℕ) : Set (fixer F → X) :=
  {c | ∃ T : Twist A, T.Killed m ∧ T.coc = c}

lemma LevelFinite.finite_killed (s : A.LevelFinite) (r : A.Regular) (pos : 0 < m) :
    (A.killedSet m).Finite := by
  obtain ⟨L, _, hL⟩ := s m pos
  let tor := {x : X | m • x = 0}
  have : Finite tor := r.finite m pos
  have : Nonempty tor := ⟨⟨0, smul_zero m⟩⟩
  let res (g : fixer F) := embC L g.val
  apply (Set.finite_range (fun f : (L →ₐ[ℚ] ℂ) → tor => fun g => (f (res g)).val)).subset
  rintro _ ⟨T, k, rfl⟩
  have h : Function.FactorsThrough (fun g => (⟨_, k g⟩ : tor)) res :=
    fun _ _ e => Subtype.ext ((hL T k).act_congr (mem_fixer_iff.mp (embC_eq.mp e)))
  obtain ⟨f, hf⟩ := (Function.factorsThrough_iff _).mp h
  exact ⟨f, funext fun g => congrArg Subtype.val (congrFun hf.symm g)⟩

lemma LevelFinite.finite_level (s : A.LevelFinite) (r : A.Regular) (pos : 0 < m) :
    (Twist.toClass '' {T : Twist A | T.period ∣ m}).Finite := by
  apply ((s.finite_killed r pos).image A.mkClass).subset
  rintro _ ⟨T, h, rfl⟩
  obtain ⟨U, e, k⟩ := T.exists_killed r pos h
  exact ⟨U.coc, ⟨U, k, rfl⟩, e⟩

/-- It suffices to bound periods. -/
theorem LevelFinite.finite_classes (s : A.LevelFinite) (r : A.Regular)
    (h : ¬ A.Unbounded) : (Set.range (Twist.toClass (A := A))).Finite := by
  obtain ⟨m, pos, hm⟩ := not_unbounded_iff.mp h
  apply (s.finite_level r pos).subset
  rintro _ ⟨T, rfl⟩
  exact ⟨T, hm T, rfl⟩

end GAction
end SAV
end
end
-- === END OAI.NumberTheory.ShaAV.Twist.Descent ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Pad.Radius ===
section
/-!
# Uniformizers and inertia

We have a uniformizer candidate from XL with norm p^{-1/r},
where r is at least the size of the residue class. Taking a product
over absolute inertia conjugates gives the opposite inequality.
It also shows that absolute inertia indeed realizes all the
embeddings in a single residue class.
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {K : Amb} [NumberField K] {e : Pad p}

open Real

def rad (K : Amb) (e : Pad p) : ℝ := exp (-log p.val / idx K e)

lemma invp_pos (p : Nat.Primes) : 0 < (p.val : ℝ)⁻¹ :=
  inv_pos_of_pos (by exact_mod_cast p.property.pos)

omit [NumberField K] in
lemma rad_pos : 0 < rad K e := exp_pos _

lemma rad_lt : rad K e < 1 :=
  exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (neg_neg_of_pos (log_pos (by exact_mod_cast p.property.one_lt)))
    (Nat.cast_pos.mpr idx_pos))

lemma rad_pow : rad K e ^ idx K e = (p.val : ℝ)⁻¹ := by
  rw [rad, ← exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr idx_pos).ne', exp_neg,
    exp_log (by exact_mod_cast p.property.pos)]

open scoped Classical

private def images (K : Amb) [NumberField K] (e : Pad p) (x : ℂ) :=
  Finset.univ.image (fun a : Orbit K e => rep a x)


private lemma image_pow {x : ℂ} (hx : x ∈ loc K e) (lt : ‖e x‖ < 1) :
    ‖e x‖ ^ (images K e x).card ≤ (p.val : ℝ)⁻¹ := by
  let s := images K e x
  have perm {g : AutC} (hg : g ∈ inertia e) {y} (hy : y ∈ s) : g y ∈ s := by
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rep_smul ⟨g,hg⟩ a hx⟩
  have hm : (∏ y ∈ s, y) ∈ ur e := by
    refine mem_iff_fixed.mpr fun g hg => ?_
    rw [map_prod]
    refine Finset.prod_bijective g g.bijective
      (fun y => ⟨perm hg, fun hy => ?_⟩) (fun _ _ => rfl)
    exact g.symm_apply_apply y ▸ perm ((inertia e).inv_mem hg) hy
  have he : ‖e (∏ y ∈ s, y)‖ = ‖e x‖ ^ s.card := by
    rw [map_prod, norm_prod, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun y hy => ?_
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hy
    exact rep_norm a hx
  have hs : 0 < s.card := by simp [s, images]
  exact he ▸ ur_bound hm (he.trans_lt (pow_lt_one₀ (norm_nonneg _) lt hs.ne'))


lemma le_rad {x : ℂ} (hx : x ∈ loc K e) (lt : ‖e x‖ < 1) : ‖e x‖ ≤ rad K e := by
  apply le_of_pow_le_pow_left₀ (idx_pos (K := K) (e := e)).ne' rad_pos.le
  rw [rad_pow]
  refine le_trans (pow_le_pow_of_le_one (norm_nonneg _) lt.le ?_) (image_pow hx lt)
  rw [← card_orbit, ← Finset.card_univ]
  exact Finset.card_image_le

structure Uniform (K : Amb) (e : Pad p) (x : ℂ) : Prop where
  mem : x ∈ loc K e
  norm : ‖e x‖ = rad K e

lemma Uniform.inj {x} (hx : Uniform K e x) :
    Function.Injective (fun a : Orbit K e => rep a x) := by
  have h := image_pow hx.mem (hx.norm.trans_lt rad_lt)
  rw [hx.norm, ← rad_pow (K := K) (e := e)] at h
  have hi := (pow_right_strictAnti₀ rad_pos rad_lt).le_iff_ge.mp h
  rw [← card_orbit, ← Finset.card_univ] at hi
  simpa using Finset.card_image_iff.mp (hi.antisymm' Finset.card_image_le)

private lemma orbit_result (K : Amb) [NumberField K] (e : Pad p) :
    cluster (padRes K e) = Finset.univ.image (emb (K := K) (e := e)) ∧
      ∃ x : K, Uniform K e x := by
  obtain ⟨x,n,hn,hx⟩ := exists_uniform_aux (padRes K e)
  change ‖e x‖ ^ n = _ at hx
  let S := Finset.univ.image (emb (K := K) (e := e))
  have hc : S.card = idx K e := (Finset.card_image_of_injective _ emb_injective).trans
    (Finset.card_univ.trans card_orbit)
  have hs : S ⊆ cluster (padRes K e) := Finset.image_subset_iff.mpr fun a _ => emb_mem a
  have hm := le_loc (e := e) x.property
  have hl : ‖e x‖ < 1 := by
    by_contra! h
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)).not_ge
      ((one_le_pow₀ h).trans_eq hx)
  have hu := le_rad hm hl
  have hn' : n ≤ idx K e := (pow_right_strictAnti₀ rad_pos rad_lt).le_iff_ge.mp
    ((rad_pow (K := K) (e := e)).trans_le
      (hx.symm.trans_le (pow_le_pow_left₀ (norm_nonneg _) hu _)))
  refine ⟨(Finset.eq_of_subset_of_card_le hs (by rw [hc]; exact hn.trans hn')).symm,
    x, hm, hu.antisymm (le_of_pow_le_pow_left₀
      (idx_pos (K := K) (e := e)).ne' (norm_nonneg _) ?_)⟩
  rw [rad_pow, ← hx, hn'.antisymm (by rw [← hc]; exact (Finset.card_le_card hs).trans hn)]


lemma exists_uniform (K : Amb) [NumberField K] (e : Pad p) : ∃ x : 𝓞 K, Uniform K e x := by
  obtain ⟨y,hy⟩ := (orbit_result K e).2
  let v := padRes K e
  obtain ⟨x,hx,_⟩ := weak_single v y (hy.norm.trans_le rad_lt.le)
    (fun _ => rad K e) (fun _ => rad_pos)
  exact ⟨x, le_loc (x : K).property, (cp_norm_eq_of_sub_lt
    ((hx v rfl).trans_eq hy.norm.symm)).trans hy.norm⟩

lemma cluster_iff {w : FinEmb K p} :
    w ∈ cluster (padRes K e) ↔ ∃ a : Orbit K e, emb a = w := by
  simp [(orbit_result K e).1]

end OAI.NumberTheory.ShaFiniteness.Ram
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Pad.Radius ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Pad.Expansion ===
section
/-!
# Expansion in a local uniformizer
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {e : Pad p}

open Polynomial


lemma cp_sum_dominant {ι : Type*} {s : Finset ι} {f : ι → Cp p}
    {i : ι} (hi : i ∈ s) (pos : 0 < ‖f i‖)
    (h : ∀ j ∈ s, j ≠ i → ‖f j‖ < ‖f i‖) :
    ‖∑ j ∈ s, f j‖ = ‖f i‖ := by
  classical
  apply cp_norm_eq_of_sub_lt
  rw [← Finset.sum_erase_eq_sub hi]
  rcases (s.erase i).eq_empty_or_nonempty with h0|hne
  · simpa [h0] using pos
  obtain ⟨j,hj,hj'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne f
  exact hj'.trans_lt (h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj))

/-- If the powers have values distinct modulo the value group of N,
the evaluation norm is at least the norm of every term. -/
lemma term_le (N : Amb) {x : ℂ} (pos : 0 < ‖e x‖) (lt : ‖e x‖ < 1) {d : ℕ}
    (gap : ∀ y ∈ N, ‖e y‖ < 1 → ‖e y‖ ≤ ‖e x‖ ^ d)
    {P : ℂ[X]} (hP : ∀ i, P.coeff i ∈ N) (hd : P.natDegree < d)
    {i : ℕ} (hi : i < d) :
    ‖e (P.coeff i)‖ * ‖e x‖ ^ i ≤ ‖e (P.eval x)‖ := by
  let f j := e (P.coeff j * x ^ j)
  have eh j : ‖f j‖ = ‖e (P.coeff j)‖ * ‖e x‖ ^ j := by simp [f, norm_mul]
  have ne {j k : ℕ} (l : j < k) (hk : k < d) (pk : 0 < ‖f k‖) :
      ‖f j‖ ≠ ‖f k‖ := by
    intro eq
    have rat : ‖e (P.coeff j / P.coeff k)‖ = ‖e x‖ ^ (k - j) := by
      rw [eh] at pk
      rw [map_div₀, norm_div, div_eq_iff (left_ne_zero_of_mul pk.ne')]
      apply mul_right_cancel₀ (pow_pos pos j).ne'
      rw [← eh, eq, eh, mul_comm (_ ^ (k-j)), mul_assoc, ← pow_add, Nat.sub_add_cancel l.le]
    have h := gap _ (N.div_mem (hP j) (hP k))
      (rat.trans_lt (pow_lt_one₀ pos.le lt (by omega)))
    exact (pow_right_strictAnti₀ pos lt (by omega)).not_ge (rat.symm.trans_le h)
  rw [← eh, eval_eq_sum_range' hd, map_sum]
  obtain ⟨k,hk,h⟩ := Finset.exists_max_image (Finset.range d) (fun j => ‖f j‖)
    ⟨i, Finset.mem_range.mpr hi⟩
  refine (h i (Finset.mem_range.mpr hi)).trans ?_
  by_cases pk : 0 < ‖f k‖
  · refine (cp_sum_dominant hk pk fun j hj hn => (h j hj).lt_of_ne ?_).ge
    rcases hn.lt_or_gt with l|l
    · exact ne l (Finset.mem_range.mp hk) pk
    · exact fun e => ne l (Finset.mem_range.mp hj) (pk.trans_eq e.symm) e.symm
  exact (not_lt.mp pk).trans (norm_nonneg _)


variable {K : Amb} [NumberField K] {x : ℂ}

/-- Integral interpolation across the absolute inertia orbit. -/
lemma Uniform.expand (hx : Uniform K e x) {y : ℂ} (hy : y ∈ loc K e)
    (hi : ‖e y‖ ≤ 1) :
    ∃ P : ℂ[X], (∀ i, ‖e (P.coeff i)‖ ≤ 1) ∧
      ∀ a : Orbit K e, P.eval (rep a x) = rep a y := by
  classical
  let s : Finset (Orbit K e) := Finset.univ
  let r (a : Orbit K e) := rep a y
  let P := Lagrange.interpolate s (fun a => rep a x) r
  have he (a : Orbit K e) : P.eval (rep a x) = rep a y :=
    Lagrange.eval_interpolate_at_node _ hx.inj.injOn (Finset.mem_univ a)
  have h0 := he 1
  rw [rep_one hx.mem, rep_one hy] at h0
  have hd : P.degree < s.card := Lagrange.degree_interpolate_lt _ hx.inj.injOn
  have hP i : P.coeff i ∈ ur e := by
    rw [mem_iff_fixed]
    intro g hg
    have h : P.map g.toRingHom = P := by
      refine Polynomial.eq_of_degrees_lt_of_eval_index_eq s hx.inj.injOn
        (degree_map_le.trans_lt hd) hd (fun a _ => ?_)
      let u : inertia e := ⟨g,hg⟩
      rw [he, ← smul_inv_smul u a, rep_smul _ _ hx.mem, rep_smul _ _ hy]
      change (P.map g.toRingHom).eval (g.toRingHom _) = _
      rw [eval_map_apply, he]
      rfl
    exact (coeff_map g.toRingHom i).symm.trans (congrArg (fun Q => Q.coeff i) h)

  have hdn : P.natDegree < idx K e := by
    by_cases hz : P = 0
    · simpa [hz] using (idx_pos (K := K) (e := e))
    rw [natDegree_lt_iff_degree_lt hz]
    simpa only [s, Finset.card_univ, card_orbit] using hd
  refine ⟨P, fun i => ?_, he⟩
  rcases lt_or_ge i (idx K e) with hil|hig
  · have pos := rad_pos.trans_eq hx.norm.symm
    have lt := hx.norm.trans_lt rad_lt
    have hb := term_le _ pos lt
      (fun _ hm hlt => (ur_bound hm hlt).trans_eq (by rw [hx.norm, rad_pow])) hP hdn hil
    rw [h0, hx.norm] at hb
    by_contra! hn
    have hi' : ‖e (P.coeff i)‖⁻¹ ≤ (p.val : ℝ)⁻¹ := by
      have hv : ‖e (P.coeff i)⁻¹‖ < 1 := by rw [map_inv₀, norm_inv]; exact inv_lt_one_of_one_lt₀ hn
      simpa using ur_bound ((ur e).inv_mem (hP i)) hv
    have hr := pow_right_strictAnti₀ (rad_pos (K := K) (e := e)) rad_lt hil
    refine (hi'.trans_lt (rad_pow.symm.trans_lt hr)).not_ge ?_
    rw [← one_div, le_div_iff₀' (zero_lt_one.trans hn)]
    exact hb.trans hi
  · simp [coeff_eq_zero_of_natDegree_lt (hdn.trans_le hig)]


lemma cp_le {a b : cpInt p} (h : a ∣ b) : ‖(b : Cp p)‖ ≤ ‖(a : Cp p)‖ := by
  obtain ⟨z,rfl⟩ := h
  change ‖(a : Cp p) * z‖ ≤ _
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) z.property

def Uniform.node (hx : Uniform K e x) (a : Orbit K e) : cpInt p :=
  ⟨e (rep a x), (rep_norm a hx.mem).trans_le (hx.norm.trans_le rad_lt.le)⟩

lemma Uniform.node_injective (hx : Uniform K e x) : Function.Injective hx.node :=
  fun _ _ h => hx.inj (e.injective (congrArg Subtype.val h))

lemma Uniform.expand_cp (hx : Uniform K e x) {y : ℂ} (hy : y ∈ loc K e)
    (hi : ‖e y‖ ≤ 1) :
    ∃ P : Polynomial (cpInt p),
      ∀ a, (↑(P.eval (hx.node a) : cpInt p) : Cp p) = e (rep a y) := by
  obtain ⟨P,hP,h⟩ := hx.expand hy hi
  let i := algebraMap (cpInt p) (Cp p)
  have hl : P.map e.toRingHom ∈ lifts i := (lifts_iff_coeff_lifts ..).mpr (fun j => by
    rw [coeff_map]; exact ⟨⟨_, hP j⟩, rfl⟩)
  obtain ⟨Q,hQ⟩ := (mem_lifts ..).mp hl
  refine ⟨Q,fun a => ?_⟩
  change i _ = _
  rw [← eval_map_apply, hQ]
  change (P.map _).eval (e.toRingHom _) = _
  rw [eval_map_apply, h]
  rfl


lemma Uniform.distance_le (hx : Uniform K e x) {y : ℂ} (hy : y ∈ loc K e)
    (hi : ‖e y‖ ≤ 1) (a b : Orbit K e) :
    ‖e (rep a y) - e (rep b y)‖ ≤ ‖e (rep a x) - e (rep b x)‖ := by
  obtain ⟨P,hP⟩ := hx.expand_cp hy hi
  rw [← hP, ← hP]
  exact cp_le (sub_dvd_eval_sub (hx.node a) (hx.node b) P)

end OAI.NumberTheory.ShaFiniteness.Ram
end
end
-- === END OAI.NumberTheory.ShaFiniteness.Pad.Expansion ===

end Conjectures.Bsd.ShaAvCoarsePoincareDescent
