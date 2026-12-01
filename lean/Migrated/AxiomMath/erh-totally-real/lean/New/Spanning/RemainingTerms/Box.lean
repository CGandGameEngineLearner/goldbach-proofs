import Lib.Adelic.Adeles.SemilocalProducts
import New.Spanning.Unfolding.Setup

/-!
# The box

Let `S : Filling E 𝔰` be admissible data for a CM field `E` and a shape `𝔰`, with `M = S.M` the
level and `b = S.b`. Consider the tuples of complex numbers, one for each infinite place, modulo
`M 𝓞_E`, and fix a measurable set `D` of representatives, each coordinate of each point of `D`
having modulus at most `b ^ 26`.

An archimedean point `y` is reduced if the entries above the diagonal of its triangular matrix
`S.ratTriangle y` lie in `D`. It is boxed if it is reduced and lies in the cut at every place `v`,
that is, `besselLength (y v) ≤ b ^ (6 n + 2)`, where `n = 𝔰.n = 𝔰.ϱ + 1`.

Notions from other files:
* `frameVector z a`: for `z` in `𝔰.G₁`, the image of the `a`-th frame vector under `z⁻¹`;
  `orthoFrame z` is the result of the Gram–Schmidt process on these vectors.
* `gramSchmidtMatrix z`: the unitriangular matrix of the coefficients of `frameVector z` in
  `orthoFrame z`; `S.ratTriangle` reads it in the rational frame.
* `besselLength z`: the infimum of `‖s * z‖ + 1` over `s` in the Bessel subgroup.
* `frameBox r`: the points at which all frame vectors have length at most `r`.

## Main definitions and results

* `New.Filling.exists_isResidueDomain`: such a set `D` exists.
* `New.Filling.boxedPoints`: the boxed points.
* `New.Filling.mul_mem_boxedPoints_iff`: invariance under the unipotent elements fixing the frame.
* `New.Filling.mem_frameBox_of_mem_boxedPoints`: at a boxed point the frame vectors have length at
  most `b ^ (37 n)`.
-/

open NumberField Matrix Set ENNReal

namespace New.Filling

/-- Let `V` be an abelian group and a standard Borel space with measurable translations. Let `L` be
a countable subgroup and `B` a measurable set that meets every coset of `L` in a finite nonempty
set. Then `B` contains a measurable set of representatives of the cosets. -/
lemma _root_.New.exists_measurableSet_existsUnique_add_mem {V : Type*} [AddCommGroup V]
    [MeasurableSpace V] [StandardBorelSpace V] [MeasurableAdd V] (L : AddSubgroup V) [Countable L]
    {B : Set V} (hB : MeasurableSet B) (h_nonempty : ∀ w : V, ∃ l : L, l.val + w ∈ B)
    (h_finite : ∀ w : V, {l : L | l.val + w ∈ B}.Finite) :
    ∃ D ⊆ B, MeasurableSet D ∧ ∀ w : V, ∃! l : L, l.val + w ∈ D := by
  -- In each coset take the point of `B` at which a measurable injection `f` to `ℝ` is least.
  let f : V → ℝ := MeasureTheory.embeddingReal V
  have hf : MeasurableEmbedding f := MeasureTheory.measurableEmbedding_embeddingReal V
  let least (l : L) : Set V := {w : V | l.val + w ∈ B → f w ≤ f (l.val + w)}
  have h_meas (l : L) : MeasurableSet (least l) :=
    .imp (measurable_const_add _ hB)
      (measurableSet_le hf.measurable (hf.measurable.comp (measurable_const_add _)))
  refine ⟨B ∩ ⋂ l : L, least l, inter_subset_left, hB.inter (.iInter h_meas), fun w ↦ ?_⟩
  obtain ⟨l₀, hl₀, h_least⟩ : ∃ l₀ : L, l₀.val + w ∈ B ∧
      ∀ l : L, l.val + w ∈ B → f (l₀.val + w) ≤ f (l.val + w) :=
    exists_min_image {l : L | l.val + w ∈ B} (fun l : L ↦ f (l.val + w)) (h_finite w)
      (h_nonempty w)
  refine ⟨l₀, ⟨hl₀, mem_iInter.2 fun l hl ↦ ?_⟩, ?_⟩
  · -- `l₀ + w` is least in its coset.
    show f (l₀.val + w) ≤ f (l.val + (l₀.val + w))
    rw [← add_assoc, ← AddSubgroup.coe_add] at hl ⊢
    exact h_least (l + l₀) hl
  · -- Any least point of the coset has the same value of `f`.
    rintro l ⟨hl, hl_least⟩
    have h_least_l : (l₀ - l).val + (l.val + w) ∈ B →
        f (l.val + w) ≤ f ((l₀ - l).val + (l.val + w)) :=
      mem_iInter.1 hl_least (l₀ - l)
    rw [AddSubgroup.coe_sub, ← add_assoc, sub_add_cancel] at h_least_l
    have h_eq : l.val + w = l₀.val + w :=
      hf.injective ((h_least_l hl₀).antisymm (h_least l hl))
    exact Subtype.ext (add_right_cancel h_eq)

/-- Few integral vectors have bounded conjugates. If `f` maps `A` injectively to vectors in `E^ι`
whose entries are algebraic integers of absolute value at most `r` under the embedding `Φ v` of
every infinite place `v` (chosen by the instance `PlaceEmbedding E`), then `A` has at most
`(1 + 2 r) ^ (2 |ι| m)` elements, where `m = Core.numInfPlaces E` is the number of infinite
places. -/
lemma encard_le_of_isIntegral_norm_le {α ι E : Type*} [Fintype ι] {A : Set α} [Field E]
    [NumberField E] [PlaceEmbedding E] {r : ℝ} (f : α → ι → E) (hr : 0 ≤ r)
    (hf : ∀ a ∈ A, ∀ i : ι, IsIntegral ℤ (f a i) ∧ ∀ v : InfinitePlace E, ‖Φ v (f a i)‖ ≤ r)
    (h_inj : InjOn f A) :
    A.encard ≤ ENNReal.ofReal ((1 + 2 * r) ^ (Fintype.card ι * Core.numInfPlaces E * 2)) := by
  -- Embed `A` in `ℂ ^ (ι × places)`, a real space of dimension `card ι * Core.numInfPlaces E * 2`.
  -- The image lies in the ball of radius `r` and its points are at distance at least `1`.
  let F (a : α) (p : ι × InfinitePlace E) : ℂ := Φ p.2 (f a p.1)
  have h_separated : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 1 ≤ ‖F a - F b‖ := by
    -- An algebraic integer whose conjugates all have absolute value below `1` is zero.
    intro a ha b hb hab
    by_contra! h_close
    have h_ne : f a ≠ f b := fun h_eq ↦ hab (h_inj ha hb h_eq)
    refine h_ne (funext fun i ↦ eq_of_sub_eq_zero ?_)
    have h_integral : IsIntegral ℤ (f a i - f b i) := (hf a ha i).left.sub (hf b hb i).left
    refine eq_zero_of_forall_norm_lt_one h_integral fun v ↦ ?_
    have h_lt : ‖(F a - F b) (i, v)‖ < 1 := (norm_le_pi_norm _ (i, v)).trans_lt h_close
    simpa [F] using h_lt
  have h_bounded : ∀ a ∈ A, ‖F a‖ ≤ r := fun a ha ↦
    (pi_norm_le_iff_of_nonneg hr).2 fun p ↦ (hf a ha p.1).right p.2
  -- The packing bound: `1`-separated points in a ball of radius `r` number at most
  -- `(1 + 2 r) ^ dim`.
  grw [encard_le_of_separated one_pos hr h_separated h_bounded]
  simp [Module.finrank_pi_fintype]

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}
  {D : ℕ → Set (InfinitePlace E → ℂ)}

/-- Clearing `S.defectIdele ^ d` by `S.defectDenCard ^ d` makes every element of the fractional
lattice `S.defectIdeal d` an algebraic integer of `E` (requiring no `defectIdele_mem_Ô`). -/
lemma defectDenCard_pow_mul_defectIdeal_isIntegral {d : ℕ} {x : E} (hx : x ∈ S.defectIdeal d) :
    IsIntegral ℤ ((S.defectDenCard : E) ^ d * x) := by
  have hβd : (((S.defectDenCard : ℕ) : 𝔸f E) ^ d) * (S.defectIdele ^ d).val ∈ Ô E := by
    rw [Units.val_pow_eq_pow_val, ← mul_pow]
    exact pow_mem S.defectDenCard_mul_defectIdele_mem_Ô d
  have h_mem : algebraMap E (𝔸f E) ((S.defectDenCard : E) ^ d * x) ∈ Ô E := by
    have h1 := mul_mem hβd hx
    rw [mul_assoc, ← mul_assoc (S.defectIdele ^ d).val, Units.mul_inv, one_mul] at h1
    simpa [map_mul, map_pow, map_natCast] using h1
  exact algebraMap_mem_Ô.1 h_mem

/-- A tuple of complex numbers, one for each infinite place, lies in `S.levelMultiples d`, the
multiples of `M = S.M` by elements of `S.defectIdeal d`, if and only if it consists of the images
of `M x` for some `x ∈ S.defectIdeal d`. -/
lemma mem_levelMultiples {d : ℕ} {w : InfinitePlace E → ℂ} :
    w ∈ S.levelMultiples d ↔
      ∃ x : S.defectIdeal d, (fun v : InfinitePlace E ↦ Φ v (S.M * (x : E))) = w :=
  .rfl

/-- Let `S : Filling E 𝔰`, the data of the filling theorem, satisfy the standing hypotheses
`S.IsAdmissible`. For `r ≥ 0`, `d : ℕ`, and a tuple `w` over the infinite places, only finitely many
`l` in `S.levelMultiples d` make all coordinates of `l + w` have modulus at most `r`. -/
lemma finite_setOf_levelMultiples_add_le {d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (w : InfinitePlace E → ℂ) :
    {l : S.levelMultiples d | ∀ v : InfinitePlace E, ‖(l.val + w) v‖ ≤ r}.Finite := by
  have h_integer (l : S.levelMultiples d) :
      ∃ x : S.defectIdeal d, (fun v : InfinitePlace E ↦ Φ v (S.M * (x : E))) = l.val :=
    mem_levelMultiples.1 l.property
  choose x hx using h_integer
  let A : Set (S.levelMultiples d) := {l | ∀ v : InfinitePlace E, ‖(l.val + w) v‖ ≤ r}
  let c : ℕ := S.defectDenCard ^ d
  have hc_pos : 0 < c := pow_pos S.defectDenCard_pos d
  let f (l : S.levelMultiples d) (_ : Unit) : E := (S.defectDenCard : E) ^ d * (S.M * (x l : E))
  have h_bound : ∀ l ∈ A, ∀ i : Unit,
      IsIntegral ℤ (f l i) ∧ ∀ v : InfinitePlace E, ‖Φ v (f l i)‖ ≤ (c : ℝ) * (r + ‖w‖) := by
    refine fun l hl i ↦ ⟨?_, fun v ↦ ?_⟩
    · have h1 := (isIntegral_natCast (R := ℤ) S.M).mul
        (S.defectDenCard_pow_mul_defectIdeal_isIntegral (x l).2)
      simpa only [f, mul_left_comm] using h1
    · change ‖Φ v ((S.defectDenCard : E) ^ d * (S.M * (x l : E)))‖ ≤ (c : ℝ) * (r + ‖w‖)
      rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast,
        congrFun (hx l) v, ← add_sub_cancel_right (l.val v) (w v), show ((S.defectDenCard : ℝ) ^ d) = (c : ℝ) by simp [c]]
      exact mul_le_mul_of_nonneg_left (norm_sub_le_of_le (hl v) (norm_le_pi_norm w v))
        (Nat.cast_nonneg c)
  have h_inj : InjOn f A := by
    intro l _ l' _ h_eq
    have h_mul : (S.defectDenCard : E) ^ d * (S.M * (x l : E)) =
        (S.defectDenCard : E) ^ d * (S.M * (x l' : E)) := congrFun h_eq ()
    have h_cancel := mul_left_cancel₀ (pow_ne_zero d (Nat.cast_ne_zero.2 S.defectDenCard_pos.ne')) h_mul
    ext1
    rw [← hx l, ← hx l', h_cancel]
  have h_lt_top : (A.encard : ℝ≥0∞) < ⊤ :=
    (encard_le_of_isIntegral_norm_le f (by positivity) h_bound h_inj).trans_lt ofReal_lt_top
  exact encard_lt_top_iff.1 (mod_cast h_lt_top)

/-- Every CM field `E` has a nonzero algebraic integer `d` in `differentIdeal ℤ (𝓞 E)` whose
conjugates all satisfy `‖Φ v d‖ ≤ 2 * rootDiscr E ^ 2`, without assuming that the different ideal
is principal. -/
private lemma exists_ne_zero_mem_differentIdeal_norm_le :
    ∃ d : 𝓞 E, d ≠ 0 ∧ d ∈ differentIdeal ℤ (𝓞 E) ∧
      ∀ v : InfinitePlace E, ‖Φ v d.val‖ ≤ 2 * rootDiscr E ^ 2 := by
  have h_diff_ne : differentIdeal ℤ (𝓞 E) ≠ ⊥ := differentIdeal_ne_bot
  obtain ⟨ρ, hρ_ext, -, t, ⟨ht_int, -, hρ_t⟩, ht_val, -⟩ :=
    exists_reduction_and_idele_generator (I := differentIdeal ℤ (𝓞 E)) h_diff_ne
  -- The idele generator `t` of the different has finite module `|disc E|⁻¹ = rd ^ (-2 f)`.
  have hρ_surj : Function.Surjective ρ := fun q ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨algebraMap (𝓞 E) (Ô E) a, hρ_ext a⟩
  have hρ_ker : RingHom.ker ρ = Ideal.span {⟨t.val, ht_int⟩} := by
    ext x
    simp only [RingHom.mem_ker, hρ_t, Ideal.mem_span_singleton, dvd_def, Subtype.ext_iff]
    refine ⟨fun hx ↦ ⟨⟨t⁻¹.val * x.val, hx⟩, by simp [← mul_assoc]⟩, fun ⟨y, hy⟩ ↦ ?_⟩
    simp [hy, ← mul_assoc]
  have h_genIndex : genIndex t.val = (rootDiscr E ^ numInfPlaces E) ^ 2 := by
    rw [genIndex_eq_card isOpen_Ô isCompact_Ô ht_int (Units.isUnit t), ← hρ_ker,
      Nat.card_congr (RingHom.quotientKerEquivOfSurjective hρ_surj).toEquiv]
    change (Submodule.cardQuot (differentIdeal ℤ (𝓞 E)) : ℝ) = _
    rw [← Ideal.absNorm_apply, absNorm_differentIdeal E]
    simpa [Int.cast_abs] using abs_discr_eq_rootDiscr_pow (K := E)
  have h_finAbs : finIdeleAbs t = ((rootDiscr E ^ numInfPlaces E) ^ 2)⁻¹ := by
    rw [← inv_inv (finIdeleAbs t), ← genIndex_eq_inv_finIdeleAbs t, h_genIndex]
  have hrd_pos : 0 < rootDiscr E := rootDiscr_pos E
  have h_one_le_rd : 1 ≤ rootDiscr E := by
    have h1 : (1 : ℝ) ≤ (|NumberField.discr E| : ℝ) := by
      exact_mod_cast Int.one_le_abs (discr_ne_zero E)
    rw [abs_discr_eq_rootDiscr_pow] at h1
    have h_pow : 1 ≤ rootDiscr E ^ numInfPlaces E := by
      nlinarith [pow_nonneg hrd_pos.le (numInfPlaces E)]
    exact (one_le_pow_iff_of_nonneg hrd_pos.le (Fintype.card_ne_zero : numInfPlaces E ≠ 0)).1 h_pow
  -- Apply Minkowski's first theorem to the 1×1 adelic box `(2 * rd ^ 2)` at infinity and `t` finitely.
  let R : ℝ := 2 * rootDiscr E ^ 2
  have hR_pos : 0 < R := by positivity
  let rU : (𝔸 E)ˣ :=
    { val := (fun _ ↦ (R : ℂ), t.val)
      inv := (fun _ ↦ ((R : ℂ)⁻¹), t⁻¹.val)
      val_inv := Prod.ext (funext fun _ ↦ mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hR_pos.ne'))
        t.mul_inv
      inv_val := Prod.ext (funext fun _ ↦ inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hR_pos.ne'))
        t.inv_mul }
  let y : GL Unit (𝔸 E) := diagGL fun _ : Unit ↦ rU
  have h_det : ((2 / Real.pi * rootDiscr E) ^ numInfPlaces E) ^ Fintype.card Unit <
      ideleAbs y.det := by
    have hy_det : y.det = rU := Units.ext (by simp [y, diagGL])
    have h_idele : ideleAbs rU = (4 * rootDiscr E ^ 2) ^ numInfPlaces E := by
      have h_fin : ∏ᶠ w : FinPlace E, ‖t.val w‖ = ((rootDiscr E ^ numInfPlaces E) ^ 2)⁻¹ := by
        simpa [finIdeleAbs_apply] using h_finAbs
      rw [ideleAbs_apply, show (rU : 𝔸 E).1 = fun _ ↦ (R : ℂ) from rfl,
        show (rU : 𝔸 E).2 = t.val from rfl, h_fin]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos, Finset.prod_const,
        Finset.card_univ, R]
      have h_ne : rootDiscr E ^ numInfPlaces E ≠ 0 := pow_ne_zero _ hrd_pos.ne'
      have h_split : ((2 * rootDiscr E ^ 2) ^ 2) ^ numInfPlaces E =
          (4 * rootDiscr E ^ 2) ^ numInfPlaces E * (rootDiscr E ^ numInfPlaces E) ^ 2 := by
        rw [pow_right_comm (rootDiscr E) (numInfPlaces E) 2, ← mul_pow]
        congr 1; ring
      rw [h_split, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 h_ne), mul_one]
    rw [hy_det, h_idele, Fintype.card_unit, pow_one]
    have h2pi : 2 / Real.pi ≤ 2 := div_le_self (by norm_num) (by linarith [Real.two_le_pi])
    exact pow_lt_pow_left₀ (by nlinarith) (by positivity) (Fintype.card_ne_zero)
  obtain ⟨ξ, hξ_mem, hξ_ne⟩ := exists_ne_zero_inv_mulVec_mem y h_det
  have hx_ne : ξ () ≠ 0 := fun h ↦ hξ_ne (funext fun () ↦ h)
  have h_inv_mem := hξ_mem ()
  have h_inv_eq : (y⁻¹.val *ᵥ toAdele ∘ ξ) () = rU⁻¹.val * toAdele (ξ ()) := by
    simp [y, diagGL, mulVec_diagonal, ← map_inv]
  rw [h_inv_eq] at h_inv_mem
  have h_fin_mem : t⁻¹.val * algebraMap E (𝔸f E) (ξ ()) ∈ Ô E := h_inv_mem.2
  have hx_int : algebraMap E (𝔸f E) (ξ ()) ∈ Ô E := by
    have := mul_mem ht_int h_fin_mem
    rwa [← mul_assoc, t.mul_inv, one_mul] at this
  let d : 𝓞 E := ⟨ξ (), algebraMap_mem_Ô.1 hx_int⟩
  have hd_diff : d ∈ differentIdeal ℤ (𝓞 E) := by
    rw [← under_span_singleton_of_v_eq (t := ⟨t.val, ht_int⟩) h_diff_ne ht_val]
    change algebraMap (𝓞 E) (Ô E) d ∈ Ideal.span {⟨t.val, ht_int⟩}
    rw [← hρ_ker, RingHom.mem_ker, hρ_t]
    exact h_fin_mem
  refine ⟨d, fun h ↦ hx_ne (congrArg Subtype.val h), hd_diff, fun v ↦ ?_⟩
  have h_ball : ‖(R : ℂ)⁻¹ * Φ v d.val‖ < 1 := by
    have hv := mem_ball_zero_iff.1 h_inv_mem.1
    exact (norm_le_pi_norm _ v).trans_lt hv
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos,
    inv_mul_lt_iff₀ hR_pos, mul_one] at h_ball
  exact h_ball.le

variable (S) in
/-- Let `S : Filling E 𝔰`, the data of the filling theorem over `E`, satisfy the standing hypotheses
`S.IsAdmissible`. Then there is a family `D : ℕ → Set (InfinitePlace E → ℂ)` with
`S.IsResidueDomain D`: for each diagonal offset `d`, `D d` is a measurable set of representatives
modulo `M · 𝔟^d`, with `‖w v‖ ≤ b ^ 26 * |realM v| ^ d` when `1 ≤ d`. -/
lemma exists_isResidueDomain [S.IsAdmissible] :
    ∃ D : ℕ → Set (InfinitePlace E → ℂ), S.IsResidueDomain D := by
  have hb : 1000 ≤ S.b := S.thousand_le_b
  obtain ⟨d₀, hd₀_ne, hd₀_diff, hd₀_norm⟩ := exists_ne_zero_mem_differentIdeal_norm_le (E := E)
  have hd₀_le_b (v : InfinitePlace E) : ‖Φ v d₀.val‖ ≤ S.b := by
    have h_rd : 0 < rootDiscr E := rootDiscr_pos E
    have h_one_le_rd : 1 ≤ rootDiscr E := by
      have h1' : (1 : ℝ) ≤ (|NumberField.discr E| : ℝ) := by
        exact_mod_cast Int.one_le_abs (discr_ne_zero E)
      rw [abs_discr_eq_rootDiscr_pow] at h1'
      have h_pow : 1 ≤ rootDiscr E ^ numInfPlaces E := by
        nlinarith [pow_nonneg h_rd.le (numInfPlaces E)]
      exact (one_le_pow_iff_of_nonneg h_rd.le (Fintype.card_ne_zero : numInfPlaces E ≠ 0)).1 h_pow
    have h_k : (1 : ℝ) ≤ 𝔰.k := by
      have : 1000 * (2 * 𝔰.ϱ + 2) ≤ 𝔰.k := S.thousand_mul_le_k
      exact_mod_cast (by omega : 1 ≤ 𝔰.k)
    have h_f : (1 : ℝ) ≤ numInfPlaces E := by
      exact_mod_cast (Fintype.card_pos : 0 < numInfPlaces E)
    have h_fk : (1 : ℝ) ≤ (numInfPlaces E : ℝ) * 𝔰.k := one_le_mul_of_one_le_of_one_le h_f h_k
    have h_base : 2 * rootDiscr E ≤ 200 * (numInfPlaces E * 𝔰.k) * rootDiscr E := by nlinarith
    have h_sq : 2 * rootDiscr E ^ 2 ≤ (200 * (numInfPlaces E * 𝔰.k) * rootDiscr E) ^ 2 := by
      nlinarith
    have h_one_le : 1 ≤ 200 * (numInfPlaces E * 𝔰.k) * rootDiscr E := by nlinarith
    exact (hd₀_norm v).trans <| h_sq.trans <|
      (pow_le_pow_right₀ h_one_le (by norm_num : 2 ≤ 1000)).trans S.mul_rootDiscr_pow_le
  have h_diff_mem : (S.diffIdele : 𝔸f E) ∈ Ô E := by
    refine mem_Ô.2 fun w ↦ ?_
    rw [S.v_diffIdele w]
    exact WithZero.exp_le_exp.2 (by omega)
  have h_deltaE_pow_mem (d : ℕ) : (S.deltaE.val ^ d : E) ∈ S.defectIdeal d := by
    change ((S.defectIdele ^ d)⁻¹ : (𝔸f E)ˣ).val * algebraMap E (𝔸f E) (S.deltaE.val ^ d) ∈ Ô E
    have h_alg : algebraMap E (𝔸f E) (S.deltaE.val ^ d) = (S.deltaEUnit ^ d).val := by
      rw [map_pow, Units.val_pow_eq_pow_val]; rfl
    rw [h_alg, ← Units.val_mul]
    have h_eq : (S.defectIdele ^ d)⁻¹ * S.deltaEUnit ^ d = S.diffIdele ^ d := by
      rw [← inv_pow, ← mul_pow, show S.defectIdele⁻¹ * S.deltaEUnit = S.diffIdele by
        simp [defectIdele, SkewDefectDatum.defectIdele, mul_comm]]
    rw [h_eq, Units.val_pow_eq_pow_val]
    exact pow_mem h_diff_mem d
  have h_each (d : ℕ) :
      ∃ Dd : Set (InfinitePlace E → ℂ),
        MeasurableSet Dd ∧
        (1 ≤ d → ∀ w ∈ Dd, ∀ v : InfinitePlace E, ‖w v‖ ≤ S.b ^ 26 * |S.realM v| ^ d) ∧
        ∀ w : InfinitePlace E → ℂ, ∃! l : S.levelMultiples d, l.val + w ∈ Dd := by
    have : Countable (S.defectIdeal d) := Subtype.val_injective.countable
    have : Countable (S.levelMultiples d) := (countable_range _).to_subtype
    let B : Set (InfinitePlace E → ℂ) :=
      {w : InfinitePlace E → ℂ | ∀ v : InfinitePlace E, ‖w v‖ ≤ S.b ^ 26 * |S.realM v| ^ d}
    have h_nonempty (w : InfinitePlace E → ℂ) : ∃ l : S.levelMultiples d, l.val + w ∈ B := by
      have hM_ne : (S.M : ℂ) ≠ 0 := by simp [Nat.Prime.ne_zero]
      have hδ_ne (v : InfinitePlace E) : Φ v (S.deltaE.val ^ d) ≠ 0 := by
        rw [map_pow]
        exact pow_ne_zero d (map_ne_zero_iff _ (Φ v).injective |>.2 S.deltaE_ne_zero)
      obtain ⟨q, hq_int, hq_near⟩ : ∃ q : E, 0 - algebraMap E (𝔸f E) q ∈ Ô E ∧
          ∀ v : InfinitePlace E,
            ‖-w v / (S.M * Φ v (S.deltaE.val ^ d)) - Φ v q‖ ≤
              numInfPlaces E * ‖Φ v d₀.val‖ :=
        exists_principal_near_of_mem_differentIdeal hd₀_ne hd₀_diff
          (fun v ↦ -w v / (S.M * Φ v (S.deltaE.val ^ d))) 0
      rw [zero_sub, neg_mem_iff] at hq_int
      have hx_mem : S.deltaE.val ^ d * q ∈ S.defectIdeal d := by
        change ((S.defectIdele ^ d)⁻¹ : (𝔸f E)ˣ).val *
            algebraMap E (𝔸f E) (S.deltaE.val ^ d * q) ∈ Ô E
        rw [map_mul, ← mul_assoc]
        exact mul_mem (h_deltaE_pow_mem d) hq_int
      let l : S.levelMultiples d :=
        ⟨fun v ↦ Φ v (S.M * (S.deltaE.val ^ d * q)), mem_levelMultiples.2 ⟨⟨_, hx_mem⟩, rfl⟩⟩
      refine ⟨l, fun v ↦ ?_⟩
      have h_places : 2 * (numInfPlaces E : ℝ) ≤ S.b := by linarith [S.numInfPlaces_le_div]
      have h_norm_eq :
          ‖Φ v (S.M * (S.deltaE.val ^ d * q)) + w v‖ =
            (S.M : ℝ) * ‖Φ v S.deltaE.val‖ ^ d *
              ‖-w v / (S.M * Φ v (S.deltaE.val ^ d)) - Φ v q‖ := by
        have h_c : (S.M : ℂ) * Φ v (S.deltaE.val ^ d) ≠ 0 := mul_ne_zero hM_ne (hδ_ne v)
        calc ‖Φ v (S.M * (S.deltaE.val ^ d * q)) + w v‖
            = ‖(S.M : ℂ) * Φ v (S.deltaE.val ^ d) *
                (-(-w v / (S.M * Φ v (S.deltaE.val ^ d)) - Φ v q))‖ := by
              congr 1
              rw [map_mul, map_mul, map_natCast]
              field_simp [h_c]
              ring
          _ = (S.M : ℝ) * ‖Φ v S.deltaE.val‖ ^ d *
                ‖-w v / (S.M * Φ v (S.deltaE.val ^ d)) - Φ v q‖ := by
              rw [norm_mul, norm_mul, norm_neg, RCLike.norm_natCast, map_pow, norm_pow]
      have h_scale_le : (S.M : ℝ) * ‖Φ v S.deltaE.val‖ ^ d ≤ S.b ^ 23 * |S.realM v| ^ d := by
        cases d with
        | zero =>
          simp only [pow_zero, mul_one]
          exact S.M_le_b_pow
        | succ d' =>
          have hM_ge_2pi : 2 * Real.pi ≤ (S.M : ℝ) := by
            have hM19 : S.b ^ 19 ≤ (S.M : ℝ) := S.le_M
            have h1000 : (1000 : ℝ) ≤ S.b ^ 19 :=
              hb.trans (le_self_pow₀ (by linarith) (by omega))
            linarith [Real.pi_lt_four]
          have hM_pos : (0 : ℝ) < S.M := by linarith [Real.pi_pos]
          have h_rel : ‖Φ v S.deltaE.val‖ = |S.realM v| * (2 * Real.pi) / S.M := by
            rw [S.abs_realM_eq v]
            field_simp [hM_pos.ne']
          rw [h_rel, div_pow, mul_pow]
          have h_div_le : (2 * Real.pi) ^ (d' + 1) / (S.M : ℝ) ^ d' ≤ 2 * Real.pi := by
            rw [pow_succ', mul_div_assoc, ← div_pow]
            have h_le1 : (2 * Real.pi / (S.M : ℝ)) ^ d' ≤ 1 :=
              pow_le_one₀ (by positivity [Real.pi_pos]) ((div_le_one hM_pos).2 hM_ge_2pi)
            nlinarith [Real.pi_pos]
          have h_eq :
              (S.M : ℝ) * (|S.realM v| ^ (d' + 1) * (2 * Real.pi) ^ (d' + 1) / (S.M : ℝ) ^ (d' + 1)) =
                ((2 * Real.pi) ^ (d' + 1) / (S.M : ℝ) ^ d') * |S.realM v| ^ (d' + 1) := by
            rw [pow_succ' (S.M : ℝ) d']
            field_simp [hM_pos.ne']
          rw [h_eq]
          have h_2pi_le : 2 * Real.pi ≤ S.b ^ 23 := by
            have h1000 : (1000 : ℝ) ≤ S.b ^ 23 :=
              hb.trans (le_self_pow₀ (by linarith) (by omega))
            linarith [Real.pi_lt_four]
          exact mul_le_mul_of_nonneg_right (h_div_le.trans h_2pi_le) (by positivity)
      calc ‖Φ v (S.M * (S.deltaE.val ^ d * q)) + w v‖
          = (S.M : ℝ) * ‖Φ v S.deltaE.val‖ ^ d *
              ‖-w v / (S.M * Φ v (S.deltaE.val ^ d)) - Φ v q‖ := h_norm_eq
        _ ≤ (S.b ^ 23 * |S.realM v| ^ d) * (S.b ^ 2 * S.b) := by
            gcongr
            have h_f_le : (numInfPlaces E : ℝ) ≤ S.b ^ 2 := by
              nlinarith [hb, Nat.cast_nonneg (α := ℝ) (numInfPlaces E)]
            exact (hq_near v).trans (mul_le_mul h_f_le (hd₀_le_b v) (norm_nonneg _) (by positivity))
        _ = S.b ^ 26 * |S.realM v| ^ d := by ring
    have h_finite (w : InfinitePlace E → ℂ) : {l : S.levelMultiples d | l.val + w ∈ B}.Finite := by
      let R : ℝ := S.b ^ 26 * (S.b ^ 23) ^ d
      refine (S.finite_setOf_levelMultiples_add_le (d := d) (r := R) (by positivity) w).subset ?_
      intro l hl v
      refine (hl v).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact pow_le_pow_left₀ (abs_nonneg _) (S.abs_realM_le v) d
    have hB : MeasurableSet B := by measurability
    obtain ⟨Dd, hDB, hDd_meas, hDd⟩ : ∃ Dd ⊆ B, MeasurableSet Dd ∧
        ∀ w : InfinitePlace E → ℂ, ∃! l : S.levelMultiples d, l.val + w ∈ Dd :=
      exists_measurableSet_existsUnique_add_mem (S.levelMultiples d) hB h_nonempty h_finite
    exact ⟨Dd, hDd_meas, fun _ w hw v ↦ hDB hw v, hDd⟩
  choose D hD_meas hD_norm hD_uniq using h_each
  exact ⟨D, { measurableSet := hD_meas, norm_le := fun d hd w v hw ↦ hD_norm d hd w hw v,
              existsUnique_add_mem := hD_uniq }⟩

/-- For any set `D` of tuples over the infinite places, let `S.reducedPoints D` be the set of points
whose matrix has all its entries above the diagonal in `D`. This set is left invariant by the fixer
`besselFixer` of the frame, the elements fixing each frame vector: if every `s v` lies in
`besselFixer`, then `s * y` is in `S.reducedPoints D` if and only if `y` is. -/
lemma mul_mem_reducedPoints_iff {s y : InfinitePlace E → 𝔰.G₁}
    (hs : ∀ v : InfinitePlace E, s v ∈ besselFixer) :
    s * y ∈ S.reducedPoints D ↔ y ∈ S.reducedPoints D := by
  have h_triangle : S.ratTriangle (s * y) = S.ratTriangle y := by
    funext a b v
    simp only [ratTriangle, gramSchmidtMatrix, orthoFrame, Pi.mul_apply,
      frameVector_mul_of_mem_besselFixer (hs v)]
  simp only [reducedPoints, mem_ofPred_eq, h_triangle]

variable (S) in
/-- The boxed points: the archimedean points `y` that are reduced for a chosen set satisfying
`New.Filling.IsResidueDomain` (one exists for admissible data) and lie in the cut at every infinite
place `v`, that is, `besselLength (y v) ≤ S.b ^ (6 * 𝔰.n + 2)`. -/
def boxedPoints : Set (InfinitePlace E → 𝔰.G₁) :=
  {y ∈ S.reducedPoints (Classical.epsilon S.IsResidueDomain) |
    ∀ v : InfinitePlace E, InCut (y v) S.b}

/-- A boxed point `y` lies in the cut at every infinite place `v`, that is,
`besselLength (y v) ≤ S.b ^ (6 * 𝔰.n + 2)`. -/
lemma inCut_of_mem_boxedPoints {y : InfinitePlace E → 𝔰.G₁} (hy : y ∈ S.boxedPoints)
    (v : InfinitePlace E) : InCut (y v) S.b :=
  hy.2 v

/-- If `S.reducedIndicator`, the indicator of the reduced points for the chosen set of
representatives, is nonzero at `y` and `y` lies in the cut at every infinite place
(`besselLength (y v) ≤ S.b ^ (6 * 𝔰.n + 2)`), then `y` is boxed. -/
lemma mem_boxedPoints_of_reducedIndicator_ne_zero {y : InfinitePlace E → 𝔰.G₁}
    (hy : S.reducedIndicator y ≠ 0) (h_cut : ∀ v : InfinitePlace E, InCut (y v) S.b) :
    y ∈ S.boxedPoints :=
  ⟨mem_of_indicator_ne_zero hy, h_cut⟩

/-- The group `New.Shape.Form.besselU0` consists of the elements of the Bessel unipotent group
`besselU` that fix each frame vector. If every component of `u` lies in `besselU0`, then `u * y` is
boxed if and only if `y` is. -/
lemma mul_mem_boxedPoints_iff {y u : InfinitePlace E → 𝔰.G₁}
    (hu : ∀ v : InfinitePlace E, u v ∈ besselU0) :
    u * y ∈ S.boxedPoints ↔ y ∈ S.boxedPoints := by
  have h_besselLength (v : InfinitePlace E) : besselLength (u v * y v) = besselLength (y v) := by
    obtain ⟨hu_unipotent, -⟩ := Subgroup.mem_inf.1 (hu v)
    exact besselLength_besselS_mul (mem_partialUnitriangularGroup_of_mem_besselU hu_unipotent)
  simp [boxedPoints, mul_mem_reducedPoints_iff fun v ↦ mem_besselFixer_of_mem_besselU0 (hu v),
    h_besselLength]

/-- On and below the diagonal, at every infinite place, the matrix `S.ratTriangle y` (the triangular
matrix of the frame at `y`, read in the rational frame) agrees with the identity matrix. -/
lemma ratTriangle_eq_one_apply_of_le (y : InfinitePlace E → 𝔰.G₁) {row col : Fin (𝔰.ϱ + 1)}
    (h_col_le_row : col ≤ row) (v : InfinitePlace E) :
    S.ratTriangle y row col v = (1 : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) ℂ) row col := by
  rw [ratTriangle, gramSchmidtMatrix, RealPlace.unitriangularMatrix, of_apply,
    dite_eq_right h_col_le_row.not_gt, Matrix.one_apply]
  split_ifs with h_diagonal
  · rw [h_diagonal, div_self (S.basisScale_ne_zero v _), mul_one]
  · rw [zero_mul]

/-- If `D` is a set of representatives modulo `S.M 𝓞_E` as in `New.Filling.IsResidueDomain`, in
particular measurable, then the set of points whose triangular matrix has its entries above the
diagonal in `D` is measurable. -/
lemma IsResidueDomain.measurableSet_reducedPoints (hD : S.IsResidueDomain D) :
    MeasurableSet (S.reducedPoints D) := by
  have h_entry (a b : Fin (𝔰.ϱ + 1)) :
      Measurable fun y : InfinitePlace E → 𝔰.G₁ ↦ S.ratTriangle y a b :=
    measurable_pi_iff.2 fun v ↦
      ((measurable_gramSchmidtMatrix a b).comp (measurable_pi_apply v)).mul_const _
  simp only [reducedPoints, ofPred_forall]
  exact .iInter fun a ↦ .iInter fun b ↦ .iInter fun _ ↦ h_entry a b (hD.measurableSet (b.val - a.val))

/-- At an infinite place `v` the scale `S.basisScale v` of the normalised basis is
`κ_v ^ (ϱ - a) / √N` at the `a`-th frame vector `𝔰.besselFrame a`. For `a ≤ b`, the ratio
`basisScale v b / basisScale v a` has modulus `|realM v| ^ (-(b - a))`. -/
lemma norm_basisScale_div_eq (v : InfinitePlace E) {a b : Fin (𝔰.ϱ + 1)} (hab : a ≤ b) :
    ‖S.basisScale v (𝔰.besselFrame b) / S.basisScale v (𝔰.besselFrame a)‖ =
      (|S.realM v| ^ (b.val - a.val))⁻¹ := by
  have h_add : 𝔰.ϱ - b.val + (b.val - a.val) = 𝔰.ϱ - a.val := by omega
  have h_ne : |S.realM v| ≠ 0 := abs_ne_zero.2 (S.realM_ne_zero v)
  have hN : (√(S.N : ℝ) : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (mod_cast S.N_prime.pos)
  simp only [basisScale_besselFrame, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← h_add, pow_add]
  field_simp [h_ne, hN]

/-- For admissible `S` one has `1 ≤ |κ_v|`, so for `a ≤ b` the scale at `b` divided by the scale at
`a` has modulus at most one. -/
lemma norm_basisScale_div_le_one [S.IsAdmissible] (v : InfinitePlace E) {a b : Fin (𝔰.ϱ + 1)}
    (hab : a ≤ b) :
    ‖S.basisScale v (𝔰.besselFrame b) / S.basisScale v (𝔰.besselFrame a)‖ ≤ 1 := by
  rw [S.norm_basisScale_div_eq v hab]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (IsAdmissible.one_le_abs_realM v))

/-- Let `S` be admissible and `D` satisfy `S.IsResidueDomain D`. If `y` is reduced for `D`, then
all entries of `gramSchmidtMatrix (y v)` have modulus at most `S.b ^ 26`. -/
lemma IsResidueDomain.norm_gramSchmidtMatrix_le (hD : S.IsResidueDomain D)
    {y : InfinitePlace E → 𝔰.G₁} (hy : y ∈ S.reducedPoints D) (v : InfinitePlace E)
    (a b : Fin (𝔰.ϱ + 1)) : ‖gramSchmidtMatrix (y v) a b‖ ≤ S.b ^ 26 := by
  have h_scale : gramSchmidtMatrix (y v) a b = S.ratTriangle y a b v *
      (S.basisScale v (𝔰.besselFrame b) / S.basisScale v (𝔰.besselFrame a)) := by
    rw [ratTriangle, mul_assoc, div_mul_div_cancel₀ (S.basisScale_ne_zero v _),
      div_self (S.basisScale_ne_zero v _), mul_one]
  rw [h_scale]
  obtain hab | rfl | hba : a < b ∨ a = b ∨ b < a := lt_trichotomy a b
  · have h_pos : 1 ≤ b.val - a.val := by omega
    have h_ne : |S.realM v| ^ (b.val - a.val) ≠ 0 := pow_ne_zero _ (abs_ne_zero.2 (S.realM_ne_zero v))
    rw [norm_mul, S.norm_basisScale_div_eq v hab.le]
    calc ‖S.ratTriangle y a b v‖ * (|S.realM v| ^ (b.val - a.val))⁻¹
        ≤ (S.b ^ 26 * |S.realM v| ^ (b.val - a.val)) * (|S.realM v| ^ (b.val - a.val))⁻¹ :=
          mul_le_mul_of_nonneg_right (hD.norm_le (b.val - a.val) h_pos _ v (hy a b hab)) (by positivity)
      _ = S.b ^ 26 := mul_inv_cancel_right₀ h_ne _
  · simp [ratTriangle_eq_one_apply_of_le y le_rfl, one_le_pow₀ S.one_le_b]
  · simp [ratTriangle_eq_one_apply_of_le y hba.le, hba.ne',
    pow_nonneg (zero_le_one.trans S.one_le_b)]

/-- Let `S` be admissible, let `D` be a measurable set of representatives modulo `S.M 𝓞_E`, the
points of `D` having modulus at most `S.b ^ 26` at every place, and let `y` be reduced for `D`: the
entries of the triangular matrix `S.ratTriangle y` above the diagonal lie in `D`. Then at every
infinite place `v` the point `y v` is in the `frameBox` of radius
`S.b ^ 27 * besselLength (y v)`. -/
lemma IsResidueDomain.mem_frameBox (hD : S.IsResidueDomain D)
    {y : InfinitePlace E → 𝔰.G₁} (hy : y ∈ S.reducedPoints D) (v : InfinitePlace E) :
    y v ∈ frameBox (S.b ^ 27 * besselLength (y v)) := by
  -- A frame vector is a sum of `ϱ + 1 ≤ b` orthogonal vectors, each no longer than the Bessel
  -- length, with coefficients of modulus at most `b ^ 26`.
  intro (l : Fin (𝔰.ϱ + 1))
  show ‖frameVector (y v) l‖ ≤ S.b ^ 27 * besselLength (y v)
  have hb_pos : 0 < S.b := zero_lt_one.trans_le S.one_le_b
  have h_besselLength_nonneg : 0 ≤ besselLength (y v) := besselLength_nonneg (y v)
  have h_term (a : Fin (𝔰.ϱ + 1)) :
      ‖gramSchmidtMatrix (y v) a l • orthoFrame (y v) a‖ ≤ S.b ^ 26 * besselLength (y v) := by
    have h_ortho : ‖orthoFrame (y v) a‖ ≤ besselLength (y v) :=
      (norm_orthoFrame_mem_Icc (y v) a le_rfl).right
    grw [norm_smul, hD.norm_gramSchmidtMatrix_le hy, h_ortho]
  calc ‖frameVector (y v) l‖
    _ = ‖∑ a : Fin (𝔰.ϱ + 1), gramSchmidtMatrix (y v) a l • orthoFrame (y v) a‖ := by
      rw [← frameVector_eq_sum_orthoFrame]
    _ ≤ ∑ _ : Fin (𝔰.ϱ + 1), S.b ^ 26 * besselLength (y v) :=
      norm_sum_le_of_le _ fun a _ ↦ h_term a
    _ = ↑(𝔰.ϱ + 1) * (S.b ^ 26 * besselLength (y v)) := by simp
    _ ≤ S.b * (S.b ^ 26 * besselLength (y v)) := by grw [S.succ_le_b]
    _ = S.b ^ 27 * besselLength (y v) := by ring

/-- Let `S` be admissible, that is, satisfy the standing hypotheses `New.Filling.IsAdmissible`,
`n = 𝔰.n`, and let `y` be boxed: the entries above the diagonal of `S.ratTriangle y` lie in the set
of representatives modulo `S.M 𝓞_E` chosen in `S.boxedPoints`, and
`besselLength (y v) ≤ S.b ^ (6 n + 2)` at every infinite place `v`, where `besselLength g` is the
infimum of `‖s * g‖ + 1` over `s` in the Bessel subgroup `besselS` of `𝔰.G₁`. Then `y v` lies in the
`frameBox` of radius `S.frameBoxRadius = S.b ^ (37 n)`. -/
lemma mem_frameBox_of_mem_boxedPoints [S.IsAdmissible] {y : InfinitePlace E → 𝔰.G₁}
    (hy : y ∈ S.boxedPoints) (v : InfinitePlace E) : y v ∈ frameBox S.frameBoxRadius := by
  have hy_reduced : y ∈ S.reducedPoints (Classical.epsilon S.IsResidueDomain) := hy.left
  have hy_cut : besselLength (y v) ≤ S.b ^ (6 * 𝔰.n + 2) := inCut_of_mem_boxedPoints hy v
  intro (a : Fin (𝔰.ϱ + 1))
  show ‖frameVector (y v) a‖ ≤ S.frameBoxRadius
  have hb : 1 ≤ S.b := S.one_le_b
  have hD : S.IsResidueDomain (Classical.epsilon S.IsResidueDomain) :=
    Classical.epsilon_spec S.exists_isResidueDomain
  -- The norm is at most `b ^ 27 * b ^ (6 n + 2) ≤ b ^ (37 n)`.
  grw [hD.mem_frameBox hy_reduced v a, hy_cut, frameBoxRadius, ← pow_add]
  exact pow_le_pow_right₀ hb (by lia)

/-- For admissible data the set of boxed points is measurable. -/
lemma measurableSet_boxedPoints [S.IsAdmissible] : MeasurableSet S.boxedPoints := by
  have hD : S.IsResidueDomain (Classical.epsilon S.IsResidueDomain) :=
    Classical.epsilon_spec S.exists_isResidueDomain
  change MeasurableSet (S.reducedPoints (Classical.epsilon S.IsResidueDomain) ∩
    {y : InfinitePlace E → 𝔰.G₁ | ∀ v, besselLength (y v) ≤ S.b ^ (6 * 𝔰.n + 2)})
  refine hD.measurableSet_reducedPoints.inter ?_
  measurability

end New.Filling
