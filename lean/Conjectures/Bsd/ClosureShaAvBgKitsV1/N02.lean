import Conjectures.Bsd.ClosureShaAvBgKitsV1.N01

/-!
Noether normalization and Hilbert bounds (part 2/4) for Conjectures.Bsd.ShaAvNnV1.
-/
noncomputable section
namespace Conjectures.Bsd.ShaAvNnV1

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvSmoothV1

/-! ### OAI.NumberTheory.ShaAV.NN.Packet -/

/-!
# Weighted jet packets

Given a distinguished variable of weight 1 (with all other variables of
weight `e`), we give a criterion to interpolate all jets through weighted
degree `n*e` in the space of degree `n + O(1)`.

Only two inputs besides an explicit lower bound on the slack:
* a recursion for the coordinate span;
* a lower bound on the dimension in a single degree upon restriction
  to the distinguished axis.
-/

section

namespace SAV.NN

open MvPowerSeries Module

variable {σ K ι : Type*}

/-- Packet indices through weighted degree `r`. -/
abbrev Index (w : σ → ℕ) (r : ℕ) := {α : σ →₀ ℕ // Finsupp.weight w α ≤ r}

/-- Map extracting a packet. -/
def packet [CommRing K] (w : σ → ℕ) (r : ℕ) :
    MvPowerSeries σ K →ₗ[K] (Index w r → K) :=
  LinearMap.pi fun α => coeff α.val

private def key (z : σ) (α : σ →₀ ℕ) :=
  toLex ((α.erase z).degree, α z)

private theorem weight_split {z : σ} {e : ℕ} {w : σ → ℕ} (hz : w z = 1)
    (hw : ∀ i, i ≠ z → w i = e) (α : σ →₀ ℕ) :
    Finsupp.weight w α = (α.erase z).degree * e + α z := by
  conv_lhs => rw [← α.erase_add_single z]
  rw [map_add, Finsupp.weight_single, hz, smul_eq_mul, mul_one]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.degree_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  beta_reduce
  rw [smul_eq_mul, hw i]
  rintro rfl
  simp at hi

private theorem erase_eq {z : σ} {α β : σ →₀ ℕ} (hle : α.erase z ≤ β)
    (hk : key z β ≤ key z α) :
    β.erase z = α.erase z := by
  obtain ⟨γ, rfl⟩ := exists_add_of_le hle
  simp only [key, Finsupp.erase_add, Finsupp.erase_idem, map_add, Prod.Lex.toLex_le_toLex] at hk
  have h0 : γ.erase z = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
  rw [Finsupp.erase_add, Finsupp.erase_idem, h0, add_zero]

variable [Finite σ] [Field K]

private theorem coeff_lead (z : σ) (α : σ →₀ ℕ) (f : MvPowerSeries σ K) :
    coeff α (monomial (α.erase z) 1 * f) = PowerSeries.coeff (α z) (axis z f) := by
  rw [coeff_axis, coeff_monomial_mul]
  have ha := α.erase_add_single z
  rw [if_pos, one_mul]
  · rw [tsub_eq_of_eq_add (α.single_add_erase z).symm]
  · exact le_self_add.trans ha.le

private theorem coeff_before {z : σ} {α β : σ →₀ ℕ} {f : MvPowerSeries σ K}
    (ho : PowerSeries.order (axis z f) = ↑(α z)) (hne : β ≠ α)
    (hk : key z β ≤ key z α) :
    coeff β (monomial (α.erase z) 1 * f) = 0 := by
  by_cases h : α.erase z ≤ β
  · have he := erase_eq h hk
    rw [← he, coeff_lead]
    apply (PowerSeries.order_eq_nat.mp ho).2
    have : β z ≤ α z := by simpa [key, he, Prod.Lex.toLex_le_toLex] using hk
    refine lt_of_le_of_ne this fun hz => hne ?_
    exact (β.erase_add_single z).symm.trans (by rw [he, hz, α.erase_add_single z])
  · rw [coeff_monomial_mul, if_neg h]

private theorem map_axes_axis (z : σ) :
    (axes σ K).map (axis z).toLinearMap = axes Unit K := by
  apply le_antisymm
  · rw [axes, map_space, space_le]
    rintro (_ | i)
    · change axis z 1 ∈ _
      rw [map_one]
      exact one_mem_axes
    · change line _ (X i) ∈ _
      rw [line_X]
      exact Submodule.smul_mem _ _ (X_mem_axes ())
  · apply axes_le
    · exact ⟨1, one_mem_axes, map_one (axis z)⟩
    · rintro ⟨⟩
      refine ⟨X z, X_mem_axes z, ?_⟩
      change line (axisDir z) (X z) = PowerSeries.X
      rw [line_X, axisDir, if_pos rfl, one_smul]

/-- Finite-degree certificate for simultaneous packet surjectivity
(uses identities of full formal series). -/
def Certified (δ : ι → MvPowerSeries σ K) (w : σ → ℕ) (e s : ℕ) : Prop :=
  0 < e ∧ ∃ c : ℕ, Rec (axes σ K) (space δ) c ∧
    Nat.card (Fin c → ι) * (c + 1) ≤ s ∧
    (IsEmpty σ ∨ ∃ (z : σ) (N : ℕ), w z = 1 ∧ (∀ i, i ≠ z → w i = e) ∧
      e * N + 1 < finrank K ↥(space (axis z ∘ δ) ^ N) + N)

namespace Certified

variable {δ : ι → MvPowerSeries σ K} {w : σ → ℕ} {e s : ℕ}

theorem finite_index (h : Certified δ w e s) (n : ℕ) : Finite (Index w n) := by
  have hw (i : σ) : w i ≠ 0 := by
    rcases h with ⟨he, c, _, _, h0 | ⟨z, _, hz, hw, _⟩⟩
    · exact isEmptyElim i
    · rcases eq_or_ne i z with rfl | hne
      · rw [hz]
        exact one_ne_zero
      · rw [hw i hne]
        exact he.ne'
  exact (Finsupp.finite_of_nat_weight_le w hw n).to_subtype

variable [Finite ι]

theorem packet_surjective (h : Certified δ w e s) (n : ℕ) :
    Function.Surjective ((packet w (n * e)).domRestrict (space δ ^ (n + s))) := by
  haveI := h.finite_index (n * e)
  rcases h with ⟨he, c, r, hs, hempty | ⟨z, N, hz, hw, hwit⟩⟩
  · apply surjective_of_triangular _ (fun _ => (0 : ℕ))
    rintro ⟨α, hα⟩
    have hone : 1 ∈ space δ ^ (n + s) := by
      simpa using (space δ).pow_mem_pow r.one_mem (n + s)
    refine ⟨⟨1, hone⟩, ?_, fun _ hne => (hne (Subsingleton.elim _ _)).elim⟩
    change coeff α (1 : MvPowerSeries σ K) ≠ 0
    rw [Subsingleton.elim α 0]
    simp
  apply surjective_of_triangular _ (fun α => key z α.val)
  rintro ⟨α, hα⟩
  rw [weight_split hz hw] at hα
  let t := (α.erase z).degree
  have ht : t ≤ n := Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans hα) he
  have hm : α z ≤ (n - t) * e := by
    rw [Nat.sub_mul]
    dsimp only [t]
    omega
  have hs' : finrank K ↥(space (axis z ∘ δ) ^ c) * (c + 1) ≤ s := by
    letI := Fintype.ofFinite (Fin c → ι)
    apply le_trans (Nat.mul_le_mul_right _ _) hs
    rw [space_pow_words, Nat.card_eq_fintype_card]
    exact finrank_range_le_card _

  obtain ⟨g, hg, ho⟩ := fill_gap (r.map (axis z) (map_axes_axis z)) hwit hs' hm
  rw [← map_space, ← Submodule.map_pow] at hg
  obtain ⟨f, hf, rfl⟩ := hg
  refine ⟨⟨monomial (α.erase z) 1 * f, ?_⟩, ?_, ?_⟩
  · rw [show n + s = t + (n - t + s) by omega, pow_add]
    exact Submodule.mul_mem_mul
      (pow_le_pow_left' r.le t (monomial_mem_axes_pow le_rfl _)) hf
  · change coeff α (monomial _ 1 * f) ≠ 0
    rw [coeff_lead]
    exact (PowerSeries.order_eq_nat.mp ho).1
  · rintro ⟨β, hβ⟩ hne hkey
    exact coeff_before (α := α) ho (fun heq => hne (Subtype.ext heq)) hkey

end Certified

end SAV.NN
end

/-! ### OAI.NumberTheory.ShaAV.Polar.Minor -/

/-!
# Square minors for infinite row sets

The matrix still has finitely many columns. Related finite-index rank
lemma: `BSD.C04.Minor.exists_minor`.
-/

namespace SAV.Polar

open Module Matrix

variable {K V ι σ : Type*} [Field K]

/-- Extract an independent family of the given size. -/
lemma select_independent [AddCommGroup V] [Module K V] [Fintype ι]
    {u : σ → V} {W : Submodule K V} [Module.Finite K W]
    (hu : Submodule.span K (Set.range u) = W)
    (hd : finrank K W = Fintype.card ι) :
    ∃ c : ι → σ, LinearIndependent K (u ∘ c) := by
  obtain ⟨s, hsu, hs, hli⟩ := exists_linearIndependent K (Set.range u)
  have hs' : Submodule.span K (Set.range (Subtype.val : s → V)) = W := by
    rwa [Subtype.range_val, hs]
  haveI : Module.Finite K (Submodule.span K (Set.range (Subtype.val : s → V))) :=
    hs'.symm ▸ ‹_›
  haveI := (Basis.span hli).linearIndependent.finite
  letI := Fintype.ofFinite s
  let e : ι ≃ s := Fintype.equivOfCardEq (by rw [← hd, ← hs', finrank_span_eq_card hli])
  choose c hc using fun i => hsu (e i).property
  have h : u ∘ c = Subtype.val ∘ e := funext hc
  exact ⟨c, h.symm ▸ hli.comp _ e.injective⟩

variable [Fintype ι] [DecidableEq ι]

/-- Injectivity is detected by a nonzero square minor. -/
theorem minor_test (M : Matrix σ ι K) :
    (∀ v, M *ᵥ v = 0 → v = 0) ↔ ∃ r : ι → σ, (M.submatrix r id).det ≠ 0 := by
  constructor
  · intro h
    let rows (i : σ) : (ι → K) →ₗ[K] K := (LinearMap.proj i).comp M.mulVecLin
    have sp : Submodule.span K (Set.range rows) = ⊤ := by
      refine Submodule.span_eq_top_of_ne_zero ?_
      intro v hv
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (mt (h v) hv)
      exact ⟨rows i, ⟨i, rfl⟩, hi⟩
    have hd : finrank K ((ι → K) →ₗ[K] K) = Fintype.card ι :=
      Subspace.dual_finrank_eq.trans (finrank_fintype_fun_eq_card ..)
    obtain ⟨r, hr⟩ := select_independent sp (by rwa [finrank_top])
    refine ⟨r, fun hdet => ?_⟩
    obtain ⟨v, hv, hv'⟩ := exists_mulVec_eq_zero_iff.mpr hdet
    let Z : Submodule K ((ι → K) →ₗ[K] K) := LinearMap.ker (LinearMap.applyₗ v)
    have hZ : ⊤ ≤ Z := by
      rw [← hr.span_eq_top_of_card_eq_finrank' hd.symm]
      exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact congrFun hv' i)
    exact hv (h v (funext fun i => hZ (show rows i ∈ ⊤ from trivial)))
  · rintro ⟨r, hr⟩ v hv
    exact not_ne_iff.mp fun h => hr (exists_mulVec_eq_zero_iff.mp
      ⟨v, h, funext fun i => congrFun hv (r i)⟩)

/-- Independence of functions is detected by a square evaluation minor. -/
theorem eval_minor_test (f : ι → σ → K) :
    LinearIndependent K f ↔ ∃ x : ι → σ, (Matrix.of fun i j => f j (x i)).det ≠ 0 := by
  let M : Matrix σ ι K := .of fun i j => f j i
  change _ ↔ ∃ x : ι → σ, (M.submatrix x id).det ≠ 0
  have h (v : ι → K) : ∑ j, v j • f j = M *ᵥ v := by
    ext i
    simp [mulVec, dotProduct, M, mul_comm]
  rw [← minor_test, Fintype.linearIndependent_iff]
  simp only [h]
  exact ⟨fun h v hv => funext (h v hv), fun h v hv => congrFun (h v hv)⟩

end SAV.Polar

/-! ### OAI.NumberTheory.ShaAV.NN.Spread -/

/-!
# Spreading out packet certificates

The dimensions of finitely generated spaces of series can be preserved
under specialization to fields avoiding one denominator, by a finite
minor. We apply this to both inclusions in the recursion hypothesis, and to
the rank inequality witnessing growth along the axis.
-/

section

namespace SAV.NN

open MvPowerSeries Module

variable {σ R K ι : Type*} [CommRing R] [Field K]

universe u

private def minor (δ : ι → MvPowerSeries σ R) {n : ℕ}
    (c : Fin n → ι) (r : Fin n → σ →₀ ℕ) : R :=
  (Matrix.of fun i j => coeff (r i) (δ (c j))).det

private theorem independent_iff (δ : ι → MvPowerSeries σ R)
    (φ : R →+* K) {n : ℕ} (c : Fin n → ι) :
    LinearIndependent K ((map φ ∘ δ) ∘ c) ↔ ∃ r, φ (minor δ c r) ≠ 0 := by
  let f (j : Fin n) (a : σ →₀ ℕ) := coeff a (map φ (δ (c j)))
  change LinearIndependent K f ↔ _
  rw [Polar.eval_minor_test]
  apply exists_congr
  intro r
  rw [minor, RingHom.map_det]
  simp only [f, coeff_map]
  rfl

theorem map_words {S : Type*} [CommRing S] (φ : R →+* S)
    (δ : ι → MvPowerSeries σ R) (n : ℕ) :
    map φ ∘ words δ n = words (map φ ∘ δ) n :=
  funext fun _ => map_prod _ _ _

variable [Finite ι]

/-- Preserve a lower bound on rank away from one denominator. -/
theorem spread_lower (φ : R →+* K) (δ : ι → MvPowerSeries σ R) :
    ∃ d : R, φ d ≠ 0 ∧ ∀ (L : Type u) [Field L] (ψ : R →+* L), ψ d ≠ 0 →
      finrank K (space (map φ ∘ δ)) ≤ finrank L (space (map ψ ∘ δ)) := by
  obtain ⟨c, hc⟩ := Polar.select_independent
    (W := space (map φ ∘ δ)) rfl (Fintype.card_fin _).symm
  obtain ⟨r, hr⟩ := (independent_iff _ _ _).mp hc
  refine ⟨_, hr, fun L _ ψ h => ?_⟩
  have hi := (independent_iff δ ψ c).mpr ⟨r, h⟩
  apply le_trans ((finrank_span_eq_card hi).trans (Fintype.card_fin _)).ge
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

/-- Rank can only drop upon specialization. -/
theorem specialized_le (φ : R →+* K) (hφ : Function.Injective φ)
    {L : Type*} [Field L] (ψ : R →+* L) (δ : ι → MvPowerSeries σ R) :
    finrank L (space (map ψ ∘ δ)) ≤ finrank K (space (map φ ∘ δ)) := by
  obtain ⟨d, hd, h⟩ := spread_lower ψ δ
  apply h K φ
  intro he
  have : d = 0 := hφ (he.trans (map_zero φ).symm)
  exact hd (by rw [this, map_zero])

/-- Preserve an inclusion away from one denominator. -/
theorem spread_le {κ : Type*} [Finite κ] (φ : R →+* K) (hφ : Function.Injective φ)
    (δ : ι → MvPowerSeries σ R) (ε : κ → MvPowerSeries σ R)
    (h : space (map φ ∘ δ) ≤ space (map φ ∘ ε)) :
    ∃ d : R, φ d ≠ 0 ∧ ∀ (L : Type u) [Field L] (ψ : R →+* L), ψ d ≠ 0 →
      space (map ψ ∘ δ) ≤ space (map ψ ∘ ε) := by
  obtain ⟨d, hd, hl⟩ := spread_lower φ ε
  refine ⟨d, hd, fun L _ ψ hψ => ?_⟩
  let η := Sum.elim δ ε
  have hφ' : space (map φ ∘ η) ≤ space (map φ ∘ ε) :=
    space_le.mpr (fun
      | .inl i => h (mem_space (map φ ∘ δ) i)
      | .inr i => mem_space (map φ ∘ ε) i)
  have he : space (map ψ ∘ ε) = space (map ψ ∘ η) :=
    Submodule.eq_of_le_of_finrank_le
      (space_le.mpr fun i => mem_space (map ψ ∘ η) (.inr i))
      (((specialized_le φ hφ ψ η).trans (Submodule.finrank_mono hφ')).trans (hl L ψ hψ))
  rw [he]
  exact space_le.mpr fun i => mem_space (map ψ ∘ η) (.inl i)

private theorem map_axial (φ : R →+* K) :
    map φ ∘ axial σ R = axial σ K :=
  funext (fun
    | none => map_one (map φ)
    | some i => map_X φ i)

private def step (δ : ι → MvPowerSeries σ R) (c : ℕ) :=
  fun p : Option σ × (Fin c → ι) => axial σ R p.1 * words δ c p.2

omit [Finite ι] in
private theorem map_step (φ : R →+* K) (δ : ι → MvPowerSeries σ R) (c : ℕ) :
    space (map φ ∘ step δ c) = axes σ K * space (map φ ∘ δ) ^ c := by
  rw [axes, space_pow_words, space_mul, ← map_axial φ, ← map_words]
  exact congrArg space (funext fun _ => map_mul (map φ) _ _)

variable [Finite σ]

theorem spread_rec (φ : R →+* K) (hφ : Function.Injective φ)
    (δ : ι → MvPowerSeries σ R) {c : ℕ} (r : Rec (axes σ K) (space (map φ ∘ δ)) c) :
    ∃ d : R, φ d ≠ 0 ∧ ∀ (L : Type u) [Field L] (ψ : R →+* L), ψ d ≠ 0 →
      Rec (axes σ L) (space (map ψ ∘ δ)) c := by
  obtain ⟨a, ha, ha'⟩ := spread_le φ hφ (axial σ R) δ (by rw [map_axial]; exact r.le)
  obtain ⟨b, hb, hb'⟩ := spread_le φ hφ (words δ (c + 1)) (step δ c)
    (by rw [map_words, ← space_pow_words, map_step]; exact r.step)
  refine ⟨a * b, by rw [map_mul]; exact mul_ne_zero ha hb, fun L _ ψ h => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at h
  refine ⟨one_mem_axes, ?_, inferInstance, ?_⟩
  · rw [axes, ← map_axial ψ]
    exact ha' L ψ h.1
  · rw [← map_step, space_pow_words, ← map_words]
    exact hb' L ψ h.2

omit [Finite ι] in
private theorem map_axis (φ : R →+* K) (δ : ι → MvPowerSeries σ R) (z : σ) :
    map φ ∘ (axis z ∘ δ) = axis z ∘ (map φ ∘ δ) := by
  funext i
  apply PowerSeries.ext
  intro n
  simp only [Function.comp_apply, coeff_axis, coeff_map]
  rw [← coeff_axis z n (δ i)]
  exact PowerSeries.coeff_map _ _ _

/-- Preserve the whole certificate. -/
theorem spread_certified (φ : R →+* K) (hφ : Function.Injective φ)
    (δ : ι → MvPowerSeries σ R) {w : σ → ℕ} {e s : ℕ}
    (h : Certified (map φ ∘ δ) w e s) :
    ∃ d : R, φ d ≠ 0 ∧ ∀ (L : Type u) [Field L] (ψ : R →+* L), ψ d ≠ 0 →
      Certified (map ψ ∘ δ) w e s := by
  obtain ⟨he, c, r, hs, hw⟩ := h
  obtain ⟨a, ha, ha'⟩ := spread_rec φ hφ δ r
  rcases hw with hempty | ⟨z, N, hz, hwt, hw⟩
  · exact ⟨a, ha, fun L _ ψ hψ => ⟨he, c, ha' L ψ hψ, hs, .inl hempty⟩⟩
  obtain ⟨b, hb, hb'⟩ := spread_lower φ (words (axis z ∘ δ) N)
  refine ⟨a * b, by rw [map_mul]; exact mul_ne_zero ha hb, fun L _ ψ hψ => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hψ
  refine ⟨he, c, ha' L ψ hψ.1, hs, .inr ⟨z, N, hz, hwt, ?_⟩⟩
  refine hw.trans_le (Nat.add_le_add_right ?_ N)
  rw [space_pow_words, space_pow_words, ← map_axis, ← map_axis, ← map_words, ← map_words]
  exact hb' L ψ hψ.2

end SAV.NN
end

/-! ### OAI.NumberTheory.ShaAV.NN.Lift -/

/-!
# Lifting packet surjectivity

By Nakayama, if a tuple over a ring is certified in all residue fields,
packet surjectivity holds over that ring.

For a certified tuple over a field this implies packet surjectivity over
the ring generated by all coefficients and the inverse of a single
denominator independent of the degree.
-/

section

namespace SAV.NN

open MvPowerSeries

universe u

variable {R K : Type u} {σ S ι : Type*} [CommRing R] [CommRing S] [Field K]

private theorem nakayama {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (N : Submodule R M)
    (h : ∀ I : Ideal R, I.IsMaximal → ⊤ ≤ N ⊔ I • (⊤ : Submodule R M)) :
    N = ⊤ := by
  apply top_unique
  intro x _
  by_contra hx
  let J : Ideal R := N.comap (LinearMap.toSpanSingleton R M x)
  have hJ : J ≠ ⊤ := by
    intro he
    have : 1 ∈ J := by rw [he]; trivial
    change (1 : R) • x ∈ N at this
    exact hx (by rwa [one_smul] at this)
  obtain ⟨I, hI, hJI⟩ := J.exists_le_maximal hJ
  obtain ⟨r, hr, hr'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    Module.Finite.fg_top le_rfl (h I hI)
  have : r ∈ J := hr' ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨x, trivial, rfl⟩)
  apply hI.ne_top
  rw [Ideal.eq_top_iff_one]
  simpa using I.sub_mem (hJI this) hr

private theorem pi_mem [Finite ι] (I : Ideal R) (x : ι → R) (h : ∀ i, x i ∈ I) :
    x ∈ I • (⊤ : Submodule R (ι → R)) := by
  classical
  letI := Fintype.ofFinite ι
  rw [← Finset.univ_sum_single x]
  apply Submodule.sum_mem
  intro i _
  have : x i = x i • (1 : R) := by simp
  rw [this, Pi.single_smul]
  exact Submodule.smul_mem_smul (h i) trivial

private theorem lift_space (φ : R →+* S) (hs : Function.Surjective φ)
    (δ : ι → MvPowerSeries σ R)
    {g : MvPowerSeries σ S} (hg : g ∈ space (map φ ∘ δ)) :
    ∃ f ∈ space δ, map φ f = g := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    exact ⟨_, mem_space δ i, rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  | add g g' _ _ ih ih' =>
    obtain ⟨f, hf, rfl⟩ := ih
    obtain ⟨f', hf', rfl⟩ := ih'
    exact ⟨_, Submodule.add_mem _ hf hf', map_add _ f f'⟩
  | smul b g _ ih =>
    obtain ⟨a, rfl⟩ := hs b
    obtain ⟨f, hf, rfl⟩ := ih
    refine ⟨a • f, Submodule.smul_mem _ _ hf, ?_⟩
    ext
    rw [coeff_map, map_smul, smul_eq_mul, map_mul, map_smul, coeff_map, smul_eq_mul]

variable [Finite σ] [Finite ι] {w : σ → ℕ} {e s : ℕ}

private theorem lift_packet (δ : ι → MvPowerSeries σ R)
    (h : ∀ (L : Type u) [Field L] (φ : R →+* L), Certified (map φ ∘ δ) w e s)
    (n : ℕ) [Finite (Index w (n * e))] :
    Function.Surjective ((packet w (n * e)).domRestrict (space δ ^ (n + s))) := by
  apply LinearMap.range_eq_top.mp
  apply nakayama
  intro I hI b _
  letI := Ideal.Quotient.field I
  let φ := Ideal.Quotient.mk I
  obtain ⟨⟨g, hg⟩, hgb⟩ := (h _ φ).packet_surjective n (φ ∘ b)
  rw [space_pow_words, ← map_words] at hg
  obtain ⟨f, hf, rfl⟩ := lift_space φ Ideal.Quotient.mk_surjective _ hg
  rw [← space_pow_words] at hf
  refine Submodule.mem_sup.mpr ⟨packet w (n * e) f, ⟨⟨f, hf⟩, rfl⟩,
    b - packet w (n * e) f, ?_, add_sub_cancel ..⟩
  apply pi_mem
  intro i
  apply Ideal.Quotient.eq.mp
  change φ (b i) = φ (coeff i.val f)
  rw [← coeff_map]
  exact (congrFun hgb i).symm

omit [Finite σ] [Finite ι] in
private theorem eval_map (φ : R →+* K) (δ : ι → MvPowerSeries σ R)
    (P : MvPolynomial ι R) :
    MvPolynomial.aeval (map φ ∘ δ) (MvPolynomial.map φ P) =
      map φ (MvPolynomial.aeval δ P) := by
  change MvPolynomial.eval₂Hom (algebraMap K _) _ _ = _
  have he : (map φ).comp (algebraMap R _) =
      (algebraMap K (MvPowerSeries σ K)).comp φ :=
    RingHom.ext (fun x => map_C φ x)
  rw [MvPolynomial.eval₂Hom_map_hom, MvPolynomial.map_aeval, he]
  rfl

open Classical in
/-- Packet interpolation with coefficients in `T`. -/
def Interpolates (δ : ι → MvPowerSeries σ K) (w : σ → ℕ) (e s : ℕ)
    (T : Subring K) : Prop :=
  ∀ (n : ℕ) (α : σ →₀ ℕ), ∃ P : MvPolynomial ι K, P.IsHomogeneous (n + s) ∧
    (∀ i, P.coeff i ∈ T) ∧
    ∀ β, Finsupp.weight w β ≤ n * e →
      coeff β (MvPolynomial.aeval δ P) = if β = α then 1 else 0

private theorem lift_interpolates {T : Subring K} (δ : ι → MvPowerSeries σ T)
    (h : ∀ (L : Type u) [Field L] (φ : T →+* L), Certified (map φ ∘ δ) w e s) :
    Interpolates (map T.subtype ∘ δ) w e s T := by
  classical
  intro n α
  haveI := (h K T.subtype).finite_index (n * e)
  obtain ⟨⟨f, hf⟩, hf'⟩ := lift_packet δ h n (fun β => if β.val = α then 1 else 0)
  rw [space_pow] at hf
  obtain ⟨P, hP, rfl⟩ := hf
  change P.IsHomogeneous _ at hP
  refine ⟨MvPolynomial.map T.subtype P, hP.map _, fun i => ?_, fun β hβ => ?_⟩
  · rw [MvPolynomial.coeff_map]
    exact (P.coeff i).property
  · have hh : coeff β (MvPolynomial.aeval δ P) = if β = α then 1 else 0 :=
      congrFun hf' ⟨β, hβ⟩
    rw [eval_map, coeff_map, hh]
    split <;> simp

/-- Ring generated by expansion coefficients. -/
def coeffRing (δ : ι → MvPowerSeries σ K) : Subring K :=
  Subring.closure {x | ∃ i α, coeff α (δ i) = x}

omit [Finite σ] [Finite ι] in
theorem coeffRing_le {δ : ι → MvPowerSeries σ K} {T : Subring K}
    (h : ∀ i α, coeff α (δ i) ∈ T) : coeffRing δ ≤ T := by
  rw [coeffRing, Subring.closure_le]
  rintro _ ⟨i, α, rfl⟩
  exact h i α

/-- A single denominator suffices for packet interpolation in all degrees. -/
theorem Certified.denominator {δ : ι → MvPowerSeries σ K} (h : Certified δ w e s) :
    ∃ d ∈ coeffRing δ, d ≠ 0 ∧
      ∀ T : Subring K, coeffRing δ ≤ T → d⁻¹ ∈ T → Interpolates δ w e s T := by
  let A := coeffRing δ
  let ε : ι → MvPowerSeries σ A :=
    fun i α => ⟨coeff α (δ i), Subring.subset_closure ⟨i, α, rfl⟩⟩
  have he : map A.subtype ∘ ε = δ := by
    funext i
    ext α
    rw [Function.comp_apply, coeff_map]
    rfl
  obtain ⟨d, hd, h'⟩ := spread_certified A.subtype Subtype.val_injective ε
    (show Certified _ w e s by rwa [he])
  refine ⟨d, d.property, hd, fun T hT hdT => ?_⟩
  let i : A →+* T := Subring.inclusion hT
  have he' : map T.subtype ∘ (map i ∘ ε) = δ := by
    rw [← he]
    change _ = map (T.subtype.comp i) ∘ ε
    rw [map_comp]
    rfl
  rw [← he']
  apply lift_interpolates
  intro L _ φ
  have hunit : i d * (⟨_, hdT⟩ : T) = 1 := Subtype.ext (mul_inv_cancel₀ hd)
  have hne : (φ.comp i) d ≠ 0 := by
    change φ (i d) ≠ 0
    exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, hunit, map_one])
  have := h' L (φ.comp i) hne
  rw [map_comp] at this
  exact this

end SAV.NN
end

/-! ### OAI.NumberTheory.ShaAV.Smooth.VelocityArc -/

/-!
# Parameter arc velocities

The affine velocities of an arc solving for the parameters map to the standard
basis by the parameter matrix. They are a AV.tangent basis. In particular existence
of such an arc already implies regularity.
-/

section



open MvPowerSeries
namespace Inf

variable {X : PV} {σ : Type*} (ξ : Arc X σ)

/-- Arc velocities in affine coordinates. -/
def velocityAff (i : X.ι) (j : σ) (k : X.ι) : ℂ :=
  coeff (Finsupp.single j 1) (ξ.aff i k)

lemma velocityAff_lead : Inf.velocityAff ξ (X.lead ξ.base) = ξ.velocity := by
  funext j k
  simp [velocityAff, Inf.velocity, Inf.aff_lead]

lemma velocityAff_eq (i : X.ι) :
    Inf.velocityAff ξ i = (ξ.map MultiDual.trunc).dirsAff i := by
  funext j k
  rw [Inf.dirsAff, Inf.map_aff]
  rfl

lemma velocityAff_mem_tangent {i : X.ι} (hi : X.coord ξ.base i ≠ 0) (j : σ) :
    Inf.velocityAff ξ i j ∈ AV.tangent X ξ.base i := by
  rw [velocityAff_eq]
  exact (ξ.map MultiDual.trunc).dirsAff_mem_tangent hi j

lemma linearIndependent_velocity_iff [Fintype σ] {i : X.ι} (hi : X.coord ξ.base i ≠ 0) :
    LinearIndependent ℂ ξ.velocity ↔ LinearIndependent ℂ (Inf.velocityAff ξ i) := by
  rw [velocityAff_eq, ← Inf.dirs_map_trunc]
  exact (ξ.map MultiDual.trunc).linearIndependent_dirs_iff hi

end Inf

namespace Params

variable {X : AV} (p : Params X)

lemma lin_velocityAff {σ : Type*} (ξ : Arc X.toPV σ) (j : σ) (a : Fin X.g) :
    p.lin (Inf.velocityAff ξ X.den j) a = coeff (Finsupp.single j 1) (Params.evalInf p ξ a) := by
  simp only [Params.lin, Inf.velocityAff, Params.evalInf, map_sum, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C_mul]
  rfl

lemma lin_velocity {σ : Type*} (ξ : Arc X.toPV σ) (hξ : ξ.base = 0) (j : σ) (a : Fin X.g) :
    p.lin (ξ.velocity j) a = coeff (Finsupp.single j 1) (Params.evalInf p ξ a) := by
  rw [← Inf.velocityAff_lead ξ, hξ]
  exact lin_velocityAff p ξ j a

variable {p} {x : X.pts} {ξ : Arc X.toPV (Fin X.g)}

lemma IsArc.lin_velocityAff (h : p.IsArc x ξ) (j : Fin X.g) :
    p.lin (Inf.velocityAff ξ X.den j) = Pi.single j 1 := by
  funext a
  rw [Params.lin_velocityAff, h.2]
  have e : (Finsupp.single j 1 : Fin X.g →₀ ℕ) = Finsupp.single a 1 ↔ a = j := by
    constructor
    · intro he
      by_contra hne
      simpa [hne] using DFunLike.congr_fun he j
    · rintro rfl; rfl
  simp [coeff_X, coeff_C, Pi.single_apply, e]

lemma IsArc.linearIndependent_velocity (h : p.IsArc x ξ) (hx : X.coord x X.den ≠ 0) :
    LinearIndependent ℂ ξ.velocity := by
  rw [Inf.linearIndependent_velocity_iff ξ (i := X.den) (by rwa [h.1])]
  apply LinearIndependent.of_comp p.lin
  convert (Pi.basisFun ℂ (Fin X.g)).linearIndependent using 1
  funext j
  simp [IsArc.lin_velocityAff h]

lemma IsArc.reg (h : p.IsArc x ξ) (hx : X.coord x X.den ≠ 0) : p.Reg x := by
  rw [p.reg_iff_exists hx (tangent_dimension X hx)]
  intro z
  refine ⟨∑ j, z j • Inf.velocityAff ξ X.den j, ?_, ?_⟩
  · rw [← h.1]
    exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _
      (Inf.velocityAff_mem_tangent ξ (by rwa [h.1]) _)
  · funext a
    simp [IsArc.lin_velocityAff h, Finset.sum_apply, Pi.single_apply]

variable (p) [SmoothKit]

lemma isArc_arc (hx : p.Reg x) : p.IsArc x (p.arc x) :=
  ⟨Params.arc_base p x, Params.evalInf_arc p hx⟩

lemma linearIndependent_velocity_arc (hx : p.Reg x) :
    LinearIndependent ℂ (p.arc x).velocity :=
  IsArc.linearIndependent_velocity (isArc_arc p hx) hx.1

lemma linearIndependent_velocity_translate_arc (x z : X.pts) (hx : p.Reg x) :
    LinearIndependent ℂ (Inf.lift X.toPV z + p.arc x).velocity :=
  (Inf.linearIndependent_velocity_translate (p.arc x) z).mpr (linearIndependent_velocity_arc p hx)

lemma linearIndependent_velocity_translate (x : X.pts) :
    LinearIndependent ℂ (Inf.lift X.toPV x + p.arc 0).velocity :=
  linearIndependent_velocity_translate_arc p 0 x p.reg_zero

end Params

theorem exists_regular_arc [SmoothKit] (X : AV) (x : X.pts) :
    ∃ ξ : Arc X.toPV (Fin X.g), ξ.base = x ∧ LinearIndependent ℂ ξ.velocity := by
  obtain ⟨p⟩ := params_nonempty X
  exact ⟨_, by simp [Inf.base_add, Inf.lift_base, p.arc_base], Params.linearIndependent_velocity_translate p x⟩



end

/-! ### OAI.NumberTheory.ShaAV.Smooth.SystemArith -/

/-!
# Field of definition of implicit systems

The linear choice of a square system may be made over any field of definition of
the data. Choose sparsest solutions, which are unique with given support.
-/

section





section

private lemma exists_stable_affine
    {α ι : Type*} (val : α → ι → ℂ) (P : α → Prop)
    (hfin : ∀ x, (Function.support (val x)).Finite)
    (hex : ∃ x, P x)
    (haff : ∀ x y, P x → P y → ∀ t : ℂ,
      ∃ z, P z ∧ ∀ i, val z i = t * val x i + (1-t) * val y i) :
    ∃ x, P x ∧ ∀ (g : AutC),
      (∃ y, P y ∧ ∀ i, val y i = g (val x i)) →
      ∀ i, g (val x i) = val x i := by
  let size (x : α) := (Function.support (val x)).ncard
  obtain ⟨x, hx, hmin⟩ := (measure size).wf.has_min {x | P x} hex
  refine ⟨x, hx, ?_⟩
  rintro g ⟨y, hy, he⟩ i
  rw [← he]
  by_contra hne
  have hd : val y i - val x i ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨z, hz, hz'⟩ := haff x y hx hy (val y i / (val y i - val x i))
  have hz0 : val z i = 0 := by
    rw [hz']
    field_simp
    ring
  have hxi : i ∈ Function.support (val x) := by
    intro h
    exact hne (by rw [he, h, map_zero])
  apply hmin z hz
  change size z < size x
  refine Set.ncard_lt_ncard ⟨?_, fun h => h hxi hz0⟩ (hfin x)
  intro j hj h
  exact hj (by rw [hz', he j, h, map_zero, mul_zero, mul_zero, add_zero])

open MvPolynomial

lemma eval_map_conj {ι : Type*} (f : MvPolynomial ι ℂ) (g : AutC) (z : ι → ℂ) :
    eval (g ∘ z) (map g.toRingHom f) = g (eval z f) := by
  rw [eval_map]
  exact (eval₂_comp g.toRingHom z f).symm

lemma dPol_map_conj {ι : Type*} [Fintype ι] (f : MvPolynomial ι ℂ) (g : AutC)
    (z v : ι → ℂ) :
    AV.dPol (map g.toRingHom f) (g ∘ z) (g ∘ v) = g (AV.dPol f z v) := by
  rw [dPol_apply, dPol_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_map, eval_map_conj, map_mul]
  rfl

end

namespace Params
variable {X : AV}
open MvPolynomial

/-- The parameter matrix is fixed by a field automorphism. -/
def Stable (p : Params X) (g : AutC) : Prop :=
  ∀ a j, g (p.mat a j) = p.mat a j

lemma Defined.stable {p : Params X} {F : Amb} {g : AutC}
    (hp : p.Defined F) (hg : Fixes g F) : Stable p g :=
  fun a j => hg _ (hp a j)

lemma Stable.eval_act {p : Params X} {g : AutC} (hp : Stable p g)
    (hX : X.Stable g) (y : X.pts) (a : Fin X.g) :
    p.eval (X.act g y) a = g (p.eval y a) := by
  simp [Params.eval, hX.coord_act, hp _ _]

private lemma Row.act {p : Params X} {x : X.pts} {q : MvPolynomial X.ι ℂ} {A : Fin X.g → ℂ}
    (hr : p.Row x q A)
    (g : AutC) (hX : X.Stable g) (hp : Stable p g) (hx : X.act g x = x) :
    p.Row x (map g.toRingHom q) (g ∘ A) := by
  intro y hy
  obtain ⟨z, rfl⟩ := PVX.stable_surjective hX.toStable y
  rw [hX.coord_act] at hy
  have hz : X.coord z X.den ≠ 0 := fun h => hy (by rw [h, map_zero])
  rw [← hx]
  have hdiff :
      PVX.aff X.toPV (X.act g z) X.den - PVX.aff X.toPV (X.act g x) X.den =
      g ∘ (PVX.aff X.toPV z X.den - PVX.aff X.toPV x X.den) := by
    funext j
    simp [PVX.aff, hX.coord_act]
  rw [hdiff, eval_map_conj, hr z hz]
  simp [Stable.eval_act hp hX]

namespace ParamSys

variable {p : Params X} {x : X.pts}

/-- Coefficients lying in the given subfield. -/
structure Defined (S : p.ParamSys x) (F : Amb) : Prop where
  coeff (i d) : (S.q i).coeff d ∈ F
  mat (i a) : S.A i a ∈ F

end ParamSys

private lemma exists_stable_row {p : Params X} {x : X.pts} (hx : p.Reg x) (i : X.ι) :
    ∃ q A, p.Row x q A ∧ (∀ v, AV.dPol q 0 v = v i) ∧
      ∀ g : AutC, X.Stable g → Stable p g → X.act g x = x →
        (∀ d, g (q.coeff d) = q.coeff d) ∧ (∀ a, g (A a) = A a) := by
  let P (r : MvPolynomial X.ι ℂ × (Fin X.g → ℂ)) : Prop :=
    p.Row x r.1 r.2 ∧ ∀ v, AV.dPol r.1 0 v = v i
  let val (r : MvPolynomial X.ι ℂ × (Fin X.g → ℂ)) :=
    Sum.elim (fun d => r.1.coeff d) r.2
  have hfin (r) : (Function.support (val r)).Finite := by
    refine ((r.1.support.finite_toSet.image Sum.inl).union
      (Set.finite_range Sum.inr)).subset ?_
    rintro (d | a) h
    · exact Or.inl ⟨d, MvPolynomial.mem_support_iff.mpr h, rfl⟩
    · exact Or.inr ⟨a, rfl⟩
  have hex : ∃ r, P r := by
    obtain ⟨S⟩ := Params.nonempty_system hx
    exact ⟨(S.q i, S.A i), S.eqn i, S.jac i⟩
  have haff : ∀ r s, P r → P s → ∀ t : ℂ,
      ∃ z, P z ∧ ∀ j, val z j = t * val r j + (1-t) * val s j := by
    rintro ⟨q,A⟩ ⟨u,B⟩ ⟨hr,hd⟩ ⟨hr',hd'⟩ t
    refine ⟨(C t * q + C (1-t) * u, t • A + (1-t) • B),
      ⟨(hr.scale t).add (hr'.scale _), ?_⟩, ?_⟩
    · intro v
      dsimp at hd hd' ⊢
      rw [dPol_add, dPol_mul, dPol_mul, dPol_C, dPol_C, eval_C, eval_C, hd, hd']
      ring
    · rintro (d | a)
      · exact (MvPolynomial.coeff_add _ _ _).trans (by rw [coeff_C_mul, coeff_C_mul]; rfl)
      · rfl
  obtain ⟨⟨q,A⟩, ⟨hr,hd⟩, h⟩ := exists_stable_affine val P hfin hex haff
  refine ⟨q,A,hr,hd,fun g hX hp h0 => ?_⟩
  have hg : ∃ y, P y ∧ ∀ j, val y j = g (val (q,A) j) := by
    refine ⟨(map g.toRingHom q, g ∘ A), ⟨Row.act hr g hX hp h0, ?_⟩, ?_⟩
    · intro v
      let w := g.symm ∘ v
      have hw : g ∘ w = v := by funext; simp [w]
      have hz : g ∘ (0 : X.ι → ℂ) = 0 := by funext; simp
      rw [← hw, ← hz, dPol_map_conj, hd]
      rfl
    · rintro (d | a)
      · exact coeff_map _ _ _
      · rfl
  exact ⟨fun d => h g hg (.inl d), fun a => h g hg (.inr a)⟩

theorem exists_defined_system {p : Params X} {x : X.pts} (hx : p.Reg x) :
    ∃ S : p.ParamSys x, ∀ F : Amb, X.Defined F → p.Defined F → X.Rat F x → ParamSys.Defined S F := by
  choose q A hr hd h using exists_stable_row hx
  refine ⟨⟨q,A,hx.1,hd,hr⟩, fun F hX hp h0 => ⟨fun i d => ?_, fun i a => ?_⟩⟩
  · exact Gal.mem_iff_fixed.mpr fun g hg => (h i g (hX hg) (Defined.stable hp hg) (AVH.pv_rat_act (hX hg).toStable h0 hg)).1 d
  · exact Gal.mem_iff_fixed.mpr fun g hg => (h i g (hX hg) (Defined.stable hp hg) (AVH.pv_rat_act (hX hg).toStable h0 hg)).2 a

/-- A system respecting all fields of definition. -/
def system (p : Params X) {x : X.pts} (hx : p.Reg x) : p.ParamSys x :=
  (exists_defined_system hx).choose

lemma system_defined (p : Params X) {x : X.pts} (hx : p.Reg x)
    {F : Amb} (hX : X.Defined F) (hp : p.Defined F) (h0 : X.Rat F x) :
    ParamSys.Defined (system p hx) F :=
  (exists_defined_system hx).choose_spec F hX hp h0

end Params
end

/-! ### OAI.NumberTheory.ShaAV.Inf.Action -/

/-!
# Conjugating formal points

A coordinatewise Galois action on arcs. Stability ensures this still lies on the variety.
This is the same convention as for ordinary points (`PV.act`).

-/

section

namespace Inf


open MvPolynomial hiding X map eval

variable {X : PV} {σ : Type*} {K L : Amb} {g : AutC} {p : Arc X σ}

/-- Arc coordinates lie in `K⟦σ⟧`. -/
def Rat (p : Arc X σ) (K : Amb) : Prop :=
  ∀ i d, MvPowerSeries.coeff d (p.coord i) ∈ K

open Classical in
/-- Coordinatewise conjugation, leaving the input unchanged if outside X. -/
def act (p : Arc X σ) (g : AutC) : Arc X σ :=
  if h : ∃ q : Arc X σ, ∀ i, q.coord i = MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i)
  then h.choose else p

lemma Rat.base (h : Rat p K) : X.Rat K p.base := fun i => by
  simpa [Inf.constantCoeff_coord, Inf.reduce] using h i 0

lemma Rat.mono (h : Rat p K) (hKL : K ≤ L) : Rat p L := fun i d => hKL (h i d)

lemma act_eq {q : Arc X σ}
    (h : ∀ i, q.coord i = MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i)) :
    act p g = q := by
  unfold act
  split
  · rename_i he
    exact Inf.ext fun i => (he.choose_spec i).trans (h i).symm
  · rename_i hn
    exact (hn ⟨q,h⟩).elim

lemma Rat.act (h : Rat p K) (hg : Fixes g K) : act p g = p :=
  act_eq fun i => MvPowerSeries.ext fun d => by
    rw [MvPowerSeries.coeff_map]
    exact (hg _ (h i d)).symm

lemma map_series_algebraMap (g : AutC) (c : ℂ) :
    MvPowerSeries.map (g : ℂ →+* ℂ) (algebraMap ℂ (MvPowerSeries σ ℂ) c) =
      algebraMap ℂ (MvPowerSeries σ ℂ) (g c) := by
  simp [MvPowerSeries.algebraMap_apply]

private lemma map_aeval_inv {ι R : Type*} [CommRing R] [Algebra ℂ R]
    (f : R →+* R) (hf : ∀ c, f (algebraMap ℂ R c) = algebraMap ℂ R (g c))
    (v : ι → R) (P : MvPolynomial ι ℂ) :
    aeval (fun i => f (v i)) P =
      f (aeval v (MvPolynomial.map (g.symm : ℂ →+* ℂ) P)) := by
  rw [map_aeval, eval₂Hom_map_hom,
    show (f.comp (algebraMap ℂ R)).comp (g.symm : ℂ →+* ℂ) = algebraMap ℂ R from
      RingHom.ext fun c => by
        change f (algebraMap ℂ R (g.symm c)) = _
        rw [hf, g.apply_symm_apply]]
  rfl

lemma act_lead (hg : X.Stable g) (x : X.pts) : X.lead (X.act g x) = X.lead x := by
  refine PVX.normalized_unique ((X.normalized (X.act g x)).choose_spec) ⟨?_, ?_⟩
  · rw [hg.coord_act, PVH.coord_lead X, map_one]
  · intro j hj
    rw [hg.coord_act, PVH.coord_before X x hj, map_zero]

lemma act_ev (hg : X.Stable g) (P : MvPolynomial X.ι ℂ) (x : X.pts) :
    X.ev P (X.act g x) = g (X.ev (MvPolynomial.map (g.symm : ℂ →+* ℂ) P) x) := by
  change aeval (X.coord (X.act g x)) P = _
  rw [show X.coord (X.act g x) = fun i => g (X.coord x i) from funext (hg.coord_act x)]
  exact map_aeval_inv (g := g) (g : ℂ →+* ℂ) (fun _ => rfl) (X.coord x) P

private lemma act_spec (p : Arc X σ) (hg : X.Stable g) :
    (act p g).base = X.act g p.base ∧
    ∀ i, (act p g).coord i = MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i) := by
  let q : Arc X σ :=
    { base := X.act g p.base
      coord := fun i => MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i)
      reduce := fun i => by
        rw [Aug.res_series, MvPowerSeries.constantCoeff_map, Inf.constantCoeff_coord, hg.coord_act]
        rfl
      norm := by rw [act_lead hg, p.norm, map_one]
      vanish := by
        intro d P hp h
        rw [map_aeval_inv _ (map_series_algebraMap g),
          p.vanish (hp.map _) _, map_zero]
        intro x
        have e : X.ev P (X.act g x) = 0 := by
          change aeval _ P = _
          simpa using h (X.act g x)
        rw [act_ev hg, map_eq_zero] at e
        change aeval _ _ = _ at e
        simpa using e }
  rw [show act p g = q from act_eq fun _ => rfl]
  exact ⟨rfl, fun _ => rfl⟩

lemma act_base (p : Arc X σ) (hg : X.Stable g) :
    (act p g).base = X.act g p.base := (act_spec p hg).1

lemma act_coord (p : Arc X σ) (hg : X.Stable g) (i : X.ι) :
    (act p g).coord i = MvPowerSeries.map (g : ℂ →+* ℂ) (p.coord i) :=
  (act_spec p hg).2 i

lemma act_aeval (p : Arc X σ) (hg : X.Stable g) (P : MvPolynomial X.ι ℂ) :
    aeval (act p g).coord P =
      MvPowerSeries.map (g : ℂ →+* ℂ)
        (aeval p.coord (MvPolynomial.map (g.symm : ℂ →+* ℂ) P)) := by
  rw [show (act p g).coord = fun i => _ from funext (Inf.act_coord p hg)]
  exact map_aeval_inv _ (map_series_algebraMap g) _ _

lemma map_series_inverse (g : AutC) (r : MvPowerSeries σ ℂ) :
    MvPowerSeries.map (g : ℂ →+* ℂ) (Ring.inverse r) =
      Ring.inverse (MvPowerSeries.map (g : ℂ →+* ℂ) r) := by
  apply Aug.map_inverse_of
  rw [Aug.isUnit_iff, Aug.isUnit_iff, Aug.res_series,
    MvPowerSeries.constantCoeff_map, Aug.res_series]
  exact fun h h0 => h (by rw [h0, map_zero])

lemma act_aff (p : Arc X σ) (hg : X.Stable g) (i j : X.ι) :
    (act p g).aff i j = MvPowerSeries.map (g : ℂ →+* ℂ) (p.aff i j) := by
  rw [Inf.aff, Inf.aff, Inf.act_coord p hg, Inf.act_coord p hg, map_mul, map_series_inverse]

lemma lift_act (hg : X.Stable g) (x : X.pts) :
    Inf.act (Inf.lift X x : Arc X σ) g = Inf.lift X (X.act g x) := by
  apply Inf.ext; intro i
  rw [act_coord _ hg, Inf.lift_coord, Inf.lift_coord, hg.coord_act, map_series_algebraMap]

lemma coeff_Gal.mem_iff_fixed {r : MvPowerSeries σ ℂ} :
    (∀ d, MvPowerSeries.coeff d r ∈ K) ↔
      ∀ g : AutC, Fixes g K → MvPowerSeries.map (g : ℂ →+* ℂ) r = r := by
  constructor
  · exact fun h g hg => MvPowerSeries.ext fun d => by
      rw [MvPowerSeries.coeff_map]
      exact hg _ (h d)
  · exact fun h d => Gal.mem_iff_fixed.mpr fun g hg => by
      have e := congrArg (MvPowerSeries.coeff d) (h g hg)
      rw [MvPowerSeries.coeff_map] at e
      exact e

lemma rat_lift {x : X.pts} (hx : X.Rat K x) : Inf.Rat (Inf.lift X x : Arc X σ) K :=
  fun i => coeff_Gal.mem_iff_fixed.mpr fun g hg => by
    rw [Inf.lift_coord, map_series_algebraMap, hg _ (hx i)]

lemma rat_iff (h : X.Defined K) :
    Rat p K ↔ ∀ g, Fixes g K → act p g = p := by
  constructor
  · exact fun hp g hg => hp.act hg
  · exact fun hp i => coeff_Gal.mem_iff_fixed.mpr fun g hg => by
      rw [← act_coord p (h hg), hp g hg]

lemma Rat.aff (hp : Rat p K) (i j : X.ι) :
    ∀ d, MvPowerSeries.coeff d (p.aff i j) ∈ K :=
  coeff_Gal.mem_iff_fixed.mpr fun g hg => by
    rw [Inf.aff, map_mul, map_series_inverse,
      coeff_Gal.mem_iff_fixed.mp (hp i) g hg, coeff_Gal.mem_iff_fixed.mp (hp j) g hg]

end Inf
end

/-! ### OAI.NumberTheory.ShaAV.Smooth.Arith -/

/-!
# Conjugation of parameter arcs
-/

section

namespace Params



variable {X : AV} {p : Params X} {g : AutC} {K : Amb} {x : X.pts}

lemma Stable.evalInf_act {σ : Type*} (hp : Params.Stable p g) (hX : X.Stable g)
    (ξ : Arc X.toPV σ) (a : Fin X.g) :
    Params.evalInf p (Inf.act ξ g) a =
      MvPowerSeries.map (g : ℂ →+* ℂ) (Params.evalInf p ξ a) := by
  simp only [Params.evalInf, map_sum, map_mul, Inf.map_series_algebraMap, hp _ _,
    Inf.act_aff ξ hX.toStable]

lemma IsArc.act {ξ : Arc X.toPV (Fin X.g)} (h : p.IsArc x ξ) (hX : X.Stable g)
    (hp : Params.Stable p g) :
    p.IsArc (X.act g x) (Inf.act ξ g) := by
  refine ⟨by rw [Inf.act_base ξ hX.toStable, h.1], fun a => ?_⟩
  rw [Stable.evalInf_act hp hX, h.2, Stable.eval_act hp hX]
  simp

lemma Defined.eval_mem (hp : p.Defined K) (hx : X.Rat K x) (a : Fin X.g) :
    p.eval x a ∈ K :=
  K.sum_mem fun j _ => K.mul_mem (hp a j) (K.div_mem (hx j) (hx _))

lemma Defined.evalInf_mem {σ : Type*} {ξ : Arc X.toPV σ} (hp : p.Defined K)
    (hξ : Inf.Rat ξ K) (a : Fin X.g) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (Params.evalInf p ξ a) ∈ K := by
  simp [Params.evalInf, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C_mul]
  exact K.sum_mem fun j _ => K.mul_mem (hp a j) (hξ.aff _ j d)

variable [SmoothKit]

lemma Reg.act (hx : p.Reg x) (hX : X.Stable g) (hp : Params.Stable p g) :
    p.Reg (X.act g x) := by
  apply Params.IsArc.reg (IsArc.act (Params.isArc_arc p hx) hX hp)
  rw [hX.coord_act]
  exact (map_ne_zero g).mpr hx.1

lemma Stable.act_arc (hp : Params.Stable p g) (hX : X.Stable g) (hx : p.Reg x) :
    Inf.act (p.arc x) g = p.arc (X.act g x) :=
  (IsArc.act (Params.isArc_arc p hx) hX hp).eq_arc (Reg.act hx hX hp)

lemma Defined.rat_arc (hp : p.Defined K) (hX : X.Defined K) (hx : X.Rat K x)
    (hr : p.Reg x) :
    Inf.Rat (p.arc x) K := by
  rw [Inf.rat_iff (AVH.defined_pv hX)]
  intro g hg
  rw [Stable.act_arc (Params.Defined.stable hp hg) (hX hg) hr, AVH.pv_rat_act (hX hg).toStable hx hg]

lemma Defined.rat_arc_zero (hp : p.Defined K) (hX : X.Defined K) :
    Inf.Rat (p.arc 0) K :=
  Defined.rat_arc hp hX (AVH.defined_rat_zero hX) p.reg_zero

end Params
end

/-! ### OAI.NumberTheory.ShaAV.Taylor.Index -/

/-!
# Taylor packet indices

The Taylor packet index type records monomials within a weighted cutoff.
It is a direct analogue of a subtype; the dedicated structure allows an
unambiguous `Fintype` instance.
-/

section
namespace Taylor

variable {σ : Type*} (w : σ → ℕ) (n : ℕ)

/-- Monomial indices of weight ≤ n. -/
structure idx where
  val : σ →₀ ℕ
  property : val.weight w ≤ n

namespace idx

/-- Identify with the corresponding subtype. -/
def equivSubtype : idx w n ≃ {d : σ →₀ ℕ // d.weight w ≤ n} where
  toFun a := ⟨a.val, a.property⟩
  invFun d := ⟨d.val, d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {w n}

instance : CoeOut (idx w n) (σ →₀ ℕ) := ⟨val⟩

theorem val_injective : Function.Injective (val : idx w n → _) :=
  fun a b h ↦ by cases a; cases b; dsimp only at h; subst h; rfl

theorem val_inj {a b : idx w n} : a.val = b.val ↔ a = b :=
  val_injective.eq_iff

theorem weight_le (a : idx w n) : a.val.weight w ≤ n :=
  a.property

instance [DecidableEq σ] : DecidableEq (idx w n) :=
  fun _ _ ↦ decidable_of_iff _ val_inj

instance : Zero (idx w n) := ⟨⟨0, by simp⟩⟩

theorem val_zero : (0 : idx w n).val = 0 := rfl

theorem val_eq_zero (a : idx w n) : a.val = 0 ↔ a = 0 := val_inj (a := a) (b := 0)

instance : Inhabited (idx w n) := ⟨0⟩

theorem finite [Finite σ] (hw : ∀ i, 0 < w i) : Finite (idx w n) := by
  haveI : Finite {d : σ →₀ ℕ // d.weight w ≤ n} :=
    Finsupp.finite_of_nat_weight_le w (fun i ↦ (hw i).ne') n
  exact Finite.of_equiv _ (equivSubtype w n).symm

instance [Finite σ] [h : Fact (∀ i, 0 < w i)] : Fintype (idx w n) :=
  @Fintype.ofFinite _ (finite h.out)

end idx

section

variable {w}

theorem degree_le_weight (hw : ∀ i, 0 < w i) (d : σ →₀ ℕ) :
    d.degree ≤ d.weight w := by
  rw [Finsupp.degree_apply, Finsupp.weight_apply]
  exact Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_right _ (hw i)

end

/-- Standard weights: 1 in the curve direction `z`, `e` in other directions. -/
def weights (z : σ) (e : ℕ) : σ → ℕ :=
  by classical exact fun i ↦ if i = z then 1 else e

section

variable (z : σ) (e : ℕ)

theorem weights_self : weights z e z = 1 := by
  simp [weights]

variable {z} in
theorem weights_of_ne {i : σ} (hi : i ≠ z) : weights z e i = e := by
  simp [weights, hi]

theorem weights_apply [DecidableEq σ] (i : σ) :
    weights z e i = if i = z then 1 else e := by
  split
  · subst i; exact weights_self z e
  · exact weights_of_ne _ ‹_›

theorem weights_pos {e : ℕ} (he : 0 < e) (i : σ) : 0 < weights z e i := by
  classical
  rw [weights_apply]
  split
  · exact Nat.zero_lt_one
  · exact he

instance [NeZero e] : Fact (∀ i, 0 < weights z e i) :=
  ⟨weights_pos z (NeZero.pos e)⟩

end

instance : Fact (∀ i, 0 < (1 : σ → ℕ) i) :=
  ⟨fun _ ↦ Nat.zero_lt_one⟩

end Taylor
end

/-! ### OAI.NumberTheory.ShaAV.Taylor.Weight -/

section
namespace Taylor

section Simplex

variable (σ : Type*) (n : ℕ)

/-- Count monomials of a given exact total degree. -/
theorem card_degree_eq [Finite σ] :
    Nat.card {d : σ →₀ ℕ // d.degree = n} = (Nat.card σ).multichoose n := by
  classical
  letI := Fintype.ofFinite σ
  let s := (Finset.univ (α := σ)).finsuppAntidiag n
  let e : {d : σ →₀ ℕ // d.degree = n} ≃ s :=
    Equiv.subtypeEquivRight fun d ↦ by
      change d.degree = n ↔ d ∈ s
      simp [s, Finsupp.degree_eq_sum, Finset.mem_finsuppAntidiag]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp [s, Finset.card_finsuppAntidiag_nat_eq_multichoose]

private def simplexEquiv :
    {d : σ →₀ ℕ // d.degree ≤ n} ≃
      Σ k : Fin (n + 1), {d : σ →₀ ℕ // d.degree = k.val} where
  toFun := fun ⟨d, hd⟩ ↦ ⟨⟨d.degree, Nat.lt_succ_of_le hd⟩, ⟨d, rfl⟩⟩
  invFun := fun ⟨k, ⟨d, hd⟩⟩ ↦ ⟨d, hd.trans_le (Nat.le_of_lt_succ k.isLt)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨k, hk⟩, ⟨d, hd⟩⟩
    change d.degree = k at hd
    subst k; rfl

theorem card_degree_le [Finite σ] :
    Nat.card {d : σ →₀ ℕ // d.degree ≤ n} =
      (n + Nat.card σ).choose (Nat.card σ) := by
  haveI (k : ℕ) : Finite {d : σ →₀ ℕ // d.degree = k} := Finsupp.finite_of_degree_eq k
  rw [Nat.card_congr (simplexEquiv σ n), Nat.card_sigma]
  simp only [card_degree_eq]
  rw [Fin.sum_univ_eq_sum_range, Nat.sum_range_multichoose]

theorem card_idx_one [Finite σ] :
    Nat.card (idx (1 : σ → ℕ) n) = (n + Nat.card σ).choose (Nat.card σ) := by
  rw [Nat.card_congr (idx.equivSubtype _ n), ← card_degree_le, Finsupp.degree_eq_weight_one]
  rfl

end Simplex

variable {σ : Type*} (z : σ) {e m : ℕ}

variable (e) in
theorem weight_weights_of_zero {d : σ →₀ ℕ} (hz : d z = 0) :
    d.weight (weights z e) = e * d.degree := by
  rw [Finsupp.weight_apply, Finsupp.degree_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hne : i ≠ z := fun h ↦ (Finsupp.mem_support_iff.mp hi) (h ▸ hz)
  dsimp only
  rw [weights_of_ne _ hne, smul_eq_mul, mul_comm]

variable (e) in
theorem weight_weights (d : σ →₀ ℕ) :
    d.weight (weights z e) = d z + e * (d.erase z).degree := by
  conv_lhs => rw [← Finsupp.single_add_erase z d]
  rw [map_add, Finsupp.weight_single, weights_self, smul_eq_mul, mul_one,
    weight_weights_of_zero z e Finsupp.erase_same]

private def splitExp (he : 0 < e) : (σ →₀ ℕ) ≃ Fin e × (σ →₀ ℕ) where
  toFun d := (⟨d z % e, Nat.mod_lt _ he⟩, d.update z (d z / e))
  invFun p := p.2.update z (p.1.val + e * p.2 z)
  left_inv d := by
    classical
    simp [Nat.mod_add_div]
  right_inv := by
    classical
    rintro ⟨r, d⟩
    simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt r.isLt,
      Nat.add_mul_div_left _ _ he, Nat.div_eq_of_lt r.isLt]

private theorem weight_iff (he : 0 < e) (hm : 0 < m) (d : σ →₀ ℕ) :
    d.weight (weights z e) ≤ e * m - 1 ↔ (splitExp z he d).2.degree ≤ m - 1 := by
  have key : d.weight (weights z e) / e = (splitExp z he d).2.degree := by
    rw [weight_weights, Nat.add_mul_div_left _ _ he]
    change _ = (d.update z (d z / e)).degree
    rw [Finsupp.update_eq_single_add_erase, map_add, Finsupp.degree_single]
  have hp := Nat.mul_pos he hm
  rw [← key]
  have := Nat.div_lt_iff_lt_mul (x := d.weight (weights z e)) (y := m) he
  rw [mul_comm m] at this
  omega

private def packetEquiv (he : 0 < e) (hm : 0 < m) :
    idx (weights z e) (e * m - 1) ≃ Fin e × {d : σ →₀ ℕ // d.degree ≤ m - 1} := by
  refine (idx.equivSubtype _ _).trans ?_
  let q := {p : Fin e × (σ →₀ ℕ) // p.2.degree ≤ m - 1}
  refine Equiv.trans (β := q) ((splitExp z he).subtypeEquiv (weight_iff z he hm)) ?_
  exact
    { toFun := fun ⟨(r, d), hd⟩ ↦ (r, ⟨d, hd⟩)
      invFun := fun (r, ⟨d, hd⟩) ↦ ⟨(r, d), hd⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Packet cardinality at cutoff `e*m - 1` for the standard weights. -/
theorem card_idx_weights [Finite σ] (he : 0 < e) (hm : 0 < m) :
    Nat.card (idx (weights z e) (e * m - 1)) =
      e * (m - 1 + Nat.card σ).choose (Nat.card σ) := by
  rw [Nat.card_congr (packetEquiv z he hm), Nat.card_prod, Nat.card_fin, card_degree_le]

/-- Variant using finite ordinal variables and last-index test. -/
theorem card_idx_last {g : ℕ} (hg : 0 < g) (he : 0 < e) (hm : 0 < m) :
    Nat.card (idx (fun i : Fin g ↦ if i.val + 1 = g then 1 else e) (e * m - 1)) =
      e * (m - 1 + g).choose g := by
  let i : Fin g := ⟨g - 1, by omega⟩
  have hw : (fun j : Fin g ↦ if j.val + 1 = g then 1 else e) = weights i e := by
    funext j
    have : j.val + 1 = g ↔ j = i := by
      rw [Fin.ext_iff]
      change _ ↔ j.val = g - 1
      omega
    simp only [weights_apply, this]
  rw [hw, card_idx_weights i he hm, Nat.card_fin]

end Taylor
end

end Conjectures.Bsd.ShaAvNnV1
