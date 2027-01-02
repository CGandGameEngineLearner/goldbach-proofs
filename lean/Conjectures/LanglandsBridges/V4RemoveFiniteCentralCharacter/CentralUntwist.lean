import Mathlib

namespace V4RFCC
noncomputable section

open Filter Topology
open scoped BigOperators Classical

/-!
Pure algebraic and topological twisting helpers for
`V4RemoveFiniteCentralCharacter` (and reusable by downstream automorphic
central-character untwisting tasks):

1. `V4RFCC.stabilizer_open_subgroup`: the right-translation stabilizer of a smooth
   function `f : A → ℂ` is an open subgroup of `A`.
2. `V4RFCC.schur_central_character`: Schur's lemma for smooth irreducible
   admissible representations of a topological group `A`, extracting a locally
   constant central character `ω : Subgroup.center A →* ℂˣ`.
3. `V4RFCC.finite_order_of_compact_cover`: a locally constant character of a
   group `Z` that vanishes on rational points and a lattice `z(Λ)` and is covered
   modulo those by a compact set `T0` has finite order.
4. `V4RFCC.submatrix_det_of_preorder_triangular`: determinant of a principal
   submatrix of any preorder-triangular matrix equals the product of its diagonal
   entries.
5. `V4RFCC.twistMap` and `V4RFCC.twist_preserves_smooth_irred_admissible`:
   twisting a smooth irreducible admissible automorphic realization by a locally
   constant character `ψ⁻¹ : A →* ℂˣ`.
-/

section SchurAndTwist

/-- Right translation action `(tr a f) x = f (x * a)`. -/
def tr {A : Type*} [Mul A] (a : A) (f : A → ℂ) (x : A) : ℂ := f (x * a)

lemma tr_one {A : Type*} [Monoid A] (f : A → ℂ) : tr (1 : A) f = f := by
  ext x; simp [tr]

lemma tr_mul {A : Type*} [Semigroup A] (a b : A) (f : A → ℂ) :
    tr (a * b) f = tr a (tr b f) := by
  ext x; simp [tr, mul_assoc]

lemma tr_add {A : Type*} [Mul A] (a : A) (f g : A → ℂ) :
    tr a (f + g) = tr a f + tr a g := by
  ext x; simp [tr]

lemma tr_smul {A : Type*} [Mul A] (a : A) (c : ℂ) (f : A → ℂ) :
    tr a (c • f) = c • tr a f := by
  ext x; simp [tr]

lemma tr_sub {A : Type*} [Mul A] (a : A) (f g : A → ℂ) :
    tr a (f - g) = tr a f - tr a g := by
  ext x; simp [tr]

lemma tr_sum {A ι : Type*} [Mul A] (a : A) (s : Finset ι) (F : ι → A → ℂ) :
    tr a (∑ i ∈ s, F i) = ∑ i ∈ s, tr a (F i) := by
  ext x; simp [tr, Finset.sum_apply]

/-- Linear operator `trLin a` on `A → ℂ`. -/
def trLin {A : Type*} [Mul A] (a : A) : (A → ℂ) →ₗ[ℂ] (A → ℂ) :=
  { toFun := tr a
    map_add' := tr_add a
    map_smul' := fun c f => tr_smul a c f }

/-- Cyclic submodule `spanA f = span ℂ {tr a f | a : A}`. -/
def spanA {A : Type*} [Mul A] (f : A → ℂ) : Submodule ℂ (A → ℂ) :=
  Submodule.span ℂ (Set.range fun a : A => tr a f)

lemma mem_spanA_self {A : Type*} [Monoid A] (f : A → ℂ) : f ∈ spanA f := by
  apply Submodule.subset_span
  exact ⟨1, tr_one f⟩

lemma tr_mem_spanA {A : Type*} [Semigroup A] {f g : A → ℂ} (hg : g ∈ spanA f) (a : A) :
    tr a g ∈ spanA f := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    rw [← tr_mul]
    exact Submodule.subset_span ⟨a * b, rfl⟩
  | zero =>
    have h0 : tr a (0 : A → ℂ) = 0 := by ext x; simp [tr]
    rw [h0]; exact (spanA f).zero_mem
  | add x y _ _ hx hy =>
    rw [tr_add]; exact (spanA f).add_mem hx hy
  | smul c x _ hx =>
    rw [tr_smul]; exact (spanA f).smul_mem c hx

/-- The right-translation stabilizer `{a : A | tr a f = f}` of a smooth function `f`
is an open subgroup of `A`. -/
def stabilizerSubgroup {A : Type*} [Group A] (f : A → ℂ) : Subgroup A :=
  { carrier := {a : A | tr a f = f}
    one_mem' := tr_one f
    mul_mem' := fun {a b} ha hb => by
      show tr (a * b) f = f
      rw [tr_mul, hb, ha]
    inv_mem' := fun {a} ha => by
      show tr a⁻¹ f = f
      calc
        tr a⁻¹ f = tr a⁻¹ (tr a f) := by rw [ha]
        _ = tr (a⁻¹ * a) f := (tr_mul a⁻¹ a f).symm
        _ = tr 1 f := by rw [inv_mul_cancel]
        _ = f := tr_one f }

theorem stabilizer_isOpen {A : Type*} [Group A] [TopologicalSpace A]
    (f : A → ℂ) (hsmooth : IsLocallyConstant (fun a : A => tr a f)) :
    IsOpen (stabilizerSubgroup f : Set A) := by
  have heq : (stabilizerSubgroup f : Set A) = (fun a : A => tr a f) ⁻¹' {f} := rfl
  rw [heq]
  exact hsmooth.isOpen_fiber f

/-- Schur's lemma for smooth irreducible admissible representations:
every central element `c ∈ Subgroup.center A` acts on `spanA f` by a scalar `(ω c).val`,
giving a locally constant central character `ω : Subgroup.center A →* ℂˣ`. -/
theorem schur_central_character {A : Type*} [Group A] [TopologicalSpace A]
    (f : A → ℂ)
    (hf_ne : f ≠ 0)
    (hsmooth : ∀ g ∈ spanA f, IsLocallyConstant (fun a : A => tr a g))
    (hirred : ∀ g ∈ spanA f, g ≠ 0 → spanA g = spanA f)
    (hadm : ∀ J : Subgroup A, IsOpen (J : Set A) →
      ∃ Y : Submodule ℂ (A → ℂ), FiniteDimensional ℂ Y ∧
        ∀ g ∈ spanA f, (∀ j ∈ J, tr j g = g) → g ∈ Y) :
    ∃ ω : Subgroup.center A →* ℂˣ,
      IsLocallyConstant ω ∧
      (∀ c : Subgroup.center A, ∀ g ∈ spanA f, tr c.val g = (ω c).val • g) := by
  let J : Subgroup A := stabilizerSubgroup f
  have hJ_open : IsOpen (J : Set A) := stabilizer_isOpen f (hsmooth f (mem_spanA_self f))
  obtain ⟨Y, hY_fd, hY_mem⟩ := hadm J hJ_open
  let W : Submodule ℂ (A → ℂ) :=
    ⟨⟨⟨{g : A → ℂ | g ∈ spanA f ∧ ∀ j ∈ J, tr j g = g},
      fun {g₁ g₂} h₁ h₂ => ⟨(spanA f).add_mem h₁.1 h₂.1, fun j hj => by
        rw [tr_add, h₁.2 j hj, h₂.2 j hj]⟩⟩,
      ⟨(spanA f).zero_mem, fun j _ => by ext x; simp [tr]⟩⟩,
      fun c {g} hg => ⟨(spanA f).smul_mem c hg.1, fun j hj => by
        rw [tr_smul, hg.2 j hj]⟩⟩
  have hW_le : W ≤ Y := fun g hg => hY_mem g hg.1 hg.2
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hW_le
  have hf_W : f ∈ W := ⟨mem_spanA_self f, fun j hj => hj⟩
  have : Nontrivial W := ⟨⟨⟨f, hf_W⟩, 0, fun h => hf_ne (congrArg Subtype.val h)⟩⟩
  have hex_scalar : ∀ c : Subgroup.center A, ∃ lam : ℂ, ∀ g ∈ spanA f, tr c.val g = lam • g := by
    intro c
    have hc_comm : ∀ a : A, a * c.val = c.val * a := Subgroup.mem_center_iff.mp c.property
    let T_c : W →ₗ[ℂ] W :=
      { toFun := fun v => ⟨tr c.val v.val, tr_mem_spanA v.property.1 c.val, fun j hj => by
          rw [← tr_mul, hc_comm j, tr_mul, v.property.2 j hj]⟩
        map_add' := fun u v => Subtype.ext (tr_add c.val u.val v.val)
        map_smul' := fun r v => Subtype.ext (tr_smul c.val r v.val) }
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue T_c
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam
    have hv_eig : T_c v = lam • v := (Module.End.mem_eigenspace_iff).mp hv_mem
    have hv_tr : tr c.val v.val = lam • v.val := congrArg Subtype.val hv_eig
    have hv_ne0 : v.val ≠ 0 := fun h0 => hv_ne (Subtype.ext h0)
    refine ⟨lam, fun g hg => ?_⟩
    rw [← hirred v.val v.property.1 hv_ne0] at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [← tr_mul, ← hc_comm a, tr_mul, hv_tr, tr_smul]
    | zero =>
      ext x; simp [tr]
    | add x y _ _ hx hy =>
      rw [tr_add, hx, hy, smul_add]
    | smul r x _ hx =>
      rw [tr_smul, hx, smul_comm]
  choose lam hlam using hex_scalar
  have hlam_ne : ∀ c : Subgroup.center A, lam c ≠ 0 := by
    intro c h0
    have h1 : tr c.val f = 0 := by rw [hlam c f (mem_spanA_self f), h0, zero_smul]
    have h2 : f = 0 := by
      calc
        f = tr (1 : A) f := (tr_one f).symm
        _ = tr (c⁻¹.val * c.val) f := by
          have : c⁻¹.val * c.val = 1 := congrArg Subtype.val (inv_mul_cancel c)
          rw [this]
        _ = tr c⁻¹.val (tr c.val f) := tr_mul _ _ _
        _ = tr c⁻¹.val 0 := by rw [h1]
        _ = 0 := by ext x; simp [tr]
    exact hf_ne h2
  let ω : Subgroup.center A →* ℂˣ :=
    { toFun := fun c => Units.mk0 (lam c) (hlam_ne c)
      map_one' := by
        apply Units.ext
        have h1 : lam 1 • f = (1 : ℂ) • f := by
          rw [← hlam 1 f (mem_spanA_self f), one_smul]
          exact tr_one f
        exact smul_left_injective ℂ hf_ne h1
      map_mul' := fun c₁ c₂ => by
        apply Units.ext
        have h1 : lam (c₁ * c₂) • f = (lam c₁ * lam c₂) • f := by
          rw [← hlam (c₁ * c₂) f (mem_spanA_self f)]
          change tr (c₁.val * c₂.val) f = _
          rw [tr_mul, hlam c₂ f (mem_spanA_self f), tr_smul, hlam c₁ f (mem_spanA_self f), smul_smul]
          ring_nf
        exact smul_left_injective ℂ hf_ne h1 }
  have hω_loc : IsLocallyConstant ω := by
    have hcomp : IsLocallyConstant (fun c : Subgroup.center A => tr c.val f) :=
      (hsmooth f (mem_spanA_self f)).comp_continuous continuous_subtype_val
    have hinj : Function.Injective (fun u : ℂˣ => u.val • f) := fun u₁ u₂ h =>
      Units.ext (smul_left_injective ℂ hf_ne h)
    rw [IsLocallyConstant.iff_eventually_eq]
    intro c
    have hev := (IsLocallyConstant.iff_eventually_eq (f := fun c : Subgroup.center A => tr c.val f)).mp hcomp c
    filter_upwards [hev] with c' hc'
    apply hinj
    change lam c' • f = lam c • f
    rw [← hlam c' f (mem_spanA_self f), ← hlam c f (mem_spanA_self f)]
    exact hc'
  exact ⟨ω, hω_loc, fun c g hg => hlam c g hg⟩

/-- If a locally constant homomorphism `ω' : Z →* ℂˣ` is trivial on `rat` and on `z(Λ)`
and every element of `Z` factors as `b * c * z t` with `rat b` and `c` in a compact
set `T0`, then `ω'` has finite order `M > 0`. -/
theorem finite_order_of_compact_cover {Z Λ : Type*} [Group Z] [TopologicalSpace Z]
    (ω' : Z →* ℂˣ)
    (hω'_loc : IsLocallyConstant ω')
    (ratZ : Z → Prop)
    (hω'_rat : ∀ b : Z, ratZ b → ω' b = 1)
    (z : Λ → Z)
    (hω'_z : ∀ t : Λ, ω' (z t) = 1)
    (T0 : Set Z) (hT0_comp : IsCompact T0)
    (hcov : ∀ a : Z, ∃ (b c : Z) (t : Λ), ratZ b ∧ c ∈ T0 ∧ a = b * c * z t) :
    ∃ M : ℕ, 0 < M ∧ ∀ a : Z, (ω' a) ^ M = 1 := by
  -- Image of compact `T0` under locally constant `ω'` is finite
  have hfin_im : (ω' '' T0).Finite := by
    let cov : Z → Set Z := fun x => ω' ⁻¹' {ω' x}
    have hopen : ∀ x ∈ T0, IsOpen (cov x) := fun x _ => hω'_loc.isOpen_fiber (ω' x)
    have hsub : T0 ⊆ ⋃ x ∈ T0, cov x := fun x hx => Set.mem_biUnion hx rfl
    obtain ⟨S, _, hS_fin, hS_cov⟩ := hT0_comp.elim_finite_subcover_image hopen hsub
    refine (hS_fin.image ω').subset ?_
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨x, hxS, hcx⟩ := Set.mem_iUnion₂.mp (hS_cov hc)
    have hxeq : ω' c = ω' x := hcx
    rw [hxeq]
    exact ⟨x, hxS, rfl⟩
  have hrange_sub : Set.range ω' ⊆ ω' '' T0 := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨b, c, t, hb, hc, rfl⟩ := hcov a
    refine ⟨c, hc, ?_⟩
    rw [map_mul, map_mul, hω'_rat b hb, hω'_z t, one_mul, mul_one]
  have hrange_fin : (Set.range ω').Finite := hfin_im.subset hrange_sub
  let R : Subgroup ℂˣ := ω'.range
  have hR_fin : Finite R := hrange_fin.to_subtype
  let _ : Fintype R := Fintype.ofFinite R
  refine ⟨Fintype.card R, Fintype.card_pos, fun a => ?_⟩
  let u : R := ⟨ω' a, ⟨a, rfl⟩⟩
  have hpow : u ^ Fintype.card R = 1 := pow_card_eq_one
  exact congrArg Subtype.val hpow

/-- Determinant of a principal `S × S` submatrix of a matrix that is triangular with
respect to an arbitrary key `key : Fin n → ℤ` equals the product of its diagonal entries. -/
theorem submatrix_det_of_preorder_triangular {n : ℕ} {R : Type*} [CommRing R]
    (S : Finset (Fin n)) (key : Fin n → ℤ) (diag : Fin n → R)
    (M : Matrix (Fin n) (Fin n) R)
    (hM : ∀ i j : Fin n, key i ≤ key j → M i j = if i = j then diag i else 0) :
    (M.submatrix (Subtype.val : S → Fin n) Subtype.val).det = ∏ i ∈ S, diag i := by
  rw [Matrix.det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm S)]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq,
      Matrix.submatrix_apply]
    have hdiag : ∀ i : S, M i.val i.val = diag i.val := fun i => by
      simpa using hM i.val i.val le_rfl
    simp_rw [hdiag]
    exact Finset.prod_attach S diag
  · intro π _ hπ1
    have hne : (Finset.univ.filter fun i : S => π i ≠ i).Nonempty := by
      by_contra hempty
      apply hπ1
      apply Equiv.ext
      intro i
      by_contra hi
      exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i₀, hi₀_mem, hi₀_max⟩ :=
      Finset.exists_max_image (Finset.univ.filter fun i : S => π i ≠ i) (fun i : S => key i.val) hne
    have hπi₀_ne : π i₀ ≠ i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hπi₀_mem : π i₀ ∈ Finset.univ.filter (fun i : S => π i ≠ i) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun h => hπi₀_ne (π.injective h)⟩
    have hle : key (π i₀).val ≤ key i₀.val := hi₀_max (π i₀) hπi₀_mem
    have hne_val : (π i₀).val ≠ i₀.val := fun h => hπi₀_ne (Subtype.ext h)
    have hzero : M (π i₀).val i₀.val = 0 := by
      rw [hM (π i₀).val i₀.val hle, ite_eq_right_iff]
      intro h; exact (hne_val h).elim
    have hprod0 : (∏ i : S, M (π i).val i.val) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hzero
    simp only [Matrix.submatrix_apply, hprod0, mul_zero]
  · intro h1; exact (h1 (Finset.mem_univ 1)).elim

/-- Pointwise multiplication by `ψ⁻¹` on `A → ℂ`, as a `ℂ`-linear equivalence. -/
def twistEquiv {A : Type*} [Group A] (ψ : A →* ℂˣ) : (A → ℂ) ≃ₗ[ℂ] (A → ℂ) :=
  { toFun := fun g x => ((ψ x)⁻¹).val * g x
    invFun := fun g x => (ψ x).val * g x
    left_inv := fun g => by
      ext x; simp
    right_inv := fun g => by
      ext x; simp
    map_add' := fun g₁ g₂ => by ext x; simp [mul_add]
    map_smul' := fun c g => by ext x; simp [mul_left_comm] }

lemma tr_twistEquiv {A : Type*} [Group A] (ψ : A →* ℂˣ) (a : A) (g : A → ℂ) :
    tr a (twistEquiv ψ g) = ((ψ a)⁻¹).val • twistEquiv ψ (tr a g) := by
  ext x
  simp only [tr, twistEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, smul_eq_mul, map_mul, mul_inv_rev, Units.val_mul]
  ring

lemma spanA_twistEquiv {A : Type*} [Group A] (ψ : A →* ℂˣ) (f : A → ℂ) :
    spanA (twistEquiv ψ f) = (spanA f).map (twistEquiv ψ).toLinearMap := by
  apply le_antisymm
  · rw [spanA, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    dsimp only
    rw [tr_twistEquiv]
    exact Submodule.smul_mem _ _ ⟨tr a f, Submodule.subset_span ⟨a, rfl⟩, rfl⟩
  · rintro _ ⟨g, hg, rfl⟩
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      dsimp only
      have h1 : twistEquiv ψ (tr a f) = (ψ a).val • tr a (twistEquiv ψ f) := by
        rw [tr_twistEquiv, smul_smul]
        have hu : (ψ a).val * ((ψ a)⁻¹).val = 1 := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
        rw [hu, one_smul]
      change twistEquiv ψ (tr a f) ∈ _
      rw [h1]
      exact (spanA (twistEquiv ψ f)).smul_mem _ (Submodule.subset_span ⟨a, rfl⟩)
    | zero =>
      rw [map_zero]; exact (spanA _).zero_mem
    | add x y _ _ hx hy =>
      rw [map_add]; exact (spanA _).add_mem hx hy
    | smul c x _ hx =>
      rw [map_smul]; exact (spanA _).smul_mem c hx

lemma twist_isLocallyConstant {A : Type*} [Group A] [TopologicalSpace A]
    (ψ : A →* ℂˣ) (hψ_loc : IsLocallyConstant ψ)
    (g : A → ℂ) (hg_loc : IsLocallyConstant (fun a : A => tr a g)) :
    IsLocallyConstant (fun a : A => tr a (twistEquiv ψ g)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  have h1 := (IsLocallyConstant.iff_eventually_eq (f := ψ)).mp hψ_loc a
  have h2 := (IsLocallyConstant.iff_eventually_eq (f := fun a : A => tr a g)).mp hg_loc a
  filter_upwards [h1, h2] with b hb1 hb2
  rw [tr_twistEquiv, tr_twistEquiv, hb1, hb2]

lemma twist_admissible {A : Type*} [Group A] [TopologicalSpace A]
    (ψ : A →* ℂˣ) (hψ_loc : IsLocallyConstant ψ)
    (f : A → ℂ)
    (hadm : ∀ J : Subgroup A, IsOpen (J : Set A) →
      ∃ Y : Submodule ℂ (A → ℂ), FiniteDimensional ℂ Y ∧
        ∀ g ∈ spanA f, (∀ j ∈ J, tr j g = g) → g ∈ Y) :
    ∀ J : Subgroup A, IsOpen (J : Set A) →
      ∃ Y' : Submodule ℂ (A → ℂ), FiniteDimensional ℂ Y' ∧
        ∀ g' ∈ spanA (twistEquiv ψ f), (∀ j ∈ J, tr j g' = g') → g' ∈ Y' := by
  intro J hJ_open
  let J' : Subgroup A := J ⊓ ψ.ker
  have hJ'_open : IsOpen (J' : Set A) := hJ_open.inter (hψ_loc.isOpen_fiber 1)
  obtain ⟨Y, hY_fd, hY_mem⟩ := hadm J' hJ'_open
  refine ⟨Y.map (twistEquiv ψ).toLinearMap, inferInstance, fun g' hg' hfix => ?_⟩
  rw [spanA_twistEquiv] at hg'
  obtain ⟨g, hg, rfl⟩ := hg'
  refine ⟨g, hY_mem g hg fun j hj => ?_, rfl⟩
  have hjJ : j ∈ J := hj.1
  have hjker : ψ j = 1 := hj.2
  have h1 : tr j (twistEquiv ψ g) = twistEquiv ψ g := hfix j hjJ
  rw [tr_twistEquiv, hjker, inv_one, Units.val_one, one_smul] at h1
  exact (twistEquiv ψ).injective h1

end SchurAndTwist

end
end V4RFCC
