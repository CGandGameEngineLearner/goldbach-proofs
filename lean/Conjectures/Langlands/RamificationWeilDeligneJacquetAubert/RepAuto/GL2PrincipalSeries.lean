import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.RepAuto.GL2Cosets
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.RepAuto.ParabolicInduction
import Mathlib.Analysis.Complex.Basic
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Unramified complex principal series in the upper Borel convention. -/
noncomputable section
open Matrix ValuativeRel IsNonarchimedeanLocalField WithZero
namespace LFInfra.RepAuto.RankOne

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

variable (F) in
abbrev q := Nat.card 𝓀[F]

lemma q_pos : 0 < q F := Nat.card_pos

variable (F) in
def sqrtQ : ℂˣ :=
  Units.mk0 (Real.sqrt (q F) : ℂ) (by
    have h : 0 < q F := q_pos
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast h)).ne')

lemma sqrtQ_sq : (sqrtQ F : ℂ) ^ 2 = q F := by
  change (Real.sqrt (q F) : ℂ) ^ 2 = q F
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

variable (z₁ z₂ : ℂˣ)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma diagonal_ne (b : B F) : b.val 0 0 ≠ 0 ∧ b.val 1 1 ≠ 0 := by
  have h := b.val.det_ne_zero
  have hb : b.val 1 0 = 0 := b.property
  simpa [det_fin_two, hb] using h

def weight (a d : F) : ℂˣ :=
  (z₁ / sqrtQ F) ^ (-(v F a).log) * (z₂ * sqrtQ F) ^ (-(v F d).log)

variable (F) in
def chi : B F →* ℂˣ where
  toFun b := weight z₁ z₂ (b.val 0 0) (b.val 1 1)
  map_one' := by simp [weight]
  map_mul' b c := by
    have hb : b.val 1 0 = 0 := b.property
    have hc : c.val 1 0 = 0 := c.property
    obtain ⟨hb₀, hb₁⟩ := diagonal_ne b
    obtain ⟨hc₀, hc₁⟩ := diagonal_ne c
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two,
      hb, hc, mul_zero, zero_mul, add_zero, zero_add, weight, map_mul]
    rw [log_mul (by simp [hb₀]) (by simp [hc₀]), log_mul (by simp [hb₁]) (by simp [hc₁]),
      neg_add, neg_add]
    apply Units.ext
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val]
    rw [← neg_add, ← neg_add, neg_add, neg_add, zpow_add₀ (Units.ne_zero _), zpow_add₀ (mul_ne_zero z₂.ne_zero (sqrtQ F).ne_zero)]
    ring

lemma chi_K (b : B F) (hb : b.val ∈ K F) : chi F z₁ z₂ b = 1 := by
  have h := det_K hb
  have ht : b.val 1 0 = 0 := b.property
  rw [det_fin_two, ht, mul_zero, sub_zero, map_mul] at h
  have ha := (integral_iff (b.val 0 0)).mpr (hb.1 0 0)
  have hd := (integral_iff (b.val 1 1)).mpr (hb.1 1 1)
  have ha' := ha.antisymm (h.symm.le.trans (mul_le_of_le_one_right zero_le hd))
  have hd' := hd.antisymm (h.symm.le.trans (mul_le_of_le_one_left zero_le ha))
  change weight z₁ z₂ (b.val 0 0) (b.val 1 1) = _
  simp [weight, ha', hd']

theorem chi_smooth : IsOpen ((chi F z₁ z₂).ker : Set (B F)) :=
  Subgroup.isOpen_mono (H₁ := (K F).comap (B F).subtype)
    (fun b hb => chi_K z₁ z₂ b hb) (open_K.preimage continuous_subtype_val)

variable (F) in
def space : Submodule ℂ (G F → ℂ) :=
  indSpace (B F) (twist (chi F z₁ z₂) (Representation.trivial ℂ (B F) ℂ))
    ⟨K F, compact_K, open_K⟩

variable (F) in
def principal : Representation ℂ (G F) (space F z₁ z₂) :=
  induced (B F) (twist (chi F z₁ z₂) (Representation.trivial ℂ (B F) ℂ))
    ⟨K F, compact_K, open_K⟩

theorem principal_smooth : Smooth (principal F z₁ z₂) := smooth_induced _ _ _

def phi (g : G F) : ℂ := chi F z₁ z₂ (iwasawa g).choose

lemma phi_BK (b : B F) (k : K F) : phi z₁ z₂ (b.val * k.val) = chi F z₁ z₂ b := by
  let g := b.val * k.val
  let c := (iwasawa g).choose
  obtain ⟨u, hu⟩ := (iwasawa g).choose_spec
  have he : (b⁻¹ * c).val = k.val * u.val⁻¹ := by
    change b.val⁻¹ * c.val = _
    exact (inv_mul_eq_iff_eq_mul.mpr (by rw [← mul_assoc]; exact (eq_mul_inv_iff_mul_eq.mpr hu.symm)))
  have h := chi_K z₁ z₂ (b⁻¹ * c) (he.symm ▸ (K F).mul_mem k.property ((K F).inv_mem u.property))
  rw [map_mul, map_inv, inv_mul_eq_one] at h
  exact congrArg Units.val h.symm

lemma phi_B (b : B F) (g : G F) :
    phi z₁ z₂ (b.val * g) = (chi F z₁ z₂ b : ℂ) * phi z₁ z₂ g := by
  obtain ⟨c, k, rfl⟩ := iwasawa g
  rw [← mul_assoc, ← Subgroup.coe_mul, phi_BK, map_mul, Units.val_mul, phi_BK]

lemma phi_K (g : G F) (k : G F) (hk : k ∈ K F) : phi z₁ z₂ (g * k) = phi z₁ z₂ g := by
  obtain ⟨b, u, rfl⟩ := iwasawa g
  rw [mul_assoc, phi_BK z₁ z₂ b u]
  exact phi_BK z₁ z₂ b ⟨u.val * k, (K F).mul_mem u.property hk⟩

lemma phi_one : phi z₁ z₂ (1 : G F) = 1 := by
  simpa using phi_BK z₁ z₂ (1 : B F) 1

variable (F) in
def spherical : space F z₁ z₂ :=
  ⟨phi z₁ z₂, phi_B z₁ z₂, K F, compact_K, open_K, fun k hk g => phi_K _ _ g k hk⟩

variable (F) in
abbrev fixed := Representation.invariants ((principal F z₁ z₂).comp (K F).subtype)

lemma spherical_fixed : spherical F z₁ z₂ ∈ fixed F z₁ z₂ :=
  fun k => Subtype.ext (funext fun g => phi_K _ _ g k.val k.property)

lemma fixed_formula (f : space F z₁ z₂) (hf : f ∈ fixed F z₁ z₂) (g : G F) :
    f.val g = phi z₁ z₂ g * f.val 1 := by
  obtain ⟨b, k, rfl⟩ := iwasawa g
  have he : f.val (b.val * k.val) = (chi F z₁ z₂ b : ℂ) * f.val k.val := f.property.1 b k.val
  have h : f.val (1 * k.val) = f.val 1 := congrArg (fun u : space F z₁ z₂ => u.val 1) (hf k)
  rw [one_mul] at h
  rw [he, h, phi_BK]

variable (F) in
def evalFixed : fixed F z₁ z₂ ≃ₗ[ℂ] ℂ where
  toFun f := f.val.val 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := ⟨c • spherical F z₁ z₂, (fixed F z₁ z₂).smul_mem c (spherical_fixed _ _)⟩
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact (mul_comm _ _).trans (fixed_formula _ _ _ f.property g).symm
  right_inv c := by
    change c * phi z₁ z₂ (1 : G F) = c
    rw [phi_one, mul_one]

theorem fixed_finrank : Module.finrank ℂ (fixed F z₁ z₂) = 1 :=
  (evalFixed F z₁ z₂).finrank_eq.trans (Module.finrank_self ℂ)

lemma phi_triangular (g : G F) (h : g 1 0 = 0) :
    phi z₁ z₂ g = weight z₁ z₂ (g 0 0) (g 1 1) := by
  have he := phi_BK z₁ z₂ (⟨g, h⟩ : B F) 1
  rw [Subgroup.coe_one, mul_one] at he
  exact he

variable (p : Uniformizer F)

lemma phi_affine (r : 𝓀[F]) : phi z₁ z₂ (rep p (some r)) = (z₁ : ℂ) / sqrtQ F := by
  have he : (rep p (some r)).val = !![(p.unit : F), (lift r : F); 0, 1] := by
    change (!![1, (lift r : F); 0, 1] * !![(p.unit : F), 0; 0, 1]) = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [phi_triangular _ _ _ (by rw [he]; rfl), he]
  simp [weight, p.value, Units.val_div_eq_div_val]

lemma phi_infinity : phi z₁ z₂ (rep p none) = (z₂ : ℂ) * sqrtQ F := by
  have he : (rep p none * swap F).val = !![1, 0; 0, (p.unit : F)] := by
    change ((!![0, 1; 1, 0] : Mat F) * !![(p.unit : F), 0; 0, 1] * !![0, 1; 1, 0]) = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [← phi_K _ _ _ _ swap_K, phi_triangular _ _ _ (by rw [he]; rfl), he]
  simp [weight, p.value]

/-- Counting each right coset with mass one. -/
def hecke : Module.End ℂ (space F z₁ z₂) :=
  let := Fintype.ofFinite 𝓀[F]
  ∑ i : Option 𝓀[F], principal F z₁ z₂ (rep p i)

lemma hecke_apply (f : space F z₁ z₂) (g : G F) :
    (hecke z₁ z₂ p f).val g =
      (let := Fintype.ofFinite 𝓀[F]
       ∑ i : Option 𝓀[F], f.val (g * rep p i)) := by
  let := Fintype.ofFinite 𝓀[F]
  let e : space F z₁ z₂ →ₗ[ℂ] ℂ := (LinearMap.proj g).comp (space F z₁ z₂).subtype
  change e ((∑ i : Option 𝓀[F], principal F z₁ z₂ (rep p i)) f) = _
  rw [LinearMap.sum_apply, map_sum]
  rfl

lemma hecke_fixed (f : space F z₁ z₂) (hf : f ∈ fixed F z₁ z₂) :
    hecke z₁ z₂ p f ∈ fixed F z₁ z₂ := by
  let := Fintype.ofFinite 𝓀[F]
  intro k
  apply Subtype.ext
  funext g
  change (hecke z₁ z₂ p f).val (g * k.val) = (hecke z₁ z₂ p f).val g
  obtain ⟨e, he⟩ := permute p k
  rw [hecke_apply, hecke_apply]
  refine Eq.trans ?_ (Equiv.sum_comp e (fun i => f.val (g * rep p i)))
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨a, ha, ha'⟩ := he i
  rw [mul_assoc, ha', ← mul_assoc]
  exact congrArg (fun u : space F z₁ z₂ => u.val (g * rep p (e i))) (hf ⟨a, ha⟩)

lemma hecke_one : (hecke z₁ z₂ p (spherical F z₁ z₂)).val 1 =
    (sqrtQ F : ℂ) * ((z₁ : ℂ) + z₂) := by
  let := Fintype.ofFinite 𝓀[F]
  rw [hecke_apply]
  change (∑ i : Option 𝓀[F], phi z₁ z₂ (1 * rep p i)) = _
  simp only [one_mul, Fintype.sum_option, phi_infinity, phi_affine, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  change (z₂ : ℂ) * sqrtQ F + (q F : ℂ) * ((z₁ : ℂ) / sqrtQ F) = _
  rw [← sqrtQ_sq]
  field_simp
  ring

theorem hecke_eigenvalue : hecke z₁ z₂ p (spherical F z₁ z₂) =
    ((Real.sqrt (q F) : ℂ) * ((z₁ : ℂ) + z₂)) • spherical F z₁ z₂ := by
  apply Subtype.ext
  funext g
  rw [fixed_formula _ _ _ (hecke_fixed _ _ p _ (spherical_fixed _ _)), hecke_one]
  exact mul_comm _ _

end LFInfra.RepAuto.RankOne
