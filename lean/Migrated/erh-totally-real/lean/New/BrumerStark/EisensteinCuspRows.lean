import DedekindZetaZeroFree.Theta.RayClasses.WeightedIdealBlocks

/-!
# The cusp change of lattice in the Hilbert Eisenstein sum

Dasgupta–Kakde, *On constant terms of Eisenstein series*, (37)–(39), for
the pair of characters (ψ,1). Write D = (tλ 𝔡)⁻¹. A cusp column (α,γ)
has content B = (α) + (γ)D. There is a determinant-one completion over
the prescribed fractional ideals. Its right action gives the change of
variables in (38), also on the sublattice of congruences in (36).
-/

noncomputable section
open scoped NumberField nonZeroDivisors Classical
open FractionalIdeal DedekindZetaZeroFree.Hecke.Theta

namespace New.BrumerStark.EisensteinCusp

variable {F : Type} [Field F] [NumberField F]
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F
local notation "pr" => spanSingleton (𝓞 F)⁰

/-- DK's fractional ideal b_A for the period ideal D = (tλ 𝔡)⁻¹. -/
def content (D : FIˣ) (α γ : F) : FI := pr α + pr γ * D.val

private theorem content_ne_zero (D : FIˣ) {α γ : F} (h : α ≠ 0 ∨ γ ≠ 0) :
    content D α γ ≠ 0 := by
  intro hz
  have hu : pr α ⊔ (pr γ * D.val) = 0 := hz
  have ha : pr α = 0 := le_bot_iff.mp (le_sup_left.trans hu.le)
  have hg : pr γ * D.val = 0 := le_bot_iff.mp (le_sup_right.trans hu.le)
  exact h.elim (fun hα ↦ hα (spanSingleton_eq_zero_iff.mp ha))
    (fun hγ ↦ hγ (spanSingleton_eq_zero_iff.mp ((mul_eq_zero.mp hg).resolve_right D.ne_zero)))

def contentUnit (D : FIˣ) (α γ : F) (h : α ≠ 0 ∨ γ ≠ 0) : FIˣ :=
  Units.mk0 (content D α γ) (content_ne_zero D h)

private theorem alpha_mem_content (D : FIˣ) {α γ : F} (h : α ≠ 0 ∨ γ ≠ 0) :
    α ∈ (contentUnit D α γ h).val :=
  (le_sup_left : pr α ≤ pr α ⊔ pr γ * D.val) (mem_spanSingleton_self _ _)

private theorem gamma_mem_content (D : FIˣ) {α γ : F} (h : α ≠ 0 ∨ γ ≠ 0) :
    γ ∈ (contentUnit D α γ h / D).val := by
  apply spanSingleton_le_iff_mem.mp
  rw [Units.val_div_eq_div_val]
  change pr γ ≤ content D α γ / D.val
  exact (FractionalIdeal.le_div_iff_mul_le D.ne_zero).mpr (le_sup_right : pr γ * D.val ≤ pr α ⊔ _)

/-- Equation (37). No principal-class choice is needed for the second column. -/
theorem exists_completion (D : FIˣ) {α γ : F} (h : α ≠ 0 ∨ γ ≠ 0) :
    ∃ β ∈ (D / contentUnit D α γ h).val,
      ∃ δ ∈ ((contentUnit D α γ h)⁻¹).val, α * δ - β * γ = 1 := by
  have h1 : (1 : F) ∈ (pr α * ((contentUnit D α γ h)⁻¹).val + pr γ * (D / contentUnit D α γ h).val) := by
    have he : pr α * ((contentUnit D α γ h)⁻¹).val + pr γ * (D / contentUnit D α γ h).val = 1 := by
      rw [Units.val_inv_eq_inv_val, Units.val_div_eq_div_val]
      rw [div_eq_mul_inv, ← mul_assoc, ← add_mul]
      exact mul_inv_cancel₀ (content_ne_zero D h)
    rw [he]
    exact one_mem_one _
  obtain ⟨x, hx, y, hy, he⟩ := (mem_add _ _ _).mp h1
  obtain ⟨δ, hδ, rfl⟩ := mem_singleton_mul.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_singleton_mul.mp hy
  exact ⟨-b, (D / contentUnit D α γ h).val.val.neg_mem hb, δ, hδ, by linear_combination he⟩

omit [NumberField F] in
private theorem pair_mem {I J : FIˣ} {x y : F} (hx : x ∈ I.val) (hy : y ∈ J.val) :
    x * y ∈ (I*J).val := FractionalIdeal.mul_mem_mul hx hy

omit [NumberField F] in
private theorem pair_mem_eq {I J K : FIˣ} {x y : F} (hk : I * J = K)
    (hx : x ∈ I.val) (hy : y ∈ J.val) : x * y ∈ K.val := by
  subst K
  exact pair_mem hx hy

/-- A determinant-one cusp matrix gives the two lattices in (38), in the
order of (35). Setting r to the congruence lattice gives its restriction
in (36), with the very same matrix. -/
def rowEquiv (D : FIˣ) {α γ : F} (h : α ≠ 0 ∨ γ ≠ 0) (r : FIˣ) {β δ : F}
    (hb : β ∈ (D / contentUnit D α γ h).val)
    (hd : δ ∈ ((contentUnit D α γ h)⁻¹).val)
    (hdet : α * δ - β * γ = 1) :
    (r.val × (r * D).val) ≃ ((r * contentUnit D α γ h).val × (r * D / contentUnit D α γ h).val) := by
  let B := contentUnit D α γ h
  exact {
    toFun x := (⟨x.1.val * α + x.2.val * γ, by
      apply (r * B).val.val.add_mem (pair_mem x.1.property (alpha_mem_content D h))
      have he : (r * D) * (B / D) = r * B := by
        simp [div_eq_mul_inv, mul_comm B D⁻¹, mul_assoc]
      exact pair_mem_eq he x.2.property (gamma_mem_content D h)⟩,
      ⟨x.1.val * β + x.2.val * δ, by
        apply (r * D / B).val.val.add_mem
        · have he : r * (D / B) = r * D / B := by
            simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
          exact pair_mem_eq he x.1.property hb
        · exact pair_mem x.2.property hd⟩)
    invFun x := (⟨x.1.val * δ - x.2.val * γ, by
      apply r.val.val.sub_mem
      · have he : (r * B) * B⁻¹ = r := by simp [mul_assoc]
        exact pair_mem_eq he x.1.property hd
      · have he : (r * D / B) * (B / D) = r := by
            simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
        exact pair_mem_eq he x.2.property (gamma_mem_content D h)⟩,
      ⟨x.2.val * α - x.1.val * β, by
        apply (r * D).val.val.sub_mem
        · have he : (r * D / B) * B = r * D := by
            simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
          exact pair_mem_eq he x.2.property (alpha_mem_content D h)
        · have he : (r * B) * (D / B) = r * D := by
            simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
          exact pair_mem_eq he x.1.property hb⟩)
    left_inv x := by
      apply Prod.ext <;> apply Subtype.ext
      · change (_ + _) * δ - (_ + _) * γ = _
        linear_combination x.1.val * hdet
      · change (_ + _) * α - (_ + _) * β = _
        linear_combination x.2.val * hdet
    right_inv x := by
      apply Prod.ext <;> apply Subtype.ext
      · change (_ - _) * α + (_ - _) * γ = _
        linear_combination x.1.val * hdet
      · change (_ - _) * β + (_ - _) * δ = _
        linear_combination x.2.val * hdet }

/-- The normalized integral ideal c_A = (γ)D/b_A. -/
def cuspIdeal (D : FIˣ) {α γ : F} (h : α ≠ 0 ∨ γ ≠ 0) : Ideal (𝓞 F) :=
  integralElementIdeal (contentUnit D α γ h / D) ⟨γ, gamma_mem_content D h⟩

/-- On the horizontal row (0,v), the first original coordinate is −vγ. -/
def horizontalFirst (D : FIˣ) {α γ : F} (h : α ≠ 0 ∨ γ ≠ 0) (r : FIˣ)
    (v : (r * D / contentUnit D α γ h).val) : r.val := by
  have he : (r * D / contentUnit D α γ h) * (contentUnit D α γ h / D) = r := by
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  exact ⟨-(v.val * γ), r.val.val.neg_mem (pair_mem_eq he v.property (gamma_mem_content D h))⟩

/-- The first ideal on a horizontal row is the product of the cusp ideal and
its integral Dirichlet-series index. The zero-coordinate case here is an
identity of ideals; the special character convention in (30) is separate. -/
theorem horizontal_ideal (D : FIˣ) {α γ : F} (h : α ≠ 0 ∨ γ ≠ 0) (r : FIˣ)
    (v : (r * D / contentUnit D α γ h).val) :
    integralElementIdeal r (horizontalFirst D h r v) =
      cuspIdeal D h * integralElementIdeal (r * D / contentUnit D α γ h) v := by
  have he : (r*D/(contentUnit D α γ h))*((contentUnit D α γ h)/D) = r := by simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  apply FractionalIdeal.coeIdeal_injective (K := F)
  dsimp only
  rw [FractionalIdeal.coeIdeal_mul, cuspIdeal, integralElementIdeal_coe, integralElementIdeal_coe,
    integralElementIdeal_coe]
  change pr (-(v.val * γ)) * r.val⁻¹ = _
  have hneg (a : F) : pr (-a) = pr a := by
    apply le_antisymm <;> apply spanSingleton_le_iff_mem.mpr
    · exact (pr a).val.neg_mem (mem_spanSingleton_self _ _)
    · have ha : - -a ∈ pr (-a) := (pr (-a)).val.neg_mem (mem_spanSingleton_self _ _)
      rwa [neg_neg] at ha
  rw [hneg, map_mul]
  have hi : r.val⁻¹ = (r*D/contentUnit D α γ h).val⁻¹ * (contentUnit D α γ h/D).val⁻¹ := by
    rw [← mul_inv, ← Units.val_mul, he]
  rw [hi]
  dsimp only
  ac_rfl

end New.BrumerStark.EisensteinCusp
