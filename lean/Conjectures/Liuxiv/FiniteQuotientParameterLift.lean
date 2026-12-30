import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Finite degree twists and reconstruction of a parameter

Jihao Liu, liuxiv:2612.0205v1, Theorem 4.1, pp. 20, 23.
For v2 see Proposition 2.6, Steps 2–3 (p. 17), for the finite abelianized
image, and the finite cocycle and twisting argument on pp. 24–25.
This file concerns group homomorphisms. It does not construct an extension
of a continuous Weil parameter to a fundamental group.
-/

namespace Liuxiv.FiniteQuotientParameterLift

section Twist

variable {W Q : Type*} [Group W] [Group Q]

/-- Remove the degree part, retaining the original geometric image. -/
def finiteTwistHom (d : W →* Multiplicative ℤ) (B : W →* Q)
    (z : Q) (hz : ∀ w : W, Commute z (B w)) : W →* Q :=
  MonoidHom.mk' (fun w => z ^ (-(d w).toAdd) * B w) (by
    intro u v
    rw [map_mul d, toAdd_mul, neg_add, zpow_add, map_mul B]
    exact ((hz u).zpow_left _).mul_mul_mul_comm _ _)

theorem finiteTwistHom_eq_on_ker (d : W →* Multiplicative ℤ) (B : W →* Q)
    (z : Q) (hz : ∀ w : W, Commute z (B w)) {w : W} (hw : w ∈ d.ker) :
    finiteTwistHom d B z hz w = B w := by
  change z ^ (-(d w).toAdd) * B w = B w
  rw [MonoidHom.mem_ker.mp hw, toAdd_one, neg_zero, zpow_zero, one_mul]

theorem finiteTwistHom_phi_pow (d : W →* Multiplicative ℤ) (B : W →* Q)
    (z : Q) (hz : ∀ w : W, Commute z (B w)) (φ : W) (hφ : (d φ).toAdd = 1)
    {m : ℕ} (hzm : z ^ m = B φ ^ m) :
    finiteTwistHom d B z hz φ ^ m = 1 := by
  change (z ^ (-(d φ).toAdd) * B φ) ^ m = 1
  rw [hφ, zpow_neg_one, (hz φ).inv_left.mul_pow, inv_pow, hzm, inv_mul_cancel]

theorem finiteTwistHom_conj_eq (d : W →* Multiplicative ℤ) (B : W →* Q)
    (z : Q) (hz : ∀ w : W, Commute z (B w)) {x : Q} (hx : Commute z x) (w : W) :
    finiteTwistHom d B z hz w * x * (finiteTwistHom d B z hz w)⁻¹ =
      B w * x * (B w)⁻¹ := by
  let n := -(d w).toAdd
  change z ^ n * B w * x * (z ^ n * B w)⁻¹ = _
  have h := (((hz w).mul_right hx).mul_right (hz w).inv_right).zpow_left n
  rw [mul_inv_rev, ← mul_assoc, mul_assoc (z ^ n) (B w) x,
    mul_assoc (z ^ n) (B w * x) (B w)⁻¹, h.eq, mul_inv_cancel_right]

/-- Euclidean remainder also accounts for elements of negative degree. -/
theorem powerRepresentative {x : Q} {m : ℕ} (hm : 0 < m)
    (hx : x ^ m = 1) (n : ℤ) : ∃ j : Fin m, x ^ j.val = x ^ n := by
  have hp : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  have hn := Int.emod_nonneg n hp.ne'
  refine ⟨⟨(Int.emod n (m : ℤ)).toNat, (Int.toNat_lt hn).mpr (Int.emod_lt_of_pos n hp)⟩, ?_⟩
  change x ^ (Int.emod n (m : ℤ)).toNat = x ^ n
  have hrem : ((Int.emod n (m : ℤ)).toNat : ℤ) = Int.emod n (m : ℤ) := Int.toNat_of_nonneg hn
  rw [← zpow_natCast, hrem]
  calc
    x ^ (Int.emod n (m : ℤ)) = x ^ (Int.emod n (m : ℤ) + (m : ℤ) * (n / (m : ℤ))) := by
      rw [zpow_add, zpow_mul, zpow_natCast, hx, one_zpow, mul_one]
    _ = x ^ n := by
      rw [show Int.emod n (m : ℤ) + (m : ℤ) * (n / (m : ℤ)) = n from Int.emod_add_mul_ediv _ _]

/-- Cover the entire image by right translates of the geometric image.
The map need not be injective, and no quotient of the target group is used. -/
theorem finite_and_card_le_range_finiteTwistHom
    (d : W →* Multiplicative ℤ) (B : W →* Q) (z : Q)
    (hz : ∀ w : W, Commute z (B w)) (φ : W) (hφ : (d φ).toAdd = 1)
    {m : ℕ} (hm : 0 < m) (hzm : z ^ m = B φ ^ m)
    (hker_fin : Finite ↥(d.ker.map B)) :
    Finite ↥(finiteTwistHom d B z hz).range ∧
      Nat.card ↥(finiteTwistHom d B z hz).range ≤ m * Nat.card ↥(d.ker.map B) := by
  let ψ := finiteTwistHom d B z hz
  have hgeom {u : W} (hu : u ∈ d.ker) : ψ u = B u :=
    finiteTwistHom_eq_on_ker d B z hz hu
  have hpow : ψ φ ^ m = 1 := finiteTwistHom_phi_pow d B z hz φ hφ hzm
  let cover : Fin m × ↥(d.ker.map B) → ↥ψ.range := fun p =>
    ⟨p.2.val * ψ φ ^ p.1.val, by
      refine ψ.range.mul_mem ?_ (ψ.range.pow_mem (MonoidHom.mem_range.mpr ⟨φ, rfl⟩) _)
      obtain ⟨u, hu, he⟩ := Subgroup.mem_map.mp p.2.property
      exact MonoidHom.mem_range.mpr ⟨u, (hgeom hu).trans he⟩⟩
  have onto : Function.Surjective cover := by
    rintro ⟨y, hy⟩
    obtain ⟨w, rfl⟩ := MonoidHom.mem_range.mp hy
    let n := (d w).toAdd
    let u := w / φ ^ n
    have hu : u ∈ d.ker := by
      change w / φ ^ (d w).toAdd ∈ d.ker
      rw [MonoidHom.mem_ker, map_div, div_eq_one]
      apply Multiplicative.toAdd.injective
      rw [map_zpow, Int.toAdd_zpow, hφ, one_mul]
    obtain ⟨j, hj⟩ := powerRepresentative hm hpow n
    refine ⟨(j, ⟨B u, Subgroup.mem_map.mpr ⟨u, hu, rfl⟩⟩), ?_⟩
    apply Subtype.ext
    change B u * ψ φ ^ j.val = ψ w
    rw [← hgeom hu, hj, ← map_zpow, ← map_mul, show u * φ ^ n = w from div_mul_cancel _ _]
  have hfin : Finite ↥(d.ker.map B) := hker_fin
  refine ⟨Finite.of_surjective cover onto, ?_⟩
  simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_surjective cover onto

end Twist

section Lift

variable {G H Ω ΔH Γ : Type*} [Group G] [Group H] [Group Ω] [Group ΔH] [Group Γ]

/-- Descent of the component group, with its intertwining cocycle. -/
def liftSemidirectHom (φG : Ω →* MulAut G) (φH : ΔH →* MulAut H)
    (f : G →* H) (pH : Ω →* ΔH) (a₀ : Ω → H)
    (ha₀ : ∀ ω₁ ω₂ : Ω, a₀ (ω₁ * ω₂) = a₀ ω₁ * φH (pH ω₁) (a₀ ω₂))
    (hint : ∀ (ω : Ω) (g : G), a₀ ω * φH (pH ω) (f g) * (a₀ ω)⁻¹ = f (φG ω g)) :
    (G ⋊[φG] Ω) →* (H ⋊[φH] ΔH) :=
  MonoidHom.mk' (fun x => ⟨f x.left * a₀ x.right, pH x.right⟩) (by
    intro x y
    refine SemidirectProduct.ext ?_ (map_mul pH x.right y.right)
    change f (x.left * φG x.right y.left) * a₀ (x.right * y.right) =
      f x.left * a₀ x.right * φH (pH x.right) (f y.left * a₀ y.right)
    rw [map_mul f, ha₀, ← hint, map_mul (φH (pH x.right))]
    simp only [mul_assoc, inv_mul_cancel_left])

/-- Pair the source coordinate with its actual quotient value. -/
def liftedParam (φG : Ω →* MulAut G) (B₀ : Γ →* Ω) (g : Γ → G)
    (hg : ∀ γ₁ γ₂ : Γ, g (γ₁ * γ₂) = g γ₁ * φG (B₀ γ₁) (g γ₂)) :
    Γ →* (G ⋊[φG] Ω) :=
  MonoidHom.mk' (fun γ => ⟨g γ, B₀ γ⟩)
    (fun x y => SemidirectProduct.ext (hg x y) (map_mul B₀ x y))

def baseCompositeParam (φG : Ω →* MulAut G) (φH : ΔH →* MulAut H)
    (f : G →* H) (pH : Ω →* ΔH) (a₀ : Ω → H)
    (ha₀ : ∀ ω₁ ω₂ : Ω, a₀ (ω₁ * ω₂) = a₀ ω₁ * φH (pH ω₁) (a₀ ω₂))
    (hint : ∀ (ω : Ω) (g : G), a₀ ω * φH (pH ω) (f g) * (a₀ ω)⁻¹ = f (φG ω g))
    (B₀ : Γ →* Ω) (g : Γ → G)
    (hg : ∀ γ₁ γ₂ : Γ, g (γ₁ * γ₂) = g γ₁ * φG (B₀ γ₁) (g γ₂)) :
    Γ →* (H ⋊[φH] ΔH) :=
  (liftSemidirectHom φG φH f pH a₀ ha₀ hint).comp (liftedParam φG B₀ g hg)

/-- The intertwiner moves the second factor across the cocycle with an action.
Neither factor is required to be central in the target. -/
theorem commute_twistElem_liftSemidirect (φG : Ω →* MulAut G) (φH : ΔH →* MulAut H)
    (f : G →* H) (pH : Ω →* ΔH) (a₀ : Ω → H)
    (ha₀ : ∀ ω₁ ω₂ : Ω, a₀ (ω₁ * ω₂) = a₀ ω₁ * φH (pH ω₁) (a₀ ω₂))
    (hint : ∀ (ω : Ω) (g : G), a₀ ω * φH (pH ω) (f g) * (a₀ ω)⁻¹ = f (φG ω g))
    (zk : H) (hzk_f : ∀ g : G, Commute zk (f g))
    (hzk_B : ∀ ω : Ω, zk * a₀ ω = a₀ ω * φH (pH ω) zk)
    (c : G) (hc_cent : ∀ g : G, Commute c g) (hc_fix : ∀ ω : Ω, φG ω c = c)
    (x : G ⋊[φG] Ω) :
    Commute (SemidirectProduct.inl (zk * f c))
      (liftSemidirectHom φG φH f pH a₀ ha₀ hint x) := by
  have hc (ω : Ω) : f c * a₀ ω = a₀ ω * φH (pH ω) (f c) := by
    have he := hint ω c
    rw [hc_fix ω] at he
    exact (mul_inv_eq_iff_eq_mul.mp he).symm
  have ht (ω : Ω) : zk * f c * a₀ ω = a₀ ω * φH (pH ω) (zk * f c) := by
    rw [mul_assoc, hc, ← mul_assoc, hzk_B, mul_assoc, map_mul]
  have hcomm := (hzk_f x.left).mul_left ((hc_cent x.left).map f)
  apply SemidirectProduct.ext
  · change zk * f c * φH 1 (f x.left * a₀ x.right) =
      f x.left * a₀ x.right * φH (pH x.right) (zk * f c)
    rw [map_one φH, MulAut.one_apply, hcomm.left_comm, ht, mul_assoc]
  · change 1 * pH x.right = pH x.right * 1
    rw [one_mul, mul_one]

/-- Restore the positive degree power in the full semidirect product. -/
def totalTwistedParam (φG : Ω →* MulAut G) (φH : ΔH →* MulAut H)
    (f : G →* H) (pH : Ω →* ΔH) (a₀ : Ω → H)
    (ha₀ : ∀ ω₁ ω₂ : Ω, a₀ (ω₁ * ω₂) = a₀ ω₁ * φH (pH ω₁) (a₀ ω₂))
    (hint : ∀ (ω : Ω) (g : G), a₀ ω * φH (pH ω) (f g) * (a₀ ω)⁻¹ = f (φG ω g))
    (B₀ : Γ →* Ω) (g : Γ → G)
    (hg : ∀ γ₁ γ₂ : Γ, g (γ₁ * γ₂) = g γ₁ * φG (B₀ γ₁) (g γ₂))
    (d : Γ →* Multiplicative ℤ) (zk : H) (hzk_f : ∀ x : G, Commute zk (f x))
    (hzk_B : ∀ ω : Ω, zk * a₀ ω = a₀ ω * φH (pH ω) zk)
    (c : G) (hc_cent : ∀ x : G, Commute c x) (hc_fix : ∀ ω : Ω, φG ω c = c) :
    Γ →* (H ⋊[φH] ΔH) := by
  let t : H ⋊[φH] ΔH := SemidirectProduct.inl (zk * f c)
  let ρ₀ := baseCompositeParam φG φH f pH a₀ ha₀ hint B₀ g hg
  have ht (w : Γ) : Commute t (ρ₀ w) :=
    commute_twistElem_liftSemidirect φG φH f pH a₀ ha₀ hint zk hzk_f hzk_B c hc_cent
      hc_fix (liftedParam φG B₀ g hg w)
  refine MonoidHom.mk' (fun w => t ^ (d w).toAdd * ρ₀ w) ?_
  intro u v
  rw [map_mul d, toAdd_mul, zpow_add, map_mul ρ₀]
  exact ((ht u).zpow_left _).mul_mul_mul_comm _ _

theorem totalTwistedParam_apply (φG : Ω →* MulAut G) (φH : ΔH →* MulAut H)
    (f : G →* H) (pH : Ω →* ΔH) (a₀ : Ω → H)
    (ha₀ : ∀ ω₁ ω₂ : Ω, a₀ (ω₁ * ω₂) = a₀ ω₁ * φH (pH ω₁) (a₀ ω₂))
    (hint : ∀ (ω : Ω) (g : G), a₀ ω * φH (pH ω) (f g) * (a₀ ω)⁻¹ = f (φG ω g))
    (B₀ : Γ →* Ω) (g : Γ → G)
    (hg : ∀ γ₁ γ₂ : Γ, g (γ₁ * γ₂) = g γ₁ * φG (B₀ γ₁) (g γ₂))
    (d : Γ →* Multiplicative ℤ) (zk : H) (hzk_f : ∀ x : G, Commute zk (f x))
    (hzk_B : ∀ ω : Ω, zk * a₀ ω = a₀ ω * φH (pH ω) zk)
    (c : G) (hc_cent : ∀ x : G, Commute c x) (hc_fix : ∀ ω : Ω, φG ω c = c) (w : Γ) :
    totalTwistedParam φG φH f pH a₀ ha₀ hint B₀ g hg d zk hzk_f hzk_B c hc_cent hc_fix w =
      ⟨f (c ^ (d w).toAdd * g w) * (zk ^ (d w).toAdd * a₀ (B₀ w)), pH (B₀ w)⟩ := by
  let n := (d w).toAdd
  change (SemidirectProduct.inl (zk * f c) : H ⋊[φH] ΔH) ^ n *
    (⟨f (g w) * a₀ (B₀ w), pH (B₀ w)⟩ : H ⋊[φH] ΔH) = _
  rw [← map_zpow, (hzk_f c).mul_zpow]
  apply SemidirectProduct.ext
  · change zk ^ n * f c ^ n * φH 1 (f (g w) * a₀ (B₀ w)) =
      f (c ^ n * g w) * (zk ^ n * a₀ (B₀ w))
    have hz := (((hzk_f c).zpow_right n).mul_right (hzk_f (g w))).zpow_left n
    rw [map_one φH, MulAut.one_apply, map_mul f, map_zpow f,
      mul_assoc (zk ^ n), ← mul_assoc (f c ^ n), hz.left_comm]
  · exact one_mul (pH (B₀ w))

theorem totalTwistedParam_on_ker (φG : Ω →* MulAut G) (φH : ΔH →* MulAut H)
    (f : G →* H) (pH : Ω →* ΔH) (a₀ : Ω → H)
    (ha₀ : ∀ ω₁ ω₂ : Ω, a₀ (ω₁ * ω₂) = a₀ ω₁ * φH (pH ω₁) (a₀ ω₂))
    (hint : ∀ (ω : Ω) (g : G), a₀ ω * φH (pH ω) (f g) * (a₀ ω)⁻¹ = f (φG ω g))
    (B₀ : Γ →* Ω) (g : Γ → G)
    (hg : ∀ γ₁ γ₂ : Γ, g (γ₁ * γ₂) = g γ₁ * φG (B₀ γ₁) (g γ₂))
    (d : Γ →* Multiplicative ℤ) (zk : H) (hzk_f : ∀ x : G, Commute zk (f x))
    (hzk_B : ∀ ω : Ω, zk * a₀ ω = a₀ ω * φH (pH ω) zk)
    (c : G) (hc_cent : ∀ x : G, Commute c x) (hc_fix : ∀ ω : Ω, φG ω c = c)
    {w : Γ} (hd : w ∈ d.ker) (hB₀ : w ∈ B₀.ker) :
    totalTwistedParam φG φH f pH a₀ ha₀ hint B₀ g hg d zk hzk_f hzk_B c hc_cent hc_fix w =
      ⟨f (g w), 1⟩ := by
  have ha1 : a₀ 1 = 1 := by
    have he : a₀ 1 * 1 = a₀ 1 * a₀ 1 := by simpa using ha₀ 1 1
    exact (mul_left_cancel he).symm
  rw [totalTwistedParam_apply]
  simp only [MonoidHom.mem_ker.mp hd, MonoidHom.mem_ker.mp hB₀, toAdd_one,
    zpow_zero, one_mul, ha1, mul_one, map_one]

end Lift

end Liuxiv.FiniteQuotientParameterLift
