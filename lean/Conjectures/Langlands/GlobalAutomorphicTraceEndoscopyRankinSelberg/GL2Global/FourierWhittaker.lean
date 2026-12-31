
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.GL2Global.CompactFourier

/-! The upper unipotent section need only respect the group laws modulo rational
left translations. In particular it need not split the additive adelic quotient. -/
noncomputable section
namespace LanglandsAutomorphic.GL2Global
open MeasureTheory Function

variable {F Q G : Type*} [Field F] [AddCommGroup Q] [TopologicalSpace Q]
  [MeasurableSpace Q] [Group G]

structure Frame (F Q G : Type*) [Field F] [AddCommGroup Q] [TopologicalSpace Q]
    [MeasurableSpace Q] [Group G] (μ : Measure Q) where
  rat : Subgroup G
  n : Q → G
  t : Fˣ → G
  n_zero : n 0 ∈ rat
  n_add : ∀ x y, ∃ γ ∈ rat, n x * n y = γ * n (x + y)
  t_rat : ∀ a, t a ∈ rat
  scale : Fˣ → Q ≃ᵐ Q
  preserves : ∀ a, MeasurePreserving (scale a) μ μ
  conjugate : ∀ a x, ∃ γ ∈ rat, n (scale a x) * t a = γ * (t a * n x)
  dual : Dual F Q
  trivial : dual.char 0 = 0
  pairing : ∀ a x, dual.char 1 (scale a x) = dual.char a.val x

variable {μ : Measure Q} (A : Frame F Q G μ)

def Frame.psi : AddChar Q ℂ := A.dual.char 1

theorem Frame.nontrivial : A.psi ≠ 0 := by
  rw [Frame.psi, ← A.trivial]
  exact A.dual.inj.ne one_ne_zero

def profile (φ : G → ℂ) (g : G) (x : Q) : ℂ := φ (A.n x * g)

def constantTerm (φ : G → ℂ) (g : G) : ℂ := ∫ x, profile A φ g x ∂μ

def whittaker (φ : G → ℂ) (g : G) : ℂ :=
  ∫ x, profile A φ g x * A.psi (-x) ∂μ

def opposite (φ : G → ℂ) (g : G) : ℂ :=
  ∫ x, profile A φ g x * A.psi x ∂μ

structure Cusp (φ : G → ℂ) : Prop where
  left : ∀ γ ∈ A.rat, ∀ g, φ (γ * g) = φ g
  smooth : ∀ g, IsLocallyConstant (profile A φ g)
  vanish : ∀ g, constantTerm A φ g = 0

variable {A} {φ : G → ℂ}

theorem Cusp.translate (h : Cusp A φ) (g : G) (x y : Q) :
    profile A φ (A.n y * g) x = profile A φ g (x + y) := by
  obtain ⟨γ, hγ, e⟩ := A.n_add x y
  unfold profile
  rw [← mul_assoc, e, mul_assoc, h.left γ hγ]

theorem Cusp.diagonal (h : Cusp A φ) (g : G) (a : Fˣ) :
    whittaker A φ (A.t a * g) = fourierCoeff μ A.dual (profile A φ g) a.val := by
  unfold whittaker fourierCoeff
  rw [← (A.preserves a).integral_comp']
  apply integral_congr_ae
  filter_upwards with x
  obtain ⟨γ, hγ, e⟩ := A.conjugate a x
  have hp : A.psi (-(A.scale a x)) = A.dual.char a.val (-x) := by
    rw [AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv, Frame.psi, A.pairing]
  unfold profile
  rw [hp, ← mul_assoc, e, mul_assoc, h.left γ hγ, mul_assoc, h.left _ (A.t_rat a)]

theorem Cusp.zero_mode (h : Cusp A φ) (g : G) :
    fourierCoeff μ A.dual (profile A φ g) 0 = 0 := by
  simpa [fourierCoeff, A.trivial, constantTerm] using h.vanish g

section Translation
variable [MeasurableAdd Q] [μ.IsAddLeftInvariant]

theorem Cusp.equivariant (h : Cusp A φ) (g : G) (y : Q) :
    whittaker A φ (A.n y * g) = A.psi y * whittaker A φ g := by
  unfold whittaker
  simp only [h.translate]
  rw [← integral_add_left_eq_self (μ := μ) (fun x => profile A φ g x * A.psi (-x)) y,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [add_comm x y, mul_left_comm, ← AddChar.map_add_eq_mul]
  simp

theorem Cusp.opposite_equivariant (h : Cusp A φ) (g : G) (y : Q) :
    opposite A φ (A.n y * g) = A.psi (-y) * opposite A φ g := by
  unfold opposite
  simp only [h.translate]
  rw [← integral_add_left_eq_self (μ := μ) (fun x => profile A φ g x * A.psi x) y,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [add_comm x y, mul_left_comm, ← AddChar.map_add_eq_mul]
  simp

end Translation

section Expansion
variable [IsTopologicalAddGroup Q] [CompactSpace Q] [BorelSpace Q] [MeasurableAdd Q]
  [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

theorem Cusp.expansion (h : Cusp A φ) (g : G) :
    (support fun a : Fˣ => whittaker A φ (A.t a * g)).Finite ∧
    HasSum (fun a : Fˣ => whittaker A φ (A.t a * g)) (φ g) := by
  obtain ⟨hfin, hs⟩ := compact_inversion μ A.dual _ (h.smooth g)
  have h0 : profile A φ g 0 = φ g := h.left _ A.n_zero _
  rw [h0] at hs
  have hz (x : F) (hx : x ∉ Set.range (Units.val : Fˣ → F)) :
      fourierCoeff μ A.dual (profile A φ g) x = 0 := by
    by_cases e : x = 0
    · exact e.symm ▸ h.zero_mode g
    · exact (hx ⟨Units.mk0 x e, rfl⟩).elim
  simp_rw [h.diagonal]
  exact ⟨hfin.preimage Units.val_injective.injOn,
    (Units.val_injective.hasSum_iff hz).mpr hs⟩

theorem Cusp.fourier_whittaker (h : Cusp A φ) (g : G) :
    φ g = ∑' a : Fˣ, whittaker A φ (A.t a * g) := (h.expansion g).2.tsum_eq.symm

theorem Cusp.zero_iff (h : Cusp A φ) : φ = 0 ↔ whittaker A φ = 0 := by
  constructor
  · intro hφ
    subst φ
    funext g
    simp [whittaker, profile]
  · intro hw
    funext g
    rw [h.fourier_whittaker g, hw]
    simp

theorem Cusp.generic (h : Cusp A φ) (hφ : φ ≠ 0) :
    ∃ g, whittaker A φ g ≠ 0 :=
  Function.ne_iff.mp (mt h.zero_iff.mpr hφ)

theorem Cusp.injective {φ' : G → ℂ} (h : Cusp A φ) (h' : Cusp A φ')
    (e : whittaker A φ = whittaker A φ') : φ = φ' := by
  funext g
  rw [h.fourier_whittaker g, h'.fourier_whittaker g, e]

end Expansion
end LanglandsAutomorphic.GL2Global
