
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.LLCLocalFactors
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.BigOperators.Group.Finset.Basic



/-!
# Twist conductors and unramified signs on filtered multiplicative groups

Index units by 0 and principal units by 1. The only norm assumption used
below is surjectivity between corresponding principal-unit layers. Unit
representatives and additive weights enter the finite Gauss sum explicitly.
-/


noncomputable section
namespace LanglandsGaloisGeo.LLCGL2Hitchin.DepthZero

structure Filtration (F : Type*) [CommGroup F] where
  units : ℕ → Subgroup F
  decreasing : Antitone units

namespace Filtration

variable {F E K : Type*} [CommGroup F] [CommGroup E] [Field K]
  {U : Filtration F} {V : Filtration E}

def TrivialAt (U : Filtration F) (χ : F →* Kˣ) (n : ℕ) : Prop :=
  ∀ x ∈ U.units n, χ x = 1

def Exact (U : Filtration F) (χ : F →* Kˣ) (n : ℕ) : Prop :=
  U.TrivialAt χ n ∧ ∀ m < n, ¬ U.TrivialAt χ m

theorem exact_of_smooth {χ : F →* Kˣ} (h : ∃ n, U.TrivialAt χ n) :
    ∃ n, U.Exact χ n := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hm => Nat.find_min h hm⟩

theorem TrivialAt.mono {χ : F →* Kˣ} {i j : ℕ} (h : U.TrivialAt χ i) (hij : i ≤ j) :
    U.TrivialAt χ j := fun x hx => h x (U.decreasing hij hx)

theorem exact_succ {χ : F →* Kˣ} {n : ℕ}
    (h : U.TrivialAt χ (n + 1)) (h' : ¬ U.TrivialAt χ n) :
    U.Exact χ (n + 1) :=
  ⟨h, fun _ hm ht => h' (ht.mono (Nat.le_of_lt_succ hm))⟩

theorem high_twist {χ η : F →* Kˣ} (hχ : U.TrivialAt χ 1) {m : ℕ}
    (hη : U.Exact η m) (hm : 2 ≤ m) : U.Exact (χ * η) m := by
  have h (n : ℕ) (hn : 1 ≤ n) : U.TrivialAt (χ * η) n ↔ U.TrivialAt η n := by
    unfold TrivialAt
    exact forall_congr' fun x => forall_congr' fun hx => by
      rw [MonoidHom.mul_apply, hχ.mono hn x hx, one_mul]
  refine ⟨(h m (by omega)).mpr hη.1, fun n hn ha => ?_⟩
  exact hη.2 (m-1) (by omega) ((h (m-1) (by omega)).mp (ha.mono (by omega)))

def PrincipalNorm (V : Filtration E) (U : Filtration F) (N : E →* F) : Prop :=
  ∀ n, 1 ≤ n → (V.units n).map N = U.units n

variable {N : E →* F}

theorem PrincipalNorm.pull (hn : V.PrincipalNorm U N) (η : F →* Kˣ) {m : ℕ}
    (hm : 1 ≤ m) : V.TrivialAt (η.comp N) m ↔ U.TrivialAt η m := by
  unfold TrivialAt
  rw [← hn m hm]
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx
  · exact fun h x hx => h _ ⟨x, hx, rfl⟩

theorem PrincipalNorm.high (hn : V.PrincipalNorm U N) {η : F →* Kˣ} {m : ℕ}
    (hη : U.Exact η m) (hm : 2 ≤ m) : V.Exact (η.comp N) m := by
  refine ⟨(hn.pull η (by omega : 1 ≤ m)).mpr hη.1, fun n hi h => ?_⟩
  exact hη.2 (m-1) (by omega)
    ((hn.pull η (by omega : 1 ≤ m-1)).mp (h.mono (by omega)))

/-- Nontriviality on a norm fiber obstructs cancellation under any tame twist. -/
theorem regular_twist {θ : E →* Kˣ} (hθ : V.TrivialAt θ 1)
    (hr : ∃ x ∈ V.units 0, ∃ y ∈ V.units 0, N x = N y ∧ θ x ≠ θ y)
    (hn : V.PrincipalNorm U N) {η : F →* Kˣ} {m : ℕ}
    (hη : U.Exact η m) : V.Exact (θ * η.comp N) (max 1 m) := by
  by_cases hm : 2 ≤ m
  · rw [max_eq_right (by omega : 1 ≤ m)]
    exact high_twist hθ (hn.high hη hm) hm
  rw [max_eq_left (by omega : m ≤ 1)]
  apply exact_succ
  · intro x hx
    rw [MonoidHom.mul_apply, hθ x hx, one_mul]
    exact (hn.pull η le_rfl).mpr (hη.1.mono (by omega)) x hx
  · intro h
    obtain ⟨x, hx, y, hy, he, hne⟩ := hr
    have eq := (h x hx).trans (h y hy).symm
    simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, he] at eq
    exact hne (mul_right_cancel eq)

/-- The Tate finite sum at a positive conductor, using a uniformizer,
unit representatives, and the additive weights on those representatives. -/
def finiteTate {ι : Type*} [Fintype ι] (ϖ : E) (x : ι → E) (w : ι → K)
    (χ : E →* Kˣ) (m : ℕ) : K :=
  (χ ϖ).val ^ m * ∑ i, ((χ (x i))⁻¹).val * w i

theorem finiteTate_ur {ι : Type*} [Fintype ι] (ϖ : E) (x : ι → E) (w : ι → K)
    (hx : ∀ i, x i ∈ V.units 0) (χ δ : E →* Kˣ) (hδ : V.TrivialAt δ 0) (m : ℕ) :
    finiteTate ϖ x w (δ * χ) m = (δ ϖ).val ^ m * finiteTate ϖ x w χ m := by
  simp only [finiteTate, MonoidHom.mul_apply, hδ _ (hx _), one_mul,
    Units.val_mul, mul_pow, mul_assoc]

theorem finiteTate_rectifier {ι : Type*} [Fintype ι] (ϖ : E) (x : ι → E) (w : ι → K)
    (hx : ∀ i, x i ∈ V.units 0) (θ δ : E →* Kˣ) (hδ : V.TrivialAt δ 0)
    (hs : δ ϖ = -1) (η : F →* Kˣ) (N : E →* F) (m : ℕ) :
    finiteTate ϖ x w (δ * θ * η.comp N) m =
      (-1 : K) ^ m * finiteTate ϖ x w (θ * η.comp N) m := by
  have eq : δ * θ * η.comp N = δ * (θ * η.comp N) := by
    ext y
    simp only [MonoidHom.mul_apply, mul_assoc]
  rw [eq, finiteTate_ur ϖ x w hx _ δ hδ, hs]
  rfl

/-- Under every finite-conductor twist, the sign exponent is precisely
the conductor of the induced character on the extension. -/
theorem regular_twist_sign {ι : Type*} [Fintype ι] (ϖ : E) (x : ι → E) (w : ι → K)
    (hx : ∀ i, x i ∈ V.units 0) {θ δ : E →* Kˣ} (hθ : V.TrivialAt θ 1)
    (hr : ∃ u ∈ V.units 0, ∃ v ∈ V.units 0, N u = N v ∧ θ u ≠ θ v)
    (hn : V.PrincipalNorm U N) (hδ : V.TrivialAt δ 0) (hs : δ ϖ = -1)
    {η : F →* Kˣ} {m : ℕ} (hη : U.Exact η m) :
    V.Exact (δ * θ * η.comp N) (max 1 m) ∧
    finiteTate ϖ x w (δ * θ * η.comp N) (max 1 m) =
      (-1 : K) ^ max 1 m * finiteTate ϖ x w (θ * η.comp N) (max 1 m) := by
  refine ⟨regular_twist ?_ ?_ hn hη, finiteTate_rectifier ϖ x w hx θ δ hδ hs η N _⟩
  · intro u hu
    rw [MonoidHom.mul_apply, hδ.mono (Nat.zero_le 1) u hu, one_mul, hθ u hu]
  · obtain ⟨u, hu, v, hv, he, hne⟩ := hr
    refine ⟨u, hu, v, hv, he, ?_⟩
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, hδ _ hu, hδ _ hv, one_mul, one_mul]
    exact hne

end Filtration
end LanglandsGaloisGeo.LLCGL2Hitchin.DepthZero
