
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HerbrandWD.TensorSwan
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Equal jumps need not survive tensor product. We use the faithful complex
character of the cyclic group μ_p and its inverse, with unit weights. -/


noncomputable section
namespace LFInfra.HerbrandWD
namespace Swan

open scoped TensorProduct

variable {G : Type*} [Group G]

def plateau (G : Type*) [Group G] (b : ℕ) : Steps G where
  length := b
  level i := if i < b then ⊤ else ⊥
  anti i j hij := by
    by_cases h : j < b
    · simp [h, hij.trans_lt h]
    · simp [h]
  normal i := by split <;> infer_instance
  tail i h := ite_eq_right (not_lt.mpr h)
  weight _ := 1
  pos _ := one_pos

def line (χ : G →* ℂˣ) : Representation ℂ G ℂ where
  toFun g := LinearMap.mul ℂ ℂ (χ g : ℂ)
  map_one' := by apply LinearMap.ext; intro x; simp
  map_mul' x y := by
    apply LinearMap.ext
    intro z
    simp [mul_apply_eq_comp, mul_assoc]

theorem line_jump {χ : G →* ℂˣ} (hχ : χ ≠ 1) (b : ℕ) : Single (line χ) (plateau G b) b := by
  constructor
  · intro i hi
    apply bot_unique
    intro z hz
    rw [Submodule.mem_bot]
    by_contra hz'
    apply hχ
    apply MonoidHom.ext
    intro g
    apply Units.ext
    apply mul_right_cancel₀ hz'
    have hg := (mem_fixed _).mp hz g (by simp [plateau, hi])
    change (χ g : ℂ) * z = z at hg
    simpa using hg
  · intro i hi
    rw [(plateau G b).tail i hi, full_bot]

theorem line_sw {χ : G →* ℂˣ} (hχ : χ ≠ 1) (b : ℕ) :
    sw (line χ) (plateau G b) = (b : ℚ) := by
  rw [sw_single _ _ (line_jump hχ b)]
  simp only [plateau, Module.finrank_self, Nat.cast_one, mul_one]
  rw [Finset.sum_congr (s₂ := Finset.range b) (g := fun _ => (1 : ℚ)) rfl
    (fun i hi => ite_eq_left (Finset.mem_range.mp hi))]
  simp

theorem inverse_trivial (χ : G →* ℂˣ) (H : Subgroup G) :
    fixed ((line χ).tprod (line χ⁻¹)) H = ⊤ := by
  rw [full_iff]
  intro g _ z
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [Representation.tprod_apply, TensorProduct.map_tmul]
    change ((χ g : ℂ) • x) ⊗ₜ[ℂ] ((↑((χ g)⁻¹) : ℂ) • y) = _
    rw [TensorProduct.smul_tmul, smul_smul, Units.mul_inv, one_smul]
  | add x y hx hy => rw [map_add, hx, hy]

abbrev Cp (p : ℕ) := ↥(rootsOfUnity p ℂ)

def character (p : ℕ) : Cp p →* ℂˣ := (rootsOfUnity p ℂ).subtype

theorem cyclic_order (p : ℕ) [NeZero p] : IsCyclic (Cp p) ∧ Nat.card (Cp p) = p :=
  ⟨rootsOfUnity.isCyclic _ _, Complex.card_rootsOfUnity p⟩

theorem faithful_nontrivial {p : ℕ} (hp : 1 < p) : character p ≠ 1 := by
  let : NeZero p := ⟨by omega⟩
  let : Nontrivial (Cp p) := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [(cyclic_order p).2]
    exact hp)
  obtain ⟨g, hg⟩ := exists_ne (1 : Cp p)
  intro he
  apply hg
  exact Subtype.ext (congrArg (fun f : Cp p →* ℂˣ => f g) he)

/-- Works for every order p > 1, in particular for every prime. -/
theorem same_jump {p b : ℕ} (hp : 1 < p) (hb : 0 < b) :
    let χ := character p
    let S := plateau (Cp p) b
    Single (line χ) S b ∧ Single (line χ⁻¹) S b ∧
    sw (line χ) S = b ∧ sw (line χ⁻¹) S = b ∧
    sw ((line χ).tprod (line χ⁻¹)) S = 0 ∧
    (0 : ℚ) < b ∧ (b : ℚ) = max (sw (line χ) S) (sw (line χ⁻¹) S) := by
  have h := faithful_nontrivial hp
  have h' : (character p)⁻¹ ≠ 1 := by
    intro hi
    apply h
    apply MonoidHom.ext
    intro g
    exact inv_eq_one.mp (show (character p g)⁻¹ = 1 from DFunLike.congr_fun hi g)
  refine ⟨line_jump h b, line_jump h' b, line_sw h b, line_sw h' b,
    sw_full _ _ (fun _ => inverse_trivial _ _), by exact_mod_cast hb, ?_⟩
  rw [line_sw h, line_sw h', max_self]

end Swan
end LFInfra.HerbrandWD
