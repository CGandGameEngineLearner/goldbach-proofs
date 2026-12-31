
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.WhittakerBessel.WhittakerBessel
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The two-dimensional irreducible of S₃. Coordinates (a,b) represent
(a,b,−a−b) in the zero-sum plane. -/


noncomputable section
namespace LFInfra.WhittakerBessel.S3

abbrev Sym := Equiv.Perm (Fin 3)
abbrev Plane := ℂ × ℂ

def s : Sym := Equiv.swap 0 1
def t : Sym := Equiv.swap 1 2

def coord : Fin 3 → Plane →ₗ[ℂ] ℂ :=
  ![LinearMap.fst ℂ ℂ ℂ, LinearMap.snd ℂ ℂ ℂ,
    -(LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ)]

def act (g : Sym) : Module.End ℂ Plane :=
  (coord (g⁻¹ 0)).prod (coord (g⁻¹ 1))

lemma coord_act (g : Sym) (v : Plane) (i : Fin 3) :
    coord i (act g v) = coord (g⁻¹ i) v := by
  fin_cases i
  · rfl
  · rfl
  · have e := Equiv.sum_comp (g⁻¹) (fun k => coord k v)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at e
    change _ + _ + _ = v.1 + v.2 + -(v.1 + v.2) at e
    rw [add_neg_cancel] at e
    exact (neg_eq_of_add_eq_zero_right e)

def standard : Representation ℂ Sym Plane where
  toFun := act
  map_one' := by rfl
  map_mul' g h := by
    refine LinearMap.ext fun v => Prod.ext ?_ ?_
    · exact (coord_act h v (g⁻¹ 0)).symm
    · exact (coord_act h v (g⁻¹ 1)).symm

lemma standard_s (v : Plane) : standard s v = (v.2, v.1) := rfl

lemma standard_t (v : Plane) : standard t v = (v.1, -(v.1 + v.2)) := rfl

def root : Plane := (1, -1)

lemma root_of_distinct (W : Subrepresentation standard) (v : Plane)
    (hv : v ∈ W.toSubmodule) (hd : v.1 ≠ v.2) : root ∈ W.toSubmodule := by
  have h := W.toSubmodule.sub_mem hv (W.apply_mem_toSubmodule s hv)
  have e : v - standard s v = (v.1 - v.2) • root := by
    rw [standard_s]
    ext <;> simp [root]
  rw [e] at h
  simpa only [inv_smul_smul₀ (sub_ne_zero.mpr hd)] using
    W.toSubmodule.smul_mem (v.1 - v.2)⁻¹ h

lemma root_of_nonzero (W : Subrepresentation standard) (h : W.toSubmodule ≠ ⊥) :
    root ∈ W.toSubmodule := by
  obtain ⟨⟨x, y⟩, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  by_cases e : x = y
  · subst y
    apply root_of_distinct W _ (W.apply_mem_toSubmodule t hv)
    rw [standard_t]
    change x ≠ -(x + x)
    intro he
    have hz : (3 : ℂ) * x = 0 := by
      calc
        _ = x + (x + x) := by ring
        _ = 0 := eq_neg_iff_add_eq_zero.mp he
    exact hn (by simp [(mul_eq_zero.mp hz).resolve_left (by norm_num)])
  · exact root_of_distinct W _ hv e

theorem irreducible : Representation.IsIrreducible standard := by
  have : Nontrivial (Subrepresentation standard) :=
    ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ Plane)
      (congrArg Subrepresentation.toSubmodule h)⟩
  refine ⟨fun W => ?_⟩
  by_cases h : W.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective h)
  right
  have h₁ : ((1, 0) : Plane) ∈ W.toSubmodule := by
    have h' := W.apply_mem_toSubmodule t (root_of_nonzero W h)
    simpa [standard_t, root] using h'
  have h₂ : ((0, 1) : Plane) ∈ W.toSubmodule := W.apply_mem_toSubmodule s h₁
  apply Subrepresentation.toSubmodule_injective
  apply Submodule.eq_top_iff'.mpr
  rintro ⟨a, b⟩
  simpa using W.toSubmodule.add_mem (W.toSubmodule.smul_mem a h₁) (W.toSubmodule.smul_mem b h₂)

theorem order : Fintype.card Sym = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  decide

theorem dimension : Module.finrank ℂ Plane = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

end LFInfra.WhittakerBessel.S3
