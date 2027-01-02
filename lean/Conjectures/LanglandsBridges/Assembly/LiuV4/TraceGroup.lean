import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity
import Conjectures.LanglandsBridges.V4WeilTraceCoefficientDescent
namespace LiuGlobalTransfer.Trace
open LB4
set_option maxHeartbeats 2400000
variable {F : Type} [Field F]
def group (p : ℕ) (F : Type) [Field F] : Subgroup (Aut F) where
  carrier := Weil p F
  one_mem' := geometric_in_weil (geom_one F p)
  mul_mem' := weil_mul
  inv_mem' := weil_inv
noncomputable def geo (p : ℕ) (F : Type) [Field F] : Subgroup (group p F) :=
  (geoGroup p F).comap (group p F).subtype
instance (p : ℕ) : (geo p F).Normal where
  conj_mem := by
    intro g hg a
    have h := conj_geom (p := p) a.val⁻¹ (g := g.val) hg
    unfold congBy at h
    rw [inv_inv] at h
    exact h
theorem compact (p : ℕ) : IsCompact (geo p F : Set (group p F)) := by
  let := compact_aut F
  rw [Topology.IsEmbedding.subtypeVal.isInducing.isCompact_iff]
  have eq : Subtype.val '' (geo p F : Set (group p F)) = Geometric p F := by
    ext g
    exact ⟨by rintro ⟨a,ha,rfl⟩; exact ha,fun h => ⟨⟨g,geometric_in_weil h⟩,h,rfl⟩⟩
  rw [eq]
  apply IsClosed.isCompact
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro g hg
  change ¬ ∀ x, IsConst p x → g x = x at hg
  push Not at hg
  obtain ⟨x,hx,hne⟩ := hg
  filter_upwards [ev_agree g x] with a ha
  exact fun h => hne (ha.symm.trans (h x hx))

-- Degree induction adapted from V4AdmissibleWeilComposition.Coeff.
theorem generated (p : ℕ) (F : Type) [Field F] :
    ∃ S : Finset (group p F), Subgroup.closure ((geo p F : Set _) ∪ (S : Set (group p F))) = ⊤ := by
  classical
  let Γ := Aut F
  let B := AlgebraicClosure F
  let c := fun x : B => IsConst p x
  let W := Weil p F
  let Q := fun d : ℕ => fun g : Γ => ∀ x, c x → g x = x ^ (p ^ d)
  have hw {d : ℕ} {g : Γ} (hg : Q d g) : g ∈ W ∧ g⁻¹ ∈ W :=
    ⟨⟨d,Or.inl hg⟩,⟨d,Or.inr (by rw [inv_inv]; exact hg)⟩⟩
  have step : ∃ φ : Γ, ∀ m : ℕ, 0 < m → ∀ g : Γ, Q m g →
      φ ∈ W ∧ φ⁻¹ ∈ W ∧ ∃ e : ℕ, e < m ∧ Q e (φ⁻¹ * g) := by
    by_cases h : ∃ d : ℕ, 0 < d ∧ ∃ s : Γ, Q d s
    · let d := Nat.find h
      obtain ⟨hd,φ,hφ⟩ := (show 0 < d ∧ ∃ s : Γ, Q d s from Nat.find_spec h)
      refine ⟨φ,fun m hm g hg => ?_⟩
      have le : d ≤ m := Nat.find_min' h ⟨hm,g,hg⟩
      refine ⟨(hw hφ).1, (hw hφ).2, m - d, by omega, ?_⟩
      intro x hx
      have ep : p ^ m = p ^ d * p ^ (m - d) := by rw [← pow_add, Nat.add_sub_of_le le]
      change φ⁻¹ (g x) = _
      rw [hg x hx, ep, pow_mul, ← hφ x hx, map_pow]
      exact congrArg (fun z : B => z ^ (p ^ (m - d))) (φ.symm_apply_apply x)
    · exact ⟨1,fun m hm g hg => False.elim (h ⟨m,hm,g,hg⟩)⟩
  obtain ⟨φ,hφ⟩ := step
  let S : Finset (group p F) := if h : φ ∈ W then {⟨φ,h⟩} else ∅
  refine ⟨S,?_⟩
  let T := Subgroup.closure ((geo p F : Set _) ∪ (S : Set (group p F)))
  have pos (m : ℕ) : ∀ g : group p F, Q m g.val → g ∈ T := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro g hg
      by_cases hm : m = 0
      · subst m
        apply Subgroup.subset_closure
        left
        change ∀ x, c x → g.val x = x
        intro x hx
        simpa using hg x hx
      obtain ⟨ht,_,e,he,hx⟩ := hφ m (Nat.pos_of_ne_zero hm) g.val hg
      let b : group p F := ⟨φ,ht⟩
      have hb : b ∈ T := Subgroup.subset_closure (Or.inr (by simp [S,ht,b]))
      have hg' := T.mul_mem hb (ih e he (b⁻¹ * g) hx)
      rwa [mul_inv_cancel_left] at hg'
  apply top_unique
  intro g _
  rcases (show g.val ∈ Weil p F from g.property) with ⟨m,h|h⟩
  · exact pos m g h
  · exact (T.inv_mem_iff).mp (pos m g⁻¹ h)
#print axioms compact
#print axioms generated
end LiuGlobalTransfer.Trace
