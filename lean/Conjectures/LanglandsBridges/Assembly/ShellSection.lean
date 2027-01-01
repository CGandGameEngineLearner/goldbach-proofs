import Conjectures.LanglandsBridges.Assembly.FullSeries
import Conjectures.LanglandsBridges.BridgeV3EisensteinHeightShellDominance

open Conjectures.LanglandsBridges
namespace LiuEisenstein
noncomputable section
variable {G : Type} [Group G] {Γ M Q : Subgroup G} {n : ℕ} {D : Chart n}

/-- Normalize each series by a nonzero scalar, without changing the actual sections
used in the simultaneous Hecke relations. No uniformity in g is required. -/
structure ShellBounds (S : LeviSection D Γ M Q) (g : G) where
  h : Cosets Γ Q → ℕ
  C : ℕ
  q : ℕ
  A : ℝ
  B : ℝ
  r : D.Ω → ℝ
  scale : D.Ω → ℂˣ
  hq : 1 ≤ q
  hA : 0 ≤ A
  hB : 0 ≤ B
  count : ∀ k, Set.Finite {i | h i = k} ∧ Set.ncard {i | h i = k} ≤ C * q ^ k
  radius : ∀ x, 0 ≤ r x ∧ (q : ℝ) * B * r x < 1
  bound : ∀ x i, ‖(scale x : ℂ) * S.induce x (i.out.val⁻¹ * g)‖ ≤ A * (B * r x) ^ h i

variable {S : LeviSection D Γ M Q} {g : G}

def ShellBounds.term (b : ShellBounds S g) (x : D.Ω) (i : Cosets Γ Q) : ℂ :=
  (b.scale x : ℂ) * S.induce x (i.out.val⁻¹ * g)

theorem ShellBounds.converges (b : ShellBounds S g) (x : D.Ω) :
    Summable (fun i : Cosets Γ Q => S.induce x (i.out.val⁻¹ * g)) := by
  have hs := ((BridgeV3EisensteinHeightShellDominance _ _ b.h b.C b.q b.A b.B b.r b.term
    b.hq b.hA b.hB b.count b.radius b.bound).1 x).2.1
  simpa only [term, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero (b.scale x)), one_mul] using
    hs.mul_left (↑(b.scale x) : ℂ)⁻¹

theorem ShellBounds.nonzeroOpen (b : ShellBounds S g) (i₀ : Cosets Γ Q)
    (unique : ∀ i, b.h i = 0 ↔ i = i₀) (unit : ∀ x, b.term x i₀ = 1)
    (cont : Continuous b.r) (small : ∀ ε : ℝ, 0 < ε → ∃ x, b.r x < ε) :
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧ W.Nonempty ∧ W ⊆ D.Ω ∧
      ∀ x : D.Ω, x.val ∈ W → ∃ y, series Γ Q (S.induce x) y ≠ 0 := by
  classical
  obtain ⟨ε,hε,hdom⟩ := (BridgeV3EisensteinHeightShellDominance _ _ b.h b.C b.q b.A b.B b.r b.term
    b.hq b.hA b.hB b.count b.radius b.bound).2 1 zero_lt_one
  let V := {x : D.Ω | b.r x < ε}
  have op : IsOpen V := isOpen_lt cont continuous_const
  obtain ⟨u,hu⟩ := small ε hε
  refine ⟨Subtype.val '' V, D.op.isOpenMap_subtype_val V op, ⟨u.val,u,hu,rfl⟩,
    fun _ h => ?_, ?_⟩
  · obtain ⟨v,_,rfl⟩ := h
    exact v.property
  rintro x ⟨v,hv,hvx⟩
  have e : v = x := Subtype.ext hvx
  subst v
  have h0 : (∑' i, if b.h i = 0 then b.term x i else 0) = 1 := by
    rw [tsum_eq_single i₀]
    · simp [unique, unit]
    · intro i hi
      simp [unique, hi]
  have lb := hdom x hv (by rw [h0, norm_one])
  refine ⟨g,fun hz => ?_⟩
  have he : (∑' i, b.term x i) = (b.scale x : ℂ) * series Γ Q (S.induce x) g := by
    simp only [term, series, tsum_mul_left]
  rw [he, hz, mul_zero, norm_zero] at lb
  norm_num at lb

#print axioms ShellBounds.converges
#print axioms ShellBounds.nonzeroOpen
end
end LiuEisenstein
