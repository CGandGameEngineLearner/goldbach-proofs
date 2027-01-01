import Conjectures.LanglandsBridges.Assembly.DegreeChamber
import Conjectures.LanglandsBridges.V3EisensteinOpenChamberFaithfulness

open Conjectures.LanglandsBridges
namespace LiuEisenstein
variable {G : Type} [Group G] {Γ Q M : Subgroup G} {n : ℕ}

/-- A second route to `fiberFamilyOpen`, allowing several terms of height zero.
Normalization can vary with g, but is undone before any Hecke comparison. -/
theorem multiSeedChart (g₀ : G) (u : Fin n → ℝ)
    (h : G → Cosets Γ Q → ℕ) (m : G → Cosets Γ Q → Fin n → ℤ)
    (c : G → Cosets Γ Q → ℂ) (C : G → ℕ) (q : ℕ) (A D : G → ℝ) (B L : ℝ)
    (hq : 1 ≤ q) (hB : 0 ≤ B) (hL : 0 ≤ L) (had : ∀ g, 0 ≤ A g ∧ 0 ≤ D g)
    (hs : ∀ g k, Set.Finite {i | h g i = k} ∧ Set.ncard {i | h g i = k} ≤ C g * q ^ k)
    (hc : ∀ g i, ‖c g i‖ ≤ A g * B ^ h g i)
    (hl : ∀ g i, (∑ j, |(m g i j : ℝ)|) ≤ D g + L * h g i)
    (hw : ∀ g i, (h g i : ℝ) - D g ≤ ∑ j, u j * (m g i j : ℝ))
    (hw₀ : ∀ i, (h g₀ i : ℝ) ≤ ∑ j, u j * (m g₀ i j : ℝ))
    (hz : ∀ i, h g₀ i = 0 → (∑ j, u j * (m g₀ i j : ℝ)) = 0)
    (hne : (∑' i, if h g₀ i = 0 then c g₀ i else 0) ≠ 0) :
    ∃ T : ℝ, ∀ t : ℝ, T < t → ∃ E : Chart n,
      E.Ω = {x : Fin n → ℂ | ∀ j, x j ≠ 0 ∧ |Real.log ‖x j‖ + t * u j| < 1} ∧
      ∀ (S : LeviSection E Γ M Q) (a : G → E.Ω → ℂˣ),
        (∀ g (x : E.Ω) (i : Cosets Γ Q), (a g x : ℂ) * S.induce x (i.out.val⁻¹ * g) =
          c g i * ∏ j, x.val j ^ m g i j) →
        (∀ x g, Summable (fun i : Cosets Γ Q => S.induce x (i.out.val⁻¹ * g))) ∧
        (∃ U : Set (Fin n → ℂ), IsOpen U ∧ U.Nonempty ∧ U ⊆ E.Ω ∧
          ∀ x : E.Ω, x.val ∈ U → ∃ g, series Γ Q (S.induce x) g ≠ 0) := by
  classical
  obtain ⟨T,hT⟩ := V3EisensteinOpenChamberFaithfulness n G (Cosets Γ Q) g₀ u h m c C q A D B L
    hq hB hL had hs hc hl hw hw₀ hz hne
  refine ⟨T,?_⟩
  intro t ht
  obtain ⟨op,ne,conv,U,uo,un,sub,nz,ev,mono,_⟩ := hT t ht
  let E : Chart n := ⟨_,op,ne,fun x j => (x.property j).1,ev,mono⟩
  refine ⟨E,rfl,?_⟩
  intro S a eq
  constructor
  · intro x g
    have hsum := (conv x.val x.property g).2
    have hscaled : Summable (fun i : Cosets Γ Q => (a g x : ℂ) * S.induce x (i.out.val⁻¹ * g)) := by
      simp_rw [eq]
      exact hsum
    simpa only [← mul_assoc,inv_mul_cancel₀ (Units.ne_zero (a g x)),one_mul] using
      hscaled.mul_left (a g x : ℂ)⁻¹
  · refine ⟨U,uo,un,sub,?_⟩
    intro x hx
    refine ⟨g₀,fun he => nz x.val hx ?_⟩
    have e : (∑' i, c g₀ i * ∏ j, x.val j ^ m g₀ i j) =
        (a g₀ x : ℂ) * series Γ Q (S.induce x) g₀ := by
      unfold series
      rw [← tsum_mul_left]
      exact tsum_congr fun i => (eq _ _ i).symm
    exact e.trans (by rw [he,mul_zero])

#print axioms multiSeedChart
end LiuEisenstein
