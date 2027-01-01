import Conjectures.LanglandsBridges.Assembly.Core.TorusArc
open Conjectures.LanglandsBridges
namespace LiuEisenstein
noncomputable section
variable {n : ℕ} {D : Chart n} {X : Type}

/-- One finite module for the whole Eisenstein family, with a possibly
infinite system of linear constraints and one evaluation vector per point.
Existence of such a presentation is a geometric/analytic input. -/
structure Presentation (D : Chart n) (E : D.Ω → X → ℂ) where
  M : Type
  [add : AddCommGroup M]
  [mod : Module (TorusRing n) M]
  [fg : Module.Finite (TorusRing n) M]
  W : Type
  a : W → M
  b : W → TorusRing n
  row : X → M
  solve : ∀ x : D.Ω, ∃ u : M → ℂ,
    ((∀ s t, u (s+t) = u s + u t) ∧ (∀ r : TorusRing n, ∀ t, u (r • t) = D.ev x r * u t) ∧
      (∀ w, u (a w) = D.ev x (b w))) ∧
    (∀ v : M → ℂ, ((∀ s t, v (s+t) = v s + v t) ∧
      (∀ r : TorusRing n, ∀ t, v (r • t) = D.ev x r * v t) ∧
      (∀ w, v (a w) = D.ev x (b w))) → v = u) ∧
    ∀ g, u (row g) = E x g

theorem regularize {E : D.Ω → X → ℂ} (P : Presentation D E) (x₀ : D.Ω) :
    ∃ (p : TorusRing n) (F : X → TorusRing n), D.ev x₀ p ≠ 0 ∧
      ∀ x g, D.ev x (F g) = D.ev x p * E x g := by
  let := P.add
  let := P.mod
  let := P.fg
  obtain ⟨_,_,hf⟩ := EisensteinFamilyRegularJets n D.Ω (TorusRing n) (FractionRing (TorusRing n))
    AlgEquiv.refl D.ev X Empty Unit P.W P.M P.a P.b (fun _ => P.row) (fun _ => E)
    (fun _ => 0) (fun _ => Unit) (fun _ _ _ => 0) D.op D.ne D.nz D.monomial
    (fun x => by
      obtain ⟨u,h,h',e⟩ := P.solve x
      exact ⟨u,h,h',fun _ g => e g⟩) (fun _ q => nomatch q)
  obtain ⟨p,Y,_,hp,_,he,_⟩ := hf x₀
  exact ⟨p,fun g => Y (P.row g),hp,fun x g => he x () g⟩

/-- Either use the finite linear equations or the BL24-style common
regularization. No condition on the value of the denominator at 1. -/
def Regularity (D : Chart n) (E : D.Ω → X → ℂ) : Prop :=
  Nonempty (Presentation D E) ∨
  ∃ (p : TorusRing n) (F : X → TorusRing n), p ≠ 0 ∧
    ∀ x g, D.ev x (F g) = D.ev x p * E x g

theorem Regularity.clear {E : D.Ω → X → ℂ} (h : Regularity D E) :
    ∃ (p : TorusRing n) (F : X → TorusRing n), p ≠ 0 ∧
      ∀ x g, D.ev x (F g) = D.ev x p * E x g := by
  unfold Regularity at h
  rcases h with hP | h
  · obtain ⟨P⟩ := hP
    obtain ⟨x,hx⟩ := D.ne
    obtain ⟨p,F,hp,hF⟩ := regularize P ⟨x,hx⟩
    exact ⟨p,F,fun e => hp (by rw [e,map_zero]),hF⟩
  exact h

structure Jet (D : Chart n) where
  p : TorusRing n
  γ : TorusRing n →ₐ[ℂ] PowerSeries ℂ
  base : ∀ r, PowerSeries.constantCoeff (γ r) = atOne n r
  d : ℕ

variable (J : Jet D)

/-- Membership keeps all lower coefficients zero, including at points
where the regularizing factor vanishes. -/
def Jet.lifts (u : D.Ω → ℂ) (c : ℂ) : Prop :=
  ∃ r : TorusRing n, (∀ x, D.ev x r = D.ev x J.p * u x) ∧
    (∀ l < J.d, PowerSeries.coeff l (J.γ r) = 0) ∧ PowerSeries.coeff J.d (J.γ r) = c

theorem leading {E : D.Ω → X → ℂ} (P : Regularity D E)
    (hne : ∀ p : TorusRing n, p ≠ 0 → ∃ x g, D.ev x p ≠ 0 ∧ E x g ≠ 0) :
    ∃ (J : Jet D) (f : X → ℂ), f ≠ 0 ∧ ∀ g, J.lifts (fun x => E x g) (f g) := by
  classical
  obtain ⟨p,F,hp0,hF⟩ := P.clear
  obtain ⟨x₀,g₀,hp,h⟩ := hne p hp0
  obtain ⟨γ,hγ⟩ := D.arc x₀
  have hn : ∃ l, ∃ g, PowerSeries.coeff l (γ (F g)) ≠ 0 := by
    by_contra! hz
    have e : D.ev x₀ (F g₀) = 0 := ((hγ (F g₀)).2).unique (by simp [hz])
    exact mul_ne_zero hp h ((hF x₀ g₀).symm.trans e)
  let j := Nat.find hn
  refine ⟨⟨p,γ,fun r => (hγ r).1,j⟩,fun g => PowerSeries.coeff j (γ (F g)),?_,?_⟩
  · obtain ⟨g,hg⟩ := Nat.find_spec hn
    intro hz
    exact hg (congrFun hz g)
  · intro g
    exact ⟨F g,fun x => hF x g,fun l hl => by
      by_contra hne
      exact Nat.find_min hn hl ⟨g,hne⟩,rfl⟩

namespace Jet
variable {J} {u v : D.Ω → ℂ} {a b : ℂ}

theorem lifts.unique (h : J.lifts u a) (h' : J.lifts u b) : a = b := by
  obtain ⟨r,hr,_,rfl⟩ := h
  obtain ⟨s,hs,_,rfl⟩ := h'
  rw [D.separates (p := r) (q := s) (fun x => (hr x).trans (hs x).symm)]

theorem lifts.mul (h : J.lifts u a) (r : TorusRing n) :
    J.lifts (fun x => D.ev x r * u x) (atOne n r * a) := by
  obtain ⟨s,hs,hz,rfl⟩ := h
  have hcoeff (m : ℕ) (hm : m ≤ J.d) : PowerSeries.coeff m (J.γ (r*s)) =
      atOne n r * PowerSeries.coeff m (J.γ s) := by
    rw [map_mul, PowerSeries.coeff_mul,← J.base]
    rw [Finset.sum_eq_single_of_mem (0,m) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.zero_add m))]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rintro ⟨i,j⟩ hij hne
    have he : i+j=m := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hj : j < J.d := by
      have : i ≠ 0 := by intro h; exact hne (Prod.ext h (by simp [h] at he; exact he))
      omega
    rw [hz j hj,mul_zero]
  exact ⟨r*s,fun x => by rw [map_mul,hs]; ring,
    fun l hl => by rw [hcoeff _ hl.le,hz _ hl,mul_zero],hcoeff _ le_rfl⟩

theorem lifts.scale (h : J.lifts u a) (z : ℂ) :
    J.lifts (fun x => z * u x) (z * a) := by
  simpa only [AlgHom.commutes, Algebra.algebraMap_self_apply] using h.mul (algebraMap ℂ (TorusRing n) z)

theorem lifts.sum {I : Type} (s : Finset I) (U : I → D.Ω → ℂ) (c : I → ℂ)
    (h : ∀ i, J.lifts (U i) (c i)) :
    J.lifts (fun x => ∑ i ∈ s, U i x) (∑ i ∈ s, c i) := by
  choose r hr hz he using h
  refine ⟨∑ i ∈ s, r i,?_,?_,?_⟩
  · intro x
    simp only [map_sum,hr,Finset.mul_sum]
  · intro l hl
    rw [map_sum,map_sum]
    exact Finset.sum_eq_zero fun i _ => hz i l hl
  · simp only [map_sum,he]

end Jet
end
end LiuEisenstein
#print axioms LiuEisenstein.regularize
#print axioms LiuEisenstein.leading
#print axioms LiuEisenstein.Jet.lifts.mul
#print axioms LiuEisenstein.Jet.lifts.sum
