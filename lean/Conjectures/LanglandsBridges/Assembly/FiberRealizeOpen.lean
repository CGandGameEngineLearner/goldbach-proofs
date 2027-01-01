import Conjectures.LanglandsBridges.Assembly.FiberFamilyOpen
import Conjectures.LanglandsBridges.Assembly.Core.Transfer
open LiuAssembly LiuSynthesis
namespace LiuEisenstein
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

/-- Conditional single-family route through v3 Lemma 3.1 and Proposition 3.7.
No recurrence for the family, no chart for every level, no shrinking U. -/
theorem fiberRealizeOpen {I : Type} (G : I → Type) [∀ i, Group (G i)] (K : ∀ i, Subgroup (G i))
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq I] [∀ i, T2Space (G i)]
    (U : Set I) (hK : ∀ i, IsCompact (K i : Set (G i))) (hU : (Uᶜ).Finite)
    (J X : U → Type) [∀ v, CommGroup (X v)] (a : ∀ v, J v → G v.val)
    (ev : ∀ v, J v → (X v →* ℂˣ) → ℂ) (t : ∀ v, X v →* ℂˣ)
    (n : ∀ v, J v → ℕ) (b : ∀ v j, Fin (n v j) → G v.val)
    (cover : ∀ (v : U) h, ∃ j, h ∈ DoubleCoset.doubleCoset (a v j) (K v.val) (K v.val))
    (hb : ∀ v j, Reps (K v.val) (a v j) (n v j) (b v j))
    {Γ Q M : Subgroup (Adeles G K)}
    (ho : IsOpen (M : Set (Adeles G K))) (hc : IsCompact (M : Set (Adeles G K)))
    (L : ∀ i, Subgroup (G i)) (good : ∀ i ∈ U, L i = K i)
    (bad : ∀ i ∉ U, IsOpen (L i : Set (G i)) ∧ IsCompact (L i : Set (G i)))
    (atM : ∀ i, ∀ k ∈ L i, RestrictedProduct.mulSingle K i k ∈ M)
    {r : ℕ} {D : Chart r} {s : D.Ω → Adeles G K → ℂ}
    (left : ∀ x, ∀ u ∈ Γ, u ∈ Q → ∀ g, s x (u*g) = s x g)
    (right : ∀ x, ∀ u ∈ M, ∀ g, s x (g*u) = s x g)
    (conv : ∀ x g, Summable (fun y : Cosets Γ Q => s x (y.out.val⁻¹*g)))
    (seed : ∃ W : Set (Fin r → ℂ), IsOpen W ∧ W.Nonempty ∧ W ⊆ D.Ω ∧
      ∀ x : D.Ω, x.val ∈ W → ∃ g, series Γ Q (s x) g ≠ 0)
    (eigen : ∀ v j, ∃ q : TorusRing r, atOne r q = ev v j (t v) ∧
      ∀ x g, ∑ i, s x (g * RestrictedProduct.mulSingle K v.val (b v j i)) = D.ev x q * s x g)
    {P : Type} [Fintype P] (d : P → RadicalData Γ) (Z : P → Subgroup (Adeles G K))
    (H : Adeles G K → ℝ) (red : V3Reduction d Z H)
    (v₀ : U) (one : V3Place M d Z (n v₀) (fun j i => RestrictedProduct.mulSingle K v₀.val (b v₀ j i))) :
    ∃ (m : P → ℕ) (u : ∀ p, Fin (m p) → ↥(Z p))
      (w : ∀ p, ↥(Z p) → Fin (m p) → ℂ),
      let A := Directions.mk d Z m u
      (∀ y : A.forms w, V3Growth H y.val) ∧
      Realizes G K U (A.action w) J X a ev t := by
  classical
  obtain ⟨f,hf,mem,fix,tests⟩ := fiberFamilyOpen one ho hc red left right conv seed (by
    intro j
    obtain ⟨q,_,h⟩ := eigen v₀ j
    exact ⟨q,h⟩)
  have eig (v : U) (j : J v) (g : Adeles G K) :
      ∑ i, f (g * RestrictedProduct.mulSingle K v.val (b v j i)) = ev v j (t v) * f g := by
    obtain ⟨q,hq,h⟩ := eigen v j
    rw [← hq]
    exact tests _ _ q h g
  obtain ⟨m,u,w,recurs⟩ := v3Recurs d Z f
    (one.finite ho (c := fun j => ev v₀ j (t v₀)) fix mem (eig v₀))
  let A := Directions.mk d Z m u
  have hr : V3Reduction A.D A.Z H := red
  let y : A.forms w := ⟨f,mem,⟨M,ho,fix⟩,recurs⟩
  refine ⟨m,u,w,hr.growth (A := A) w M ho hc,?_⟩
  apply realize G K U (A.action w) J X a ev t n b hK hU cover hb
  refine ⟨_,_,_,A.action w,A.admissible w (hr.reduces (A := A)),L,good,bad,fun _ =>
    ⟨y,fun e => hf (congrArg Subtype.val e),fun i k hk => Subtype.ext (funext (fix _ (atM i k hk))),?_⟩⟩
  rintro ⟨v,j⟩ _
  apply Subtype.ext
  funext g
  simp only [Submodule.coe_sum, Finset.sum_apply]
  exact eig v j g
#print axioms fiberRealizeOpen
end LiuEisenstein
