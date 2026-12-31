import Conjectures.LanglandsBridges.Assembly.Core.Forms
import Conjectures.LanglandsBridges.BridgeV3SiegelModerateGrowth
namespace LiuEisenstein
open LiuAssembly LiuSynthesis Conjectures.LanglandsBridges
set_option maxHeartbeats 3500000
variable {G P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {Γ : Subgroup G}

def V3Reduction (d : P → RadicalData Γ) (Z : P → Subgroup G) (H : G → ℝ) : Prop :=
  (∀ x, 1 ≤ H x) ∧ (∀ a, ∃ c : ℝ, 0 < c ∧ ∀ x, H (x*a) ≤ c * H x) ∧
  ∀ L : Subgroup G, IsOpen (L : Set G) → IsCompact (L : Set G) →
  ∃ (B : Finset G) (S : ∀ p, Finset (↥(Z p))) (a : ℝ), 0 ≤ a ∧
    ∀ x, (∃ b ∈ B, x ∈ DoubleCoset.doubleCoset b Γ L) ∨
    ∃ (p : P) (b : G) (_ : b ∈ B) (l : List (↥(Z p))),
      (∀ t ∈ l, t ∈ S p) ∧ (l.length : ℝ) ≤ a * (1 + Real.log (H x)) ∧
      ∀ u : (d p).N, u.val * (l.prod.val*b) ∈ DoubleCoset.doubleCoset x Γ L

def V3Growth (H : G → ℝ) (f : G → ℂ) : Prop :=
  ∃ N : ℕ, ∀ y ∈ Submodule.span ℂ (Set.range (fun a : G => fun x => f (x*a))),
    ∃ c : ℝ, 0 < c ∧ ∀ x, ‖y x‖ ≤ c * H x ^ N

theorem V3Reduction.reduces {A : Directions Γ P} {H : G → ℝ}
    (r : V3Reduction A.D A.Z H) : A.Reduces := by
  intro L ho hc
  obtain ⟨B,_,_,_,cover⟩ := r.2.2 L ho hc
  refine ⟨B,fun x => ?_⟩
  rcases cover x with h | ⟨p,b,hb,l,_,_,hl⟩
  · exact .inl h
  exact .inr ⟨p,l.prod,b,hb,hl⟩

theorem V3Reduction.growth [Finite P] {A : Directions Γ P} {H : G → ℝ}
    (r : V3Reduction A.D A.Z H) (w : A.Coeff ℂ)
    (K : Subgroup G) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    (f : A.forms w) : V3Growth H f.val := by
  classical
  obtain ⟨L,ol,fix⟩ := f.property.2.1
  let J := K ⊓ L
  have oj : IsOpen (J : Set G) := ho.inter ol
  have cj : IsCompact (J : Set G) := hc.inter_right (L.isClosed_of_isOpen ol)
  obtain ⟨B,S,a,ha,cover⟩ := r.2.2 J oj cj
  apply BridgeV3SiegelModerateGrowth G P A.Z (fun p => (A.D p).period.term f.val)
    f.val H r.1 r.2.1 (A.finiteExponent w f) B S a ha
  have eq (x y : G) (h : x ∈ DoubleCoset.doubleCoset y Γ J) : f.val x = f.val y := by
    obtain ⟨γ,hγ,u,hu,hx⟩ := DoubleCoset.mem_doubleCoset.mp h
    rw [hx,fix u hu.2,f.property.1.1 _ hγ]
  intro x
  rcases cover x with ⟨b,hb,h⟩ | ⟨p,b,hb,l,mem,len,h⟩
  · exact .inl ⟨b,hb,eq _ _ h⟩
  refine .inr ⟨p,b,hb,l,mem,len,?_⟩
  have hi : (A.D p).period.integrand f.val (l.prod.val*b) =
      (A.D p).period.integrand (fun _ => f.val x) (l.prod.val*b) := by
    funext t
    exact eq _ _ (h t.out⁻¹)
  rw [Period.term,hi]
  exact ((A.D p).period.term_constant _ _).symm
#print axioms V3Reduction.growth
#print axioms V3Reduction.reduces
end LiuEisenstein
