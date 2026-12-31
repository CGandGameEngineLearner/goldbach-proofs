import Conjectures.LanglandsBridges.Assembly.Core.AdelicPK
import Conjectures.LanglandsBridges.Assembly.Core.SourceVector
noncomputable section
namespace LiuSynthesis

theorem zeroHeight {H : Type} [Group H] [TopologicalSpace H]
    (P L : Subgroup H) (hp : IsClosed (P : Set H)) (hc : IsCompact (L : Set H))
    (a : P → ℂ) (ha : Continuous a) (mul : ∀ g h, a (g*h) = a g + a h)
    (x : P) (hx : x.val ∈ L) : a x = 0 := by
  have hc' : IsCompact (Subtype.val ⁻¹' (L : Set H) : Set P) :=
    hp.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage hc
  obtain ⟨y,hy,hm⟩ := hc'.exists_isMaxOn ⟨x,hx⟩ ha.norm.continuousOn
  have e : ‖a y + a y‖ ≤ ‖a y‖ := by
    rw [← mul]
    exact hm (show y*y ∈ (Subtype.val ⁻¹' (L : Set H) : Set P) from L.mul_mem hy hy)
  rw [← two_smul ℝ, norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at e
  have bound : ‖a x‖ ≤ ‖a y‖ := hm hx
  exact norm_le_zero_iff.mp (by linarith)

variable {I A C M : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup C] [Module ℂ C]
  [Group M] {G : I → Type} [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)}
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq I]

/-- The scalar in normalized induction includes the modulus half power
and any complex norm twist, both recorded by their additive exponent. -/
structure Inducing (τ : Representation ℂ (Adeles G K) A)
    (P : Subgroup (Adeles G K)) (m : P →* M) (σ : Representation ℂ M C) where
  closed : IsClosed (P : Set (Adeles G K))
  height : P → ℂ
  cont : Continuous height
  add : ∀ p q, height (p*q) = height p + height q
  ev : A →ₗ[ℂ] (Adeles G K → C)
  inj : Function.Injective ev
  left : ∀ p : P, ∀ f g, ev f (p.val * g) = Complex.exp (height p) • σ (m p) (ev f g)
  right : ∀ f a g, ev (τ a f) g = ev f (g*a)

variable {τ : Representation ℂ (Adeles G K) A}
    {P : Subgroup (Adeles G K)} {m : P →* M} {σ : Representation ℂ M C}

omit [∀ i, IsTopologicalGroup (G i)] [Fact (∀ i, IsOpen (K i : Set (G i)))] in
theorem Inducing.leviVector (D : Inducing τ P m σ) (U : Set I)
    (pk : LocalPK G K P U) (hK : ∀ i, IsCompact (K i : Set (G i)))
    (f : A) (hf : f ≠ 0) (fix : ∀ a ∈ level G K U, τ a f = f) :
    ∃ c : Adeles G K, (∀ i ∈ U, c i = 1) ∧ D.ev f c ≠ 0 ∧
      ∀ p : P, p.val ∈ level G K U → σ (m p) (D.ev f c) = D.ev f c := by
  have ne : D.ev f ≠ 0 := fun h => hf (D.inj (h.trans (map_zero D.ev).symm))
  obtain ⟨g,hg⟩ := Function.ne_iff.mp ne
  obtain ⟨p,c,k,rfl,hc⟩ := adelicPK G K P U pk g
  refine ⟨c,hc,?_,?_⟩
  · intro h
    apply hg
    rw [← D.right,fix k.val k.property,D.left,h,map_zero,smul_zero]
    rfl
  intro q hq
  have comm : q.val * c = c * q.val := by
    ext i
    by_cases hi : i ∈ U
    · simp [hc i hi]
    · simp [hq.2 i hi]
  have he := D.left q f c
  rw [comm,← D.right,fix _ hq,zeroHeight P _ D.closed (compactGoodLevel G K hK U)
    D.height D.cont D.add q hq,Complex.exp_zero,one_smul] at he
  exact he.symm
end LiuSynthesis
#print axioms LiuSynthesis.Inducing.leviVector
