-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Categories.Completion.Basic
import GaussianModel.Foundations.Categories.RescaledCodes.Twists
import GaussianModel.Foundations.Categories.RescaledCodes.PrimeIntervals

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Topology Statement Bridge LimitCategory
variable {P Q : Type} {V : Q → ℕ → DivisorGroup P}

theorem Scattered.eventually (h : Scattered V) {good : P → Prop} (most : ∀ᶠ p in cofinite, good p) (q) :
    ∀ᶠ n in hyperfilter ℕ, ∀ p, 0 < (V q n).1 p → good p := hyperfilter_le_cofinite <| eventually_cofinite.2 <|
  ((eventually_cofinite.1 most).biUnion fun p _ => Set.Subsingleton.finite (s := {n | 0 < (V q n).1 p}) fun _ a _ b => (h.once a b).2).subset
    fun n => by simp +contextual [and_comm]

variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {ξ : ℕ → ℝ} (Λ : LimitCategory C ξ) (τ : ∀ n, Twists (C n) P)

variable (V) in
structure Hidden where
  L : Lin
  [world : World L]
  K : Completion Λ.D L
  τ' : Twists Λ.D P
  twistsTo : Λ.TwistsTo τ τ'
  δ : PrimeDivisors L P
  realizes (s) {W} (h : Spectator W) : Realizes τ' δ (K.chart s h)
  U : Q → L.Div
  nonneg (q) : 0 ≤ U q
  inf : Pairwise fun q q' => U q ⊓ U q' = 0
  tendsto (q) : Tendsto (fun n => dd (V q n)) (hyperfilter ℕ) (𝓝 (ddeg (U q)))
  distAt_le {F X X' Y Y' q} {t ε : ℝ} (s h) : Λ.SubTo (F := F) X Y → Λ.SubTo X' Y' → 0 < t → 0 < ddeg (U q) →
    (∀ᶠ n in hyperfilter ℕ, ∀ p, 0 < (V q n).1 p → (τ n).distance p (t * (ξ n).exp * (V q n).1 p) (X n) (X' n) ≤ ε) →
      distAt (t • U q) (K.chart s h (auxiliaryTransform Y)) (K.chart s h (auxiliaryTransform Y')) ≤ ε

attribute [instance] Hidden.world

theorem Scattered.exists_twists (h : Scattered V) {d : Q → ℝ} (lim : ∀ q, Tendsto (fun n => dd (V q n)) (hyperfilter ℕ) (𝓝 (d q))) :
    ∃ τ' : Twists Λ.D (P ⊕ {q // 0 < d q}), (∀ p, ∀ t > 0, Λ.IdealTo (fun n => ideal (τ n) ((t * (ξ n).exp) • prime p)) (auxiliaryTransform (τ'.O (.inl p) t))) ∧
      ∀ q, ∀ t > 0, Λ.IdealTo (fun n => ideal (τ n) ((t * (ξ n).exp) • V q.1 n)) (auxiliaryTransform (τ'.O (.inr q) (t * d q.1))) := by
  let V' : P ⊕ {q // 0 < d q} → ℕ → DivisorGroup P := Sum.elim (fun p _ => prime p) fun q n => (d q)⁻¹ • V q n
  have v : ∀ q n, 0 ≤ V' q n := Sum.forall.2 ⟨fun _ _ => Finsupp.single_nonneg.2 zero_le_one, fun q n p => mul_nonneg (inv_pos.2 q.2).le (h.nonneg q n p)⟩
  have old {p q n} (l : 0 < (V' (.inl p) n).1 q) : q = p := (Finsupp.single_apply_ne_zero.1 l.ne').1
  have new {p q n} (l : 0 < (V' (.inr q) n).1 p) : 0 < (V q n).1 p := pos_of_mul_pos_right l (inv_pos.2 q.2).le
  obtain ⟨τ', j⟩ := Λ.exists_twists τ v (Sum.forall.2 ⟨by simp [V'], fun q => by simpa [V', q.2.ne'] using (lim q).const_mul (d q)⁻¹⟩) <| by
    rintro (p | q) (p' | q') ne
    · exact .of_forall fun n _ a b => ne (by rw [← old a, ← old b])
    · exact (h.eventually (eventually_cofinite_ne p) q').mono fun n k _ a b => k _ (new b) (old a)
    · exact (h.eventually (eventually_cofinite_ne p') q).mono fun n k _ a b => k _ (new a) (old b)
    · exact .of_forall fun n _ a b => ne (congrArg _ (Subtype.ext (h.once (new a) (new b)).1))
  refine ⟨τ', fun p => j (.inl p), fun q t t0 => ?_⟩
  simpa only [V', Sum.elim_inr, smul_smul, mul_right_comm t (d q), mul_inv_cancel_right₀ q.2.ne'] using j (.inr q) _ (mul_pos t0 q.2)

end GaussianFoundations.Cat
