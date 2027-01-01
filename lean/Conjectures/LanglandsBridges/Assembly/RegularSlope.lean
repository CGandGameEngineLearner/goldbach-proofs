import Conjectures.LanglandsBridges.Assembly.TwoSidedSlope
import Conjectures.LanglandsBridges.V3HeightRegularAdelicLineDegree

/-!
Use the community regular-coefficient theorem as a source of *all* pole
budgets and the signed degree character. The seed gap is needed only once,
after the compact level (hence its cost) has been fixed.
-/
namespace LiuEisenstein.RowBudget
open Conjectures.LanglandsBridges
noncomputable section

/-- The negative sign corresponds to decay for the translated right row. -/
def negativeTotal {S : Type} : Multiplicative (S →₀ ℤ) →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd (-total x.toAdd)
  map_one' := by change -total (0 : S →₀ ℤ) = 0; simp [total]
  map_mul' x y := by
    change -total (x.toAdd + y.toAdd) = -total x.toAdd + -total y.toAdd
    have h : total (x.toAdd + y.toAdd) = total x.toAdd + total y.toAdd :=
      Finsupp.sum_add_index' (h := fun _ z => z) (fun _ => rfl) (fun _ _ _ => rfl)
    rw [h, neg_add]

variable {S K A : Type} [Field K] [CommRing A] [Algebra K A]
  {F : S → Type} [∀ v, Field (F v)] [∀ v, Algebra K (F v)]
  [∀ v, TopologicalSpace (F v)] [∀ v, IsTopologicalRing (F v)]
  {G : S → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
  [∀ v, IsTopologicalGroup (G v)] {m : ℕ}

local notation "RP" U:max => RestrictedProduct G (fun v => (U v : Set (G v))) Filter.cofinite

/-- A single call supplies the budgets for the pressure of each point and of
any compact level, as well as the divisor and its signed degree. In particular
one can choose a seed depth *after* choosing the resulting budget. -/
theorem regularAdelicBudgets (O : ∀ v, Subring (F v)) (ν : ∀ v, F v → ℤ)
    (laws : ∀ v, OrderLaws (ν v)) (U : ∀ v, Subgroup (G v))
    [Fact (∀ v, IsOpen (U v : Set (G v)))]
    (X : Finset A) (ev : ∀ v, G v → A →ₐ[K] F v) (a : Matrix (Fin m) (Fin m) A)
    (ρ : ∀ v, G v →* Matrix (Fin m) (Fin m) (F v))
    (hO : ∀ v, IsOpen (O v : Set (F v))) (hν : ∀ v x, x ∈ O v ↔ 0 ≤ ν v x)
    (formula : ∀ c : K, ∃ D : S →₀ ℤ, total D = 0 ∧ ∀ v, ν v (algebraMap K (F v) c) = D v)
    (gen : Algebra.adjoin K (X : Set A) = ⊤)
    (cont : ∀ v, ∀ x ∈ X, Continuous (fun g => ev v g x))
    (good : ∀ᶠ v in Filter.cofinite, ∀ g ∈ U v, ∀ x ∈ X, ev v g x ∈ O v)
    (coeff : ∀ v g i j, ρ v g i j = ev v g (a i j))
    (Q : Subgroup (RP U)) (o : Fin m)
    (line : ∀ p : Q, ∀ v j, j ≠ o → ρ v (p.val v) o j = 0) :
    (∀ g : RP U, ∃ E : S →₀ ℕ, ∀ v i j, -(E v : ℤ) ≤ ν v (ρ v (g v) i j) ∧
        -(E v : ℤ) ≤ ν v (ρ v (g⁻¹ v) i j)) ∧
    (∀ C : Set (RP U), IsCompact C → ∃ E : S →₀ ℕ, ∀ g ∈ C, ∀ v i j,
        -(E v : ℤ) ≤ ν v (ρ v (g v) i j) ∧ -(E v : ℤ) ≤ ν v (ρ v (g⁻¹ v) i j)) ∧
    ∃ (D : Q →* Multiplicative (S →₀ ℤ)) (W : Q →* Multiplicative ℤ),
      (∀ p : Q, ∀ v, ν v (ρ v (p.val v) o o) = (D p).toAdd v) ∧
      (∀ p : Q, (W p).toAdd = -total (D p).toAdd) ∧
      IsLocallyConstant (fun p : Q => (W p).toAdd) ∧
      (∀ p : Q, (∃ c : K, ∀ v, ρ v (p.val v) o o = algebraMap K (F v) c) → W p = 1) ∧
      (∀ J : Subgroup Q, IsCompact (J : Set Q) → ∀ p ∈ J, D p = 1 ∧ W p = 1) := by
  classical
  obtain ⟨_,_,compact,rows⟩ := V3HeightRegularAdelicLineDegree S K A F O ν G U X ev m a ρ hO hν
    (fun v => (laws v).zero) (fun v => (laws v).mul) (fun v => (laws v).add)
    formula gen cont good coeff
  obtain ⟨D,ord,lc,rat,triv⟩ := rows Q o (fun p hp => line ⟨p,hp⟩)
  let W := negativeTotal.comp D
  refine ⟨?_,compact,D,W,fun p v => (ord p v).symm,fun _ => rfl,lc.comp (fun t : ℤ => -t),?_,?_⟩
  · intro g
    obtain ⟨E,hE⟩ := compact {g} isCompact_singleton
    exact ⟨E,hE g rfl⟩
  · intro p hc
    change -total (D p).toAdd = 0
    exact neg_eq_zero.mpr (rat p hc)
  · intro J hJ p hp
    have e := triv J hJ p hp
    exact ⟨e,show negativeTotal (D p) = 1 by rw [e,map_one]⟩

/-- There is no input for compact budgets, pointwise budgets, a degree map,
or a degree compatibility witness. The conclusion provides one signed degree
for every index family and every seed satisfying the stated geometric gap. -/
theorem regularSupportTwoSided (O : ∀ v, Subring (F v)) (ν : ∀ v, F v → ℤ)
    (laws : ∀ v, OrderLaws (ν v)) (U : ∀ v, Subgroup (G v))
    [Fact (∀ v, IsOpen (U v : Set (G v)))]
    (X : Finset A) (ev : ∀ v, G v → A →ₐ[K] F v) (a : Matrix (Fin m) (Fin m) A)
    (ρ : ∀ v, G v →* Matrix (Fin m) (Fin m) (F v))
    (hO : ∀ v, IsOpen (O v : Set (F v))) (hν : ∀ v x, x ∈ O v ↔ 0 ≤ ν v x)
    (formula : ∀ c : K, ∃ D : S →₀ ℤ, total D = 0 ∧ ∀ v, ν v (algebraMap K (F v) c) = D v)
    (gen : Algebra.adjoin K (X : Set A) = ⊤)
    (cont : ∀ v, ∀ x ∈ X, Continuous (fun g => ev v g x))
    (good : ∀ᶠ v in Filter.cofinite, ∀ g ∈ U v, ∀ x ∈ X, ev v g x ∈ O v)
    (coeff : ∀ v g i j, ρ v g i j = ev v g (a i j))
    (Q M : Subgroup (RP U)) (hM : IsCompact (M : Set (RP U))) (o : Fin m)
    (line : ∀ p : Q, ∀ v j, j ≠ o → ρ v (p.val v) o j = 0) :
    ∃ (E : S →₀ ℕ) (W : Q →* Multiplicative ℤ),
      (∀ g ∈ M, ∀ v i j, -(E v : ℤ) ≤ ν v (ρ v (g v) i j) ∧
        -(E v : ℤ) ≤ ν v (ρ v (g⁻¹ v) i j)) ∧
      (∀ p : Q, ∃ D : S →₀ ℤ, (∀ v, ν v (ρ v (p.val v) o o) = D v) ∧ (W p).toAdd = -total D) ∧
      IsLocallyConstant (fun p : Q => (W p).toAdd) ∧
      (∀ p : Q, (∃ c : K, ∀ v, ρ v (p.val v) o o = algebraMap K (F v) c) → W p = 1) ∧
      (∀ J : Subgroup Q, IsCompact (J : Set Q) → ∀ p ∈ J, W p = 1) ∧
      ∀ (I : Type) (δ : I → RP U) (g₀ : RP U) (i₀ : I) (L : I → S →₀ ℤ),
        (∀ i v, MinAt (ν v) (ρ v ((δ i * g₀) v) o) (L i v)) →
        ∀ p₀ : Q, p₀.val⁻¹ * (δ i₀ * g₀) ∈ M →
        (∀ i, i ≠ i₀ → 4 * (cost E : ℤ) ≤ total (L i₀) - total (L i)) →
        let h := fun i => (total (L i₀) - total (L i)).toNat
        ∃ loss err : RP U → ℕ, loss g₀ = 0 ∧ ∀ g i (p : Q), p.val⁻¹ * (δ i * g) ∈ M →
          (h i : ℝ) / 2 - loss g ≤ ((W p).toAdd : ℝ) - (W p₀).toAdd ∧
          ((W p).toAdd : ℝ) - (W p₀).toAdd ≤ (h i : ℝ) + err g := by
  classical
  obtain ⟨poles,compact,D,W,ord,wdeg,lc,rat,triv⟩ :=
    regularAdelicBudgets O ν laws U X ev a ρ hO hν formula gen cont good coeff Q o line
  obtain ⟨E,hE⟩ := compact M hM
  let R : ∀ v, RP U →* Matrix (Fin m) (Fin m) (F v) := fun v =>
    (ρ v).comp (RestrictedProduct.evalMonoidHom G v)
  have deg (p : Q) : ∃ D : S →₀ ℤ, (∀ v, ν v (R v p.val o o) = D v) ∧ (W p).toAdd = -total D :=
    ⟨(D p).toAdd,ord p,wdeg p⟩
  refine ⟨E,W,hE,deg,lc,rat,fun J hJ p hp => (triv J hJ p hp).2,?_⟩
  intro I δ g₀ i₀ L atSeed p₀ seed gap
  apply supportTwoSided ν laws R _ δ g₀ i₀ L Q M E o atSeed _ W line deg p₀ seed gap
  · intro g
    obtain ⟨B,hB⟩ := poles g
    exact ⟨B, fun v i j => (hB v i j).1⟩
  · exact fun u hu v i j => (hE u hu v i j).1

#print axioms negativeTotal
#print axioms regularAdelicBudgets
#print axioms regularSupportTwoSided
end
end LiuEisenstein.RowBudget
