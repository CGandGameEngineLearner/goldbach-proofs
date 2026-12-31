import Mathlib
import Conjectures.LanglandsBridges.BridgeGlobalExcursionEigenpacket.Table

namespace GTable
open ExcLabel
noncomputable section
variable {k Γ P : Type} [Field k] [Group Γ] [Group P] {n m l : ℕ}

abbrev M (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev Ind (n m : ℕ) := Bool × Fin m × Fin n × Fin n

variable (H : Subgroup (M k n)ˣ)

def r : H →* M k n where
  toFun g := g.val.val
  map_one' := rfl
  map_mul' := fun _ _ => rfl

theorem rinj : Function.Injective (r H) :=
  fun _ _ h => Subtype.ext (Units.ext h)

def pos (x : Fin m → H) (t : Ind n m) :=
  (if t.1 then (x t.2.1).val.val else (↑((x t.2.1).val⁻¹) : M k n)) t.2.2.1 t.2.2.2

def reg (m : ℕ) (f : (Fin m → H) → k) :=
  ∃ q : MvPolynomial (Ind n m) k, ∀ x : Fin m → H, f x = MvPolynomial.eval (pos H x) q

def Keep (p : H →* P) (I : ∀ m, Subalgebra k ((Fin m → H) → k)) : Prop :=
  ∀ m f, f ∈ I m ↔ reg H m f ∧ ∀ g ∈ p.ker, ∀ x : Fin m → H,
      f (fun j => g * x j * g⁻¹) = f x

theorem prodEntry (w : List (Fin m)) (b : Bool) (i j : Fin n) :
    ∃ q : MvPolynomial (Ind n m) k, ∀ x : Fin m → H,
      (if b then r H (w.map x).prod else r H (w.map x).prod⁻¹) i j =
        MvPolynomial.eval (pos H x) q := by
  classical
  induction w generalizing i j with
  | nil =>
    exact ⟨MvPolynomial.C ((1 : M k n) i j),fun x => by simp⟩
  | cons a w ih =>
    choose q hq using ih
    cases b
    · refine ⟨∑ t, q i t * MvPolynomial.X (false,a,t,j),fun x => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte,List.map_cons,List.prod_cons,
        mul_inv_rev,map_mul,Matrix.mul_apply,map_sum,MvPolynomial.eval_X]
      apply Finset.sum_congr rfl
      intro t _
      exact congrArg (fun z => z * r H (x a)⁻¹ t j) (hq i t x)
    · refine ⟨∑ t, MvPolynomial.X (true,a,i,t) * q t j,fun x => ?_⟩
      simp only [↓reduceIte,List.map_cons,List.prod_cons,map_mul,Matrix.mul_apply,
        map_sum,MvPolynomial.eval_X]
      apply Finset.sum_congr rfl
      intro t _
      exact congrArg (fun z => r H (x a) i t * z) (hq t j x)

theorem word_subst (p : H →* P) (I : ∀ m, Subalgebra k ((Fin m → H) → k))
    (hI : Keep H p I) (w : Fin l → List (Fin m)) (f : I l) :
    (fun x : Fin m → H => f.val (fun j => ((w j).map x).prod)) ∈ I m := by
  classical
  obtain ⟨⟨q,hq⟩,hi⟩ := (hI l _).mp f.property
  apply (hI m _).mpr
  constructor
  · have h (t : Ind n l) : ∃ a : MvPolynomial (Ind n m) k, ∀ x : Fin m → H,
        pos H (fun j => ((w j).map x).prod) t = MvPolynomial.eval (pos H x) a := by
      rcases t with ⟨b,j,i,u⟩
      cases b <;> exact prodEntry H (w j) _ i u
    choose a ha using h
    refine ⟨MvPolynomial.bind₁ a q,fun x => ?_⟩
    dsimp only
    rw [hq]
    clear hq
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add q r qh rh => simp only [map_add,qh,rh]
    | mul_X q t qh => simp only [map_mul,qh,MvPolynomial.eval_X,MvPolynomial.bind₁_X_right,ha]
  intro g hg x
  have e (j : Fin l) : ((w j).map (fun i => g*x i*g⁻¹)).prod =
      g * ((w j).map x).prod * g⁻¹ := by
    induction w j with
    | nil => simp
    | cons a s ih => simp only [List.map_cons,List.prod_cons,ih]; group
  simp only [e]
  exact hi g hg _

theorem wordFits (p : H →* P) (δ : Γ →* P) (I : ∀ m, Subalgebra k ((Fin m → H) → k))
    (hI : Keep H p I) {R : Type} [CommRing R] [Algebra k R]
    (D : ∀ m, (Fin m → Γ) → (I m) →ₐ[k] R) (τ : Γ → R)
    (hw : ∀ m (y : Fin m → Γ) l (w : Fin l → List (Fin m)) (f : I l) (u : I m),
      (∀ x : Fin m → H, u.val x = f.val (fun j => ((w j).map x).prod)) →
      D m y u = D l (fun j => ((w j).map y).prod) f)
    (hc : ∀ (a : P → k), ∃ f : I 1, (∀ x : Fin 1 → H, f.val x = a (p (x 0))) ∧
      ∀ γ, D 1 (fun _ => γ) f = algebraMap k R (a (δ γ)))
    (ht : ∃ f : I 1, (∀ x : Fin 1 → H, f.val x = Matrix.trace (x 0).val.val) ∧
      ∀ γ, D 1 (fun _ => γ) f = τ γ)
    (χ : R →ₐ[k] k)
    (ev : ∀ l : ℕ, (Fin l → Γ) → ((Fin l → H) → k) → k)
    (hev : ∀ l y (f : I l), ev l y f.val = χ (D l y f)) :
    let inv := fun l => (I l : Set ((Fin l → H) → k))
    (∀ {m} {y : Fin m → Γ} {x : Fin m → H}, Fits inv ev y x →
      ∀ l (w : Fin l → List (Fin m)), Fits inv ev (fun j => ((w j).map y).prod)
        (fun j => ((w j).map x).prod)) ∧
    (∀ {y : Fin 1 → Γ} {x : Fin 1 → H}, Fits inv ev y x → p (x 0) = δ (y 0)) ∧
    (∀ {y : Fin 1 → Γ} {x : Fin 1 → H}, Fits inv ev y x →
      Matrix.trace (r H (x 0)) = χ (τ (y 0))) := by
  classical
  intro inv
  have eq (y : Fin 1 → Γ) (x : Fin 1 → H) (h : Fits inv ev y x) (f : I 1) :
      f.val x = χ (D 1 (fun _ => y 0) f) := by
    have e : y = (fun _ : Fin 1 => y 0) :=
      funext fun i => congrArg y (Subsingleton.elim i 0)
    exact (h _ f.property).trans ((hev 1 y f).trans (by rw [← e]))
  refine ⟨?_,?_,?_⟩
  · intro m y x h l w f hf
    let a : I l := ⟨f,hf⟩
    let u : I m := ⟨_,word_subst H p I hI w a⟩
    change u.val x = ev l _ a.val
    exact (h _ u.property).trans ((hev _ _ u).trans
      ((congrArg χ (hw m y l w a u (fun _ => rfl))).trans (hev _ _ a).symm))
  · intro y x h
    let a := fun t : P => if t = δ (y 0) then (1 : k) else 0
    obtain ⟨f,ef,df⟩ := hc a
    have e := eq y x h f
    rw [ef,df,AlgHom.commutes,Algebra.algebraMap_self_apply] at e
    by_contra ne
    simp [a,ne] at e
  intro y x h
  obtain ⟨f,ef,df⟩ := ht
  have e := eq y x h f
  rw [ef,df] at e
  exact e

end
end GTable
