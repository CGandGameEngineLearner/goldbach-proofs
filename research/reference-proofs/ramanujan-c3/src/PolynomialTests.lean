import PolynomialOrbit
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

open MvPolynomial
variable {d : ℕ}

def AxisTests (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (Q : QuasiSplitModel F n) (U : GroupModel F n) (ψ : U.adelic →* ℂˣ) : Prop :=
  ∀ (E : Type) [Field E] [Algebra (RatFunc k) E] [FunctionField k E]
    (b : Ramanujan.Place E → Ramanujan.Place F) (d : ℕ) (c : Coordinates b d)
    (s : PolySection U d) (A : RadicalData Q U), s.AdditiveMod A.derived →
    Function.Surjective c.base → (∃ v, Finite (Fiber b v) ∧ CoversAt s A v) →
    ∀ w, let χ := fun t : LocalField w =>
      component (b w) ψ (s.realize (b w) (c.read (b w) (Pi.single (⟨w,rfl⟩ : Fiber b (b w)) t)))
    (∀ x y, χ (x+y) = χ x * χ y) ∧ ∃ t, χ t ≠ 1

theorem axes {ψ : U.adelic →* ℂˣ} (hr : RegularCharacter Q U ψ)
    (hd : (U.diagonal k).range ≤ ψ.ker) : AxisTests k Q U ψ := by
  intro E _ _ _ b d c s A ha hs hc w
  obtain ⟨v,hf,hv⟩ := hc
  let L := polynomialOrbit (k := k) s c A ha v hf hs hv
  exact test_all hr hd (b w) E L.chart w (L.axis w) (L.axis_coordinate w)

def splitCoordinates (F : Type) [Field F] :
    Coordinates (id : Ramanujan.Place F → Ramanujan.Place F) 1 where
  base a _ := a
  read v :=
    { toFun := fun x _ => x ⟨v,rfl⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  continuous v := continuous_pi fun _ => continuous_apply (⟨v,rfl⟩ : Fiber id v)
  diagonal _ _ := rfl
  integral := Eventually.of_forall fun v _ h _ => h ⟨v,rfl⟩

theorem split_test {ψ : U.adelic →* ℂˣ} (ha : AxisTests k Q U ψ)
    (s : PolySection U 1) (A : RadicalData Q U) (hs : s.AdditiveMod A.derived)
    {v : Ramanujan.Place F} (hv : CoversAt s A v) (w : Ramanujan.Place F) :
    ∃ t : LocalField w, component w ψ (s.realize w (fun _ => t)) ≠ 1 := by
  have hb : Function.Surjective (splitCoordinates F).base := by
    intro x
    exact ⟨x 0,funext fun i => congrArg x (Subsingleton.elim 0 i)⟩
  have hf : Finite (Fiber id v) :=
    Finite.of_injective (fun _ => ()) (fun i j _ => Subtype.ext (i.property.trans j.property.symm))
  obtain ⟨t,ht⟩ := (ha F id 1 (splitCoordinates F) s A hs hb ⟨v,hf,hv⟩ w).2
  refine ⟨t,?_⟩
  have e : (splitCoordinates F).read w (Pi.single (⟨w,rfl⟩ : Fiber id w) t) =
      fun _ => t := funext fun _ => Pi.single_eq_same _ _
  dsimp only [id] at ht
  rw [e] at ht
  exact ht
