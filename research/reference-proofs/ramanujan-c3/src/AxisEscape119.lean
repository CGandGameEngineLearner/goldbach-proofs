import Polynomial119
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
open Field GroupModel InnerForms
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
variable {G : QuasiSplitModel F n} {a : InnerCocycle G.group} (P : InnerPresentation a)
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (K : BundleLevel G.group.adelic)

open Filter
variable (Λ : CenterLattice G.group k)

def AxisEscape : Prop :=
  ∀ g : ℕ → G.group.adelic, (∀ i j, i < j → ¬ repeats k P Λ K (g i) (g j)) →
    ∃ (s : ℕ → ℕ) (_ : StrictMono s) (γ : ℕ → P.rational k)
        (R U : GroupModel F n) (h : U.geom ≤ P.model.geom),
      R.geom < P.model.geom ∧ (∃ B, IsBorelOf B P.model.geom ∧ B ≤ R.geom) ∧
      IsUnipotentRadicalOf U.geom R.geom ∧ SplitModel U ∧
      ∃ S, Axes U S ⊤ ∧ ∀ c ∈ S, ∀ t, ∀ᶠ m in atTop,
        let y := (γ m).val * g (s m)
        y⁻¹ * P.transfer (adelicMap h (c t)) * y ∈ K.group

def eventualSubgroup {A B : Type} [Group A] [Group B] (f : A →* B)
    (L : Subgroup B) (y : ℕ → B) : Subgroup A where
  carrier := {x | ∀ᶠ i in atTop, (y i)⁻¹ * f x * y i ∈ L}
  one_mem' := Eventually.of_forall fun i => by simp
  mul_mem' := by
    intro x z hx hz
    filter_upwards [hx,hz] with i hi hj
    rw [map_mul,show (y i)⁻¹ * (f x * f z) * y i =
      ((y i)⁻¹ * f x * y i) * ((y i)⁻¹ * f z * y i) by group]
    exact L.mul_mem hi hj
  inv_mem' := by
    intro x hx
    filter_upwards [hx] with i hi
    rw [map_inv,show (y i)⁻¹ * (f x)⁻¹ * y i = ((y i)⁻¹ * f x * y i)⁻¹ by group]
    exact L.inv_mem hi

theorem axis_point : AxisEscape (G := G) P k K Λ → PointEscape k P Λ K := by
  · intro hs g h
    obtain ⟨s,hm,γ,R,U,j,hr,hb,hu,hsplit,S,ha,he⟩ := hs g h
    let L := eventualSubgroup (P.transfer.toMulEquiv.toMonoidHom.comp (adelicMap j))
      K.group (fun i => (γ i).val * g (s i))
    exact ⟨s,hm,γ,R,U,j,hr,hb,hu,hsplit,fun x => ha.2.2 L he (Subgroup.mem_top x)⟩
theorem point_axis : PointEscape k P Λ K → AxisEscape (G := G) P k K Λ := by
  · intro hs g h
    obtain ⟨s,hm,γ,R,U,j,hr,hb,hu,hsplit,he⟩ := hs g h
    obtain ⟨S,ha⟩ := split_axes U k hsplit
    exact ⟨s,hm,γ,R,U,j,hr,hb,hu,hsplit,S,ha,fun c _ t => he (c t)⟩
theorem axis_iff : AxisEscape (G := G) P k K Λ ↔ PointEscape k P Λ K :=
  ⟨axis_point P k K Λ, point_axis P k K Λ⟩

#print axioms axis_iff
