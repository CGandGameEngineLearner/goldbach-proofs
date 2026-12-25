module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.SystemsOfSubmodules

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u
set_option linter.unusedSectionVars false

namespace SubmoduleSystem
variable {R : Type} [CommRing R] {M N P : SubmoduleSystem.{u} R} {ι κ μ J : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]

namespace Sub
omit [Fintype ι] in
@[ext] theorem ext {A B : M.Sub ι} (h : ∀ x, x ∈ A.1 ↔ x ∈ B.1) : A = B := Subtype.ext (Submodule.ext h)
theorem iffIffConst {A B : M.Sub ι} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl
@[simp] theorem subMatrixEq (A B : M.Sub ι) : (A ⊓ B).1 = A.1 ⊓ B.1 := rfl
@[simp] theorem subMatrixEq_2 (A B : M.Sub ι) : (A ⊔ B).1 = A.1 ⊔ B.1 := rfl
@[simp] theorem subEqTop_6 : (⊤ : M.Sub ι).1 = ⊤ := rfl
@[simp] theorem subEqBot_3 : (⊥ : M.Sub ι).1 = ⊥ := rfl
@[simp] theorem arithmeticActionIdentity_14 (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).1 = A.1.map (arithmeticAction M.W t) := rfl
@[simp] theorem comapSubmoduleEqComap (t : Matrix κ ι R) (B : M.Sub κ) : (B.comap t).1 = B.1.comap (arithmeticAction M.W t) := rfl
theorem specIffTop {t : Matrix κ ι R} {A : M.Sub ι} {y} : y ∈ (A.map t).1 ↔ ∃ x ∈ A.1, arithmeticAction M.W t x = y := Iff.rfl
theorem submoduleSystemIffArithmeticAction {t : Matrix κ ι R} {B : M.Sub κ} {x} : x ∈ (B.comap t).1 ↔ arithmeticAction M.W t x ∈ B.1 := Iff.rfl
theorem directSumSubmodulesIffInl {A : M.Sub ι} {B : M.Sub κ} {x} :
    x ∈ (A.directSum B).1 ↔ (fun i => x (.inl i)) ∈ A.1 ∧ (fun k => x (.inr k)) ∈ B.1 := Iff.rfl
theorem submoduleSystemIff {A : J → M.Sub ι} {x} : x ∈ (Sub.pi A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 :=
  Submodule.mem_iInf _
theorem aevalMemSubmodule_3 {U : M.Sub Unit} {x} : x ∈ (U.pow ι).1 ↔ ∀ i, (fun _ : Unit => x i) ∈ U.1 :=
  Submodule.mem_iInf _
theorem scalarColumnImageIff {v : ι → R} {U : M.Sub Unit} {x} :
    x ∈ (U.columnImage v).1 ↔ ∃ w : M.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun i => by simp [arithmeticActionEqSum]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, funext fun i => by simp [arithmeticActionEqSum]⟩
instance : IsModularLattice (M.Sub ι) := ⟨fun {x} y {z} h => sup_inf_le_assoc_of_le (x := x.1) y.1 (z := z.1) h⟩
theorem supIdentity_2 (s : Finset J) (A : J → M.Sub ι) : (s.sup A).1 = s.sup fun j => (A j).1 :=
  Finset.apply_sup_eq_sup_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl
theorem infIdentity (s : Finset J) (A : J → M.Sub ι) : (s.inf A).1 = s.inf fun j => (A j).1 :=
  Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => A.1) (fun _ _ => rfl) rfl

theorem galoisConnectionSub_2 (t : Matrix κ ι R) : GaloisConnection (Sub.map (M := M) t) (Sub.comap t) :=
  fun _ _ => Submodule.map_le_iff_le_comap
theorem comapSubmoduleIff {t : Matrix κ ι R} {A : M.Sub ι} {B : M.Sub κ} : A.map t ≤ B ↔ A ≤ B.comap t :=
  galoisConnectionSub_2 t A B
theorem monoIdentity (t : Matrix κ ι R) {A B : M.Sub ι} (h : A ≤ B) : A.map t ≤ B.map t :=
  (galoisConnectionSub_2 t).monotone_l h
theorem monotoneSetoid (t : Matrix κ ι R) {A B : M.Sub κ} (h : A ≤ B) : A.comap t ≤ B.comap t :=
  (galoisConnectionSub_2 t).monotone_u h
theorem subDirectSumSubmodules (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊔ B).map t = A.map t ⊔ B.map t := (galoisConnectionSub_2 t).l_sup
theorem comapSubmoduleIdentity_3 (t : Matrix κ ι R) (A B : M.Sub κ) : (A ⊓ B).comap t = A.comap t ⊓ B.comap t :=
  (galoisConnectionSub_2 t).u_inf
@[simp] theorem subEqBot_2 (t : Matrix κ ι R) : (⊥ : M.Sub ι).map t = ⊥ := (galoisConnectionSub_2 t).l_bot
@[simp] theorem subEqTop_2 (t : Matrix κ ι R) : (⊤ : M.Sub κ).comap t = ⊤ := (galoisConnectionSub_2 t).u_top
theorem hIdentity (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).map s = A.map (s * t) :=
  Subtype.ext <| by simp [arithmeticActionIdentity_12, Submodule.map_comp]
theorem comapEqV (s : Matrix μ κ R) (t : Matrix κ ι R) (C : M.Sub μ) : (C.comap s).comap t = C.comap (s * t) :=
  Subtype.ext <| by simp [arithmeticActionIdentity_12, Submodule.comap_comp]
@[simp] theorem matrixEqS [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem comapIffValuation_4 [DecidableEq ι] (A : M.Sub ι) : A.comap (1 : Matrix ι ι R) = A := Subtype.ext <| by simp
@[simp] theorem matrixEqBot (A : M.Sub ι) : A.map (0 : Matrix κ ι R) = ⊥ := Subtype.ext <| by simp
@[simp] theorem comapSubmoduleEqTop (B : M.Sub κ) : B.comap (0 : Matrix κ ι R) = ⊤ := Subtype.ext <| by simp
theorem comapSubmoduleIdentity_2 (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) : (A ⊓ B.comap t).map t = A.map t ⊓ B :=
  Subtype.ext Submodule.map_inf_eq_map_inf_comap.symm
theorem comapSubmoduleEqSub (t : Matrix κ ι R) (B : M.Sub κ) : (B.comap t).map t = (⊤ : M.Sub ι).map t ⊓ B := by
  rw [← comapSubmoduleIdentity_2, top_inf_eq]
theorem algebraMapEqI (t : Matrix κ ι R) (A : M.Sub ι) : (A.map t).comap t = A ⊔ (⊥ : M.Sub κ).comap t :=
  Subtype.ext (Submodule.comap_map_eq _ _)
theorem comapSubmoduleIdentity [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (h' : s * t = 1) (A : M.Sub ι) : A.map t = A.comap s := by
  refine le_antisymm (comapSubmoduleIff.2 ?_) ?_
  · rw [comapEqV, h', comapIffValuation_4]
  · intro y hy
    exact ⟨_, hy, by rw [arithmeticActionIdentity_4, h, arithmeticActionEqEval]⟩
theorem comapSubmoduleIff_2 {f : κ → ι} {B : M.Sub κ} {x} : x ∈ (B.comap (selImpl R f)).1 ↔ x ∘ f ∈ B.1 := by
  rw [submoduleSystemIffArithmeticAction, arithmeticActionIdentity_7]
theorem selIff {f : κ → ι} {A : M.Sub ι} {y} : y ∈ (A.map (selImpl R f)).1 ↔ ∃ x ∈ A.1, x ∘ f = y := by
  simp only [specIffTop, arithmeticActionIdentity_7]
theorem directSumSubmodulesEqComap (A : M.Sub ι) (B : M.Sub κ) : A.directSum B = A.comap (selImpl R Sum.inl) ⊓ B.comap (selImpl R Sum.inr) :=
  Sub.ext fun _ => directSumSubmodulesIffInl.trans (and_congr comapSubmoduleIff_2.symm comapSubmoduleIff_2.symm)
theorem subEqUniv (A : J → M.Sub ι) : Sub.pi A = Finset.univ.inf fun j => (A j).comap (selImpl R fun i => (i, j)) :=
  Sub.ext fun x => by
    simp only [submoduleSystemIff, infIdentity, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, comapSubmoduleIff_2]
    rfl
theorem powEqENNReal (U : M.Sub Unit) : U.pow ι = Finset.univ.inf fun i => U.comap (selImpl R fun _ : Unit => i) :=
  Sub.ext fun x => by
    simp only [aevalMemSubmodule_3, infIdentity, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, comapSubmoduleIff_2]
    rfl
theorem directSumSubmodulesBound {A A' : M.Sub ι} {B B' : M.Sub κ} (h : A ≤ A') (h' : B ≤ B') : A.directSum B ≤ A'.directSum B' :=
  fun _ hx => ⟨h hx.1, h' hx.2⟩
theorem subBound_5 {A B : J → M.Sub ι} (h : ∀ j, A j ≤ B j) : Sub.pi A ≤ Sub.pi B :=
  fun _ hx => submoduleSystemIff.2 fun j => h j (submoduleSystemIff.1 hx j)
theorem spanBound_2 {U V : M.Sub Unit} (h : U ≤ V) : U.pow ι ≤ V.pow ι :=
  fun _ hx => aevalMemSubmodule_3.2 fun j => h (aevalMemSubmodule_3.1 hx j)
theorem scalarColumnImageInclusion (v : ι → R) {U V : M.Sub Unit} (h : U ≤ V) : U.columnImage v ≤ V.columnImage v := monoIdentity _ h
@[simp] theorem subEqTop_11 : (⊤ : M.Sub ι).directSum (⊤ : M.Sub κ) = ⊤ := by simp [directSumSubmodulesEqComap]
@[simp] theorem subEqTop_7 : Sub.pi (fun _ : J => (⊤ : M.Sub ι)) = ⊤ := top_unique fun _ _ => submoduleSystemIff.2 fun _ => trivial
@[simp] theorem subEqTop_3 : (⊤ : M.Sub Unit).pow ι = ⊤ := top_unique fun _ _ => aevalMemSubmodule_3.2 fun _ => trivial
@[simp] theorem subEqBot_12 : (⊥ : M.Sub ι).directSum (⊥ : M.Sub κ) = ⊥ := bot_unique fun x hx => by
  funext k; cases k with
  | inl i => exact congrFun (show x ∘ Sum.inl = 0 from hx.1) i
  | inr i => exact congrFun (show x ∘ Sum.inr = 0 from hx.2) i
@[simp] theorem subEqBot_10 : Sub.pi (fun _ : J => (⊥ : M.Sub ι)) = ⊥ := bot_unique fun x hx => by
  funext p; exact congrFun (show (fun i => x (i, p.2)) = 0 from submoduleSystemIff.1 hx p.2) p.1
@[simp] theorem subEqBot_8 : (⊥ : M.Sub Unit).pow ι = ⊥ := bot_unique fun x hx => by
  funext i; exact congrFun (show (fun _ : Unit => x i) = 0 from aevalMemSubmodule_3.1 hx i) ()
theorem directSumSubmodulesIdentity_3 (A A' : M.Sub ι) (B B' : M.Sub κ) : A.directSum B ⊓ A'.directSum B' = (A ⊓ A').directSum (B ⊓ B') := by
  simp only [directSumSubmodulesEqComap, comapSubmoduleIdentity_3]; ac_rfl
theorem subIdentity_8 (A B : J → M.Sub ι) : (Sub.pi fun j => A j ⊓ B j) = Sub.pi A ⊓ Sub.pi B :=
  Sub.ext fun x => by simp only [subMatrixEq, Submodule.mem_inf, submoduleSystemIff, forall_and]
theorem subSubmoduleEq (U V : M.Sub Unit) : (U ⊓ V).pow ι = U.pow ι ⊓ V.pow ι :=
  Sub.ext fun x => by simp only [subMatrixEq, Submodule.mem_inf, aevalMemSubmodule_3, forall_and]
theorem subIdentity_10 (A B : J → M.Sub ι) : (Sub.pi fun j => A j ⊔ B j) = Sub.pi A ⊔ Sub.pi B := by
  refine le_antisymm (fun x hx => ?_) (sup_le (subBound_5 fun _ => le_sup_left) (subBound_5 fun _ => le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (submoduleSystemIff.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2 p.1, submoduleSystemIff.2 ha, fun p => b p.2 p.1, submoduleSystemIff.2 hb,
    funext fun p => congrFun (e p.2) p.1⟩
theorem leAntisymmSupLeEq (U V : M.Sub Unit) : (U ⊔ V).pow ι = U.pow ι ⊔ V.pow ι := by
  refine le_antisymm (fun x hx => ?_) (sup_le (spanBound_2 le_sup_left) (spanBound_2 le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (aevalMemSubmodule_3.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun i => a i (), aevalMemSubmodule_3.2 ha, fun i => b i (), aevalMemSubmodule_3.2 hb,
    funext fun i => congrFun (e i) ()⟩
theorem directSumSubmodulesIdentity_5 (A A' : M.Sub ι) (B B' : M.Sub κ) : (A ⊔ A').directSum (B ⊔ B') = A.directSum B ⊔ A'.directSum B' := by
  refine le_antisymm (fun x hx => ?_)
    (sup_le (directSumSubmodulesBound le_sup_left le_sup_left) (directSumSubmodulesBound le_sup_right le_sup_right))
  obtain ⟨a, ha, a', ha', e⟩ := Submodule.mem_sup.1 hx.1
  obtain ⟨b, hb, b', hb', e'⟩ := Submodule.mem_sup.1 hx.2
  refine Submodule.mem_sup.2 ⟨Sum.elim a b, ⟨ha, hb⟩, Sum.elim a' b', ⟨ha', hb'⟩, funext fun k => ?_⟩
  cases k with
  | inl i => exact congrFun e i
  | inr i => exact congrFun e' i
theorem scalarColumnImageIdentity_3 (t : Matrix κ ι R) (v : ι → R) (U : M.Sub Unit) : (U.columnImage v).map t = U.columnImage (t.mulVec v) := by
  rw [columnImage, hIdentity]; rfl
end Sub

namespace Hom
@[ext] theorem ext {φ ψ : M.Hom N} (h : ∀ ι [Fintype ι] A, φ.app ι A = ψ.app ι A) : φ = ψ := by
  cases φ; cases ψ
  congr
  funext ι _
  exact BoundedLatticeHom.ext (h ι)
protected def idImpl (M : SubmoduleSystem.{u} R) : M.Hom M := ⟨fun _ _ => BoundedLatticeHom.id _, fun _ _ => rfl, fun _ _ => rfl⟩
def comp (ψ : N.Hom P) (φ : M.Hom N) : M.Hom P where
  app ι _ := (ψ.app ι).comp (φ.app ι)
  app_map t A := by simp only [BoundedLatticeHom.comp_apply, φ.app_map, ψ.app_map]
  app_comap t A := by simp only [BoundedLatticeHom.comp_apply, φ.app_comap, ψ.app_comap]
@[simp] theorem appEqA (A : M.Sub ι) : (Hom.idImpl M).app ι A = A := rfl
@[simp] theorem appIdentity_10 (ψ : N.Hom P) (φ : M.Hom N) (A : M.Sub ι) : (ψ.comp φ).app ι A = ψ.app ι (φ.app ι A) := rfl
variable (φ : M.Hom N)
@[simp] theorem appIdentity (A B : M.Sub ι) : φ.app ι (A ⊓ B) = φ.app ι A ⊓ φ.app ι B := InfHomClass.map_inf _ A B
@[simp] theorem appIdentity_3 (A B : M.Sub ι) : φ.app ι (A ⊔ B) = φ.app ι A ⊔ φ.app ι B := SupHomClass.map_sup _ A B
@[simp] theorem appEqTop : φ.app ι ⊤ = ⊤ := (φ.app ι).map_top'
@[simp] theorem appEqBot : φ.app ι ⊥ = ⊥ := (φ.app ι).map_bot'
theorem appEqSup (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.sup A) = s.sup fun j => φ.app ι (A j) :=
  map_finset_sup _ s A
theorem appEqInf (s : Finset J) (A : J → M.Sub ι) : φ.app ι (s.inf A) = s.inf fun j => φ.app ι (A j) :=
  map_finset_inf _ s A
theorem mono {A B : M.Sub ι} (h : A ≤ B) : φ.app ι A ≤ φ.app ι B := OrderHomClass.mono _ h
theorem appIdentity_9 (A : M.Sub ι) (B : M.Sub κ) : φ.app _ (A.directSum B) = (φ.app ι A).directSum (φ.app κ B) := by
  simp only [Sub.directSumSubmodulesEqComap, appIdentity, φ.app_comap]
theorem appEqSub (A : J → M.Sub ι) : φ.app _ (Sub.pi A) = Sub.pi fun j => φ.app ι (A j) := by
  simp only [Sub.subEqUniv, map_finset_inf, Function.comp_def, φ.app_comap]
theorem appIdentity_11 (U : M.Sub Unit) : φ.app ι (U.pow ι) = (φ.app Unit U).pow ι := by
  simp only [Sub.powEqENNReal, map_finset_inf, Function.comp_def, φ.app_comap]
theorem appIdentity_6 (v : ι → R) (U : M.Sub Unit) : φ.app ι (U.columnImage v) = (φ.app Unit U).columnImage v := φ.app_map _ U
theorem matrixNeNatAbs {𝒰 : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)} (h : ∀ U ∈ 𝒰, GeneratedBy 𝒱 Unit (φ.app Unit U))
    {A : M.Sub ι} (hA : GeneratedBy 𝒰 ι A) : GeneratedBy 𝒱 ι (φ.app ι A) := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [appEqBot]; exact .bot _
  | inf _ _ a b => rw [appIdentity]; exact a.inf b
  | sup _ _ a b => rw [appIdentity_3]; exact a.sup b
  | map t _ a => rw [φ.app_map]; exact a.map t
  | comap t _ a => rw [φ.app_comap]; exact a.comap t
theorem appIdentity_15 {ψ : M.Hom N} {𝒰 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U)
    {A : M.Sub ι} (hA : GeneratedBy 𝒰 ι A) : φ.app ι A = ψ.app ι A := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [appEqBot, appEqBot]
  | inf _ _ a b => rw [appIdentity, appIdentity, a, b]
  | sup _ _ a b => rw [appIdentity_3, appIdentity_3, a, b]
  | map t _ a => rw [φ.app_map, ψ.app_map, a]
  | comap t _ a => rw [φ.app_comap, ψ.app_comap, a]
end Hom

namespace GeneratedBy
variable {𝒰 : Set (M.Sub Unit)}
theorem top (ι : Type) [Fintype ι] : GeneratedBy 𝒰 ι ⊤ := by
  simpa using (GeneratedBy.bot (𝒰 := 𝒰) ι).comap (0 : Matrix ι ι R)
theorem subringMemSup (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, GeneratedBy 𝒰 ι (A j)) : GeneratedBy 𝒰 ι (s.sup A) :=
  Finset.sup_induction (.bot ι) (fun _ a _ b => a.sup b) h
theorem infGtPow (s : Finset J) {A : J → M.Sub ι} (h : ∀ j ∈ s, GeneratedBy 𝒰 ι (A j)) : GeneratedBy 𝒰 ι (s.inf A) :=
  Finset.inf_induction (.top ι) (fun _ a _ b => a.inf b) h
theorem directSumSubmodules {A : M.Sub ι} {B : M.Sub κ} (a : GeneratedBy 𝒰 ι A) (b : GeneratedBy 𝒰 κ B) : GeneratedBy 𝒰 _ (A.directSum B) := by
  rw [Sub.directSumSubmodulesEqComap]; exact (a.comap _).inf (b.comap _)
theorem productSubmodules {A : J → M.Sub ι} (h : ∀ j, GeneratedBy 𝒰 ι (A j)) : GeneratedBy 𝒰 _ (Sub.pi A) := by
  rw [Sub.subEqUniv]; exact infGtPow _ fun j _ => (h j).comap _
theorem mono {𝒱 : Set (M.Sub Unit)} (h : ∀ U ∈ 𝒰, GeneratedBy 𝒱 Unit U) {A : M.Sub ι} (hA : GeneratedBy 𝒰 ι A) : GeneratedBy 𝒱 ι A :=
  (Hom.idImpl M).matrixNeNatAbs h hA
end GeneratedBy

namespace Action
variable {G : Type} [Group G] (a : Action G M)
@[simp] theorem appEqS (g : G) (A : M.Sub ι) : (a.hom g⁻¹).app ι ((a.hom g).app ι A) = A := by
  rw [← a.mul, inv_mul_cancel, a.one]
@[simp] theorem appEqS_2 (g : G) (A : M.Sub ι) : (a.hom g).app ι ((a.hom g⁻¹).app ι A) = A := by
  rw [← a.mul, mul_inv_cancel, a.one]
def subInProof_109 (g : G) (ι : Type) [Fintype ι] : M.Sub ι ≃o M.Sub ι where
  toFun := (a.hom g).app ι
  invFun := (a.hom g⁻¹).app ι
  left_inv := a.appEqS g
  right_inv := a.appEqS_2 g
  map_rel_iff' := ⟨fun h => by simpa using (a.hom g⁻¹).mono h, (a.hom g).mono⟩
@[simp] theorem appIdentity_26 (g : G) (A : M.Sub ι) : a.subInProof_109 g ι A = (a.hom g).app ι A := rfl
def comapSubmodule {H : Type} [Group H] (f : H →* G) : Action H M where
  hom h := a.hom (f h)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
end Action
end SubmoduleSystem

end ArithmeticProofFramework
