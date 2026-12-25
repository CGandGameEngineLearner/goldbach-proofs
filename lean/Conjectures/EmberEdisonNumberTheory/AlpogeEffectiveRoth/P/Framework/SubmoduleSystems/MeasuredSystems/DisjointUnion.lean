module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.ComapSubmodule2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.CompLeftFromRowsTheory
open SubmoduleSystem
universe u
variable {R : Type} [CommRing R] {M N : SubmoduleSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def InrInlCondition_4 (Γ : M.Sub (Unit ⊕ Unit)) (f : M.W →ₗ[R] M.W) : Prop := ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ()))

theorem InrInlCondition_4.subEq {Γ Δ : M.Sub (Unit ⊕ Unit)} {f} (h : InrInlCondition_4 Γ f) (h' : InrInlCondition_4 Δ f) : Γ = Δ :=
  Sub.ext fun x => (h x).trans (h' x).symm

theorem InrInlCondition_4.heightEqFinrank_4 {Γ : M.Sub (Unit ⊕ Unit)} {f g} (h : InrInlCondition_4 Γ f) (h' : InrInlCondition_4 Γ g) : f = g :=
  LinearMap.ext fun w => (h' (Sum.elim (fun _ => w) fun _ => f w)).1 ((h _).2 rfl)

theorem InrInlCondition_4.disjointUnionImpl {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : InrInlCondition_4 Γ f) : Γ.map (selImpl R Sum.inl) = ⊤ :=
  top_unique fun y _ => Sub.selIff.2 ⟨Sum.elim y fun _ => f (y ()), (h _).2 rfl, rfl⟩

theorem InrInlCondition_4.derivativeEqHahnSeries {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : InrInlCondition_4 Γ f) :
    Γ ⊓ Sub.comap (selImpl R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
  have left : x (.inl ()) = 0 := congrFun (Sub.comapSubmoduleIff_2.1 hx.2) ()
  have right : x (.inr ()) = 0 := by rw [(h x).1 hx.1, left, map_zero]
  funext k
  cases k
  exacts [left, right]

theorem existsLinearMapProj {Γ : M.Sub (Unit ⊕ Unit)} (total : Γ.map (selImpl R Sum.inl) = ⊤)
    (single : Γ ⊓ Sub.comap (selImpl R Sum.inl) ⊥ = ⊥) : ∃ f, InrInlCondition_4 Γ f := by
  let p : Γ.1 →ₗ[R] M.W := LinearMap.proj (Sum.inl ()) ∘ₗ Γ.1.subtype
  have inj : Function.Injective p := (injective_iff_map_eq_zero p).2 fun x hx =>
    Subtype.ext (single.le ⟨x.2, Sub.comapSubmoduleIff_2.2 (funext fun _ => hx)⟩)
  have surj : Function.Surjective p := fun w => by
    have mem : (fun _ => w) ∈ (Γ.map (selImpl R Sum.inl)).1 := total.ge trivial
    obtain ⟨x, hx, e⟩ := Sub.selIff.1 mem
    exact ⟨⟨x, hx⟩, congrFun e ()⟩
  let e := LinearEquiv.ofBijective p ⟨inj, surj⟩
  refine ⟨LinearMap.proj (Sum.inr ()) ∘ₗ Γ.1.subtype ∘ₗ e.symm.toLinearMap, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact congrArg (fun y : Γ.1 => y.1 (.inr ())) (e.symm_apply_apply ⟨x, hx⟩).symm
  · refine Set.mem_of_eq_of_mem (funext fun k => ?_) (e.symm (x (.inl ()))).2
    cases k
    exacts [(e.apply_symm_apply _).symm, hx]

theorem InrInlCondition_4.eNNRealIdentity {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : InrInlCondition_4 Γ f) (φ : M.Hom N) : ∃ g, InrInlCondition_4 (φ.app _ Γ) g :=
  existsLinearMapProj (by rw [← φ.app_map, h.disjointUnionImpl, φ.appEqTop])
    (by rw [← φ.appEqBot, ← φ.app_comap, ← φ.appIdentity, h.derivativeEqHahnSeries, φ.appEqBot])

def evalEqZero (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) : M.Sub μ := Γ.comap (selImpl R (Sum.elim (fun _ => a) fun _ => b))

theorem InrInlCondition_4.iffSub_6 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : InrInlCondition_4 Γ f) {a b : μ} {x} :
    x ∈ (evalEqZero Γ a b).1 ↔ x b = f (x a) := Sub.comapSubmoduleIff_2.trans (h _)

theorem appIdentity_50 (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) (a b : μ) :
    φ.app μ (evalEqZero Γ a b) = evalEqZero (φ.app _ Γ) a b := φ.app_comap _ Γ

def subInProof_154 (M : SubmoduleSystem.{u} R) (r : R) : M.Sub (Unit ⊕ Unit) :=
  Sub.comap (selImpl R Sum.inr - r • selImpl R Sum.inl) (⊥ : M.Sub Unit)

theorem algebraMapEnd (r : R) : InrInlCondition_4 (subInProof_154 M r) (algebraMap R (Module.End R M.W) r) := fun x => by
  rw [subInProof_154, Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_8, actIdentity, arithmeticActionIdentity_7, arithmeticActionIdentity_7, Sub.subEqBot_3, Submodule.mem_bot,
    sub_eq_zero]
  exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩

theorem appIdentity_39 (φ : M.Hom N) (r : R) : φ.app _ (subInProof_154 M r) = subInProof_154 N r := by
  rw [subInProof_154, φ.app_comap, φ.appEqBot, subInProof_154]

def subInProof_149 (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (evalEqZero Δ (0 : Fin 3) 1 ⊓ evalEqZero Γ 1 2).map (selImpl R (Sum.elim (fun _ => 0) fun _ => 2))

theorem InrInlCondition_4.mul {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : InrInlCondition_4 Γ f) (hg : InrInlCondition_4 Δ g) :
    InrInlCondition_4 (subInProof_149 Γ Δ) (f * g) := fun x => Sub.selIff.trans <| by
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact (hf.iffSub_6.1 h₂).trans (congrArg f (hg.iffSub_6.1 h₁))
  · intro hx
    refine ⟨![x (.inl ()), g (x (.inl ())), x (.inr ())], ⟨hg.iffSub_6.2 rfl, hf.iffSub_6.2 hx⟩, funext fun k => ?_⟩
    cases k <;> rfl

theorem appIdentity_38 (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (subInProof_149 Γ Δ) = subInProof_149 (φ.app _ Γ) (φ.app _ Δ) := by
  rw [subInProof_149, φ.app_map, φ.appIdentity, appIdentity_50, appIdentity_50, subInProof_149]

def subInProof_160 (Γ Δ : M.Sub (Unit ⊕ Unit)) : M.Sub (Unit ⊕ Unit) :=
  (evalEqZero Γ (0 : Fin 3) 1 ⊓ evalEqZero Δ 0 2).map
    (Matrix.fromRows (selImpl R fun _ => 0) (selImpl R (fun _ => 1) + selImpl R fun _ => 2))

theorem InrInlCondition_4.add {Γ Δ : M.Sub (Unit ⊕ Unit)} {f g : Module.End R M.W} (hf : InrInlCondition_4 Γ f) (hg : InrInlCondition_4 Δ g) :
    InrInlCondition_4 (subInProof_160 Γ Δ) (f + g) := fun x => Sub.specIffTop.trans <| by
  simp only [arithmeticActionEqElim, arithmeticActionIdentity_5, arithmeticActionIdentity_7]
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact congrArg₂ (· + ·) (hf.iffSub_6.1 h₁) (hg.iffSub_6.1 h₂)
  · intro hx
    refine ⟨![x (.inl ()), f (x (.inl ())), g (x (.inl ()))], ⟨hf.iffSub_6.2 rfl, hg.iffSub_6.2 rfl⟩,
      funext fun k => ?_⟩
    cases k
    exacts [rfl, hx.symm]

theorem appIdentity_37 (φ : M.Hom N) (Γ Δ : M.Sub (Unit ⊕ Unit)) :
    φ.app _ (subInProof_160 Γ Δ) = subInProof_160 (φ.app _ Γ) (φ.app _ Δ) := by
  rw [subInProof_160, φ.app_map, φ.appIdentity, appIdentity_50, appIdentity_50, subInProof_160]

def subInProof_128 (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) : M.Sub κ := (G ⊓ A.comap (selImpl R Sum.inl)).map (selImpl R Sum.inr)
def subInProof_126 (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) : M.Sub ι := (G ⊓ B.comap (selImpl R Sum.inr)).map (selImpl R Sum.inl)

section
variable {G : M.Sub (ι ⊕ κ)} {F : (ι → M.W) →ₗ[R] (κ → M.W)}
  (hG : ∀ x, x ∈ G.1 ↔ (fun k => x (.inr k)) = F fun i => x (.inl i))
include hG

theorem submoduleSubEq (A : M.Sub ι) : (subInProof_128 G A).1 = A.1.map F := Submodule.ext fun y => Sub.selIff.trans
  ⟨fun ⟨x, hx, e⟩ => ⟨_, Sub.comapSubmoduleIff_2.1 hx.2, ((hG x).1 hx.1).symm.trans e⟩,
    fun ⟨x, hx, e⟩ => ⟨Sum.elim x y, ⟨(hG _).2 e.symm, Sub.comapSubmoduleIff_2.2 hx⟩, rfl⟩⟩

theorem comapIdentity_12 (B : M.Sub κ) : (subInProof_126 G B).1 = B.1.comap F :=
  Submodule.ext fun y => Sub.selIff.trans
    ⟨by rintro ⟨x, hx, rfl⟩
        exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem ((hG x).1 hx.1).symm (Sub.comapSubmoduleIff_2.1 hx.2)),
      fun hy => ⟨Sum.elim y (F y), ⟨(hG _).2 rfl, Sub.comapSubmoduleIff_2.2 hy⟩, rfl⟩⟩
end

theorem appIdentity_36 (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (A : M.Sub ι) :
    φ.app κ (subInProof_128 G A) = subInProof_128 (φ.app _ G) (φ.app ι A) := by
  rw [subInProof_128, φ.app_map, φ.appIdentity, φ.app_comap, subInProof_128]

theorem appIdentity_32 (φ : M.Hom N) (G : M.Sub (ι ⊕ κ)) (B : M.Sub κ) :
    φ.app ι (subInProof_126 G B) = subInProof_126 (φ.app _ G) (φ.app κ B) := by
  rw [subInProof_126, φ.app_map, φ.appIdentity, φ.app_comap, subInProof_126]

def subInProof_119 (ι : Type) [Fintype ι] (Γ : M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ ι) :=
  Finset.univ.inf fun i => evalEqZero Γ (.inl i) (.inr i)

theorem InrInlCondition_4.inrIff_7 {Γ : M.Sub (Unit ⊕ Unit)} {f} (h : InrInlCondition_4 Γ f) (x) :
    x ∈ (subInProof_119 ι Γ).1 ↔ (fun i => x (.inr i)) = f.compLeft ι fun i => x (.inl i) := by
  simp only [subInProof_119, Sub.infIdentity, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, h.iffSub_6]
  exact funext_iff.symm

theorem appIdentity_27 (φ : M.Hom N) (Γ : M.Sub (Unit ⊕ Unit)) : φ.app _ (subInProof_119 ι Γ) = subInProof_119 ι (φ.app _ Γ) := by
  simp only [subInProof_119, φ.appEqInf, appIdentity_50]

def subInProof_115 (Γ : κ → ι → M.Sub (Unit ⊕ Unit)) : M.Sub (ι ⊕ κ) :=
  (Finset.univ.inf fun p : κ × ι => evalEqZero (Γ p.1 p.2) (Sum.inl p.2 : ι ⊕ κ × ι) (.inr p)).map
    (Matrix.fromRows (selImpl R Sum.inl) (Matrix.fromCols 0 (selImpl R Prod.fst).transpose))

theorem inrIff_8 {Γ : κ → ι → M.Sub (Unit ⊕ Unit)} {f : κ → ι → M.W →ₗ[R] M.W}
    (h : ∀ k i, InrInlCondition_4 (Γ k i) (f k i)) (x) :
    x ∈ (subInProof_115 Γ).1 ↔ ∀ k, x (.inr k) = ∑ i, f k i (x (.inl i)) := by
  have fibre : ∀ (z : κ × ι → M.W) k, arithmeticAction M.W (selImpl R Prod.fst).transpose z k = ∑ i, z (k, i) := fun z k => by
    classical
    simp [arithmeticActionEqSum, selImpl, Fintype.sum_prod_type_right]
  simp only [subInProof_115, Sub.specIffTop, Sub.infIdentity, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    (h _ _).iffSub_6, arithmeticActionEqElim, arithmeticActionIdentity_6, arithmeticActionEqZero, zero_add, arithmeticActionIdentity_7]
  constructor
  · rintro ⟨y, hy, rfl⟩ k
    exact (fibre _ k).trans (Finset.sum_congr rfl fun i _ => hy (k, i))
  · intro hx
    refine ⟨Sum.elim (fun i => x (.inl i)) fun p => f p.1 p.2 (x (.inl p.2)), fun _ => rfl, funext fun k => ?_⟩
    cases k with
    | inl i => rfl
    | inr k => exact (fibre _ k).trans (hx k).symm

theorem recDistinct {A B : M.Sub Unit} (h : IsCompl A B) : ∃ (Γ : M.Sub (Unit ⊕ Unit)) (e : M.W →ₗ[R] M.W),
    InrInlCondition_4 Γ e ∧ ∀ w v, v = e w ↔ (fun _ => v) ∈ A.1 ∧ (fun _ => w - v) ∈ B.1 := by
  let Γ : M.Sub (Unit ⊕ Unit) := A.comap (selImpl R Sum.inr) ⊓ B.comap (selImpl R Sum.inl - selImpl R Sum.inr)
  have mem : ∀ x, x ∈ Γ.1 ↔ x ∘ Sum.inr ∈ A.1 ∧ x ∘ Sum.inl - x ∘ Sum.inr ∈ B.1 := fun x =>
    and_congr Sub.comapSubmoduleIff_2 (by rw [SetLike.mem_coe, Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity_8, arithmeticActionIdentity_7, arithmeticActionIdentity_7])
  have total : Γ.map (selImpl R Sum.inl) = ⊤ := top_unique fun y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h.sup_eq_top.ge hy)
    exact Sub.selIff.2 ⟨Sum.elim (a + b) a, (mem _).2 ⟨ha, by simpa using hb⟩, rfl⟩
  have single : Γ ⊓ Sub.comap (selImpl R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
    have left : x ∘ Sum.inl = 0 := Sub.comapSubmoduleIff_2.1 hx.2
    obtain ⟨ha, hb⟩ := (mem x).1 hx.1
    have right : x ∘ Sum.inr = 0 := h.inf_eq_bot.le ⟨ha, by simpa [left] using hb⟩
    funext k
    cases k
    exacts [congrFun left _, congrFun right _]
  obtain ⟨e, he⟩ := existsLinearMapProj total single
  exact ⟨Γ, e, he, fun w v => (he (Sum.elim (fun _ => w) fun _ => v)).symm.trans (mem _)⟩

end ArithmeticProofFramework.CompLeftFromRowsTheory
