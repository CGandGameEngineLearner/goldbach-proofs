
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.SpinIsomorphism

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

namespace Blocks
open Matrix ClassicalGroups

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def block (A : Matrix I I ℂ) (B : Matrix J J ℂ) : Matrix (I ⊕ J) (I ⊕ J) ℂ :=
  fromBlocks A 0 0 B

omit [DecidableEq I] [DecidableEq J] in
theorem block_mul (A C : Matrix I I ℂ) (B D : Matrix J J ℂ) :
    block A B * block C D = block (A*C) (B*D) := by
  simp [block,fromBlocks_multiply]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem block_inj {A C : Matrix I I ℂ} {B D : Matrix J J ℂ} :
    block A B = block C D ↔ A = C ∧ B = D := by simp [block,fromBlocks_inj]

def signMat (I J : Type) [DecidableEq I] [DecidableEq J] :=
  block (1 : Matrix I I ℂ) (-1 : Matrix J J ℂ)

theorem sign_square : signMat I J * signMat I J = 1 := by
  rw [signMat,block_mul,one_mul,neg_mul_neg,one_mul]
  exact fromBlocks_one

theorem commutes_iff (M : Matrix (I ⊕ J) (I ⊕ J) ℂ) :
    Commute M (signMat I J) ↔ M = block M.toBlocks₁₁ M.toBlocks₂₂ := by
  generalize e : M.toBlocks₁₁ = A
  generalize f : M.toBlocks₂₂ = D
  have H := fromBlocks_toBlocks M
  rw [e,f] at H
  generalize M.toBlocks₁₂ = B, M.toBlocks₂₁ = C at H
  rw [← H]
  simp [Commute, SemiconjBy, signMat,block,fromBlocks_multiply,fromBlocks_inj]
  constructor
  · rintro ⟨b,c⟩
    refine ⟨?_,?_⟩
    · ext i j
      have h := congrFun (congrFun b i) j
      rw [Matrix.neg_apply] at h
      change B i j = 0
      linear_combination -h/2
    · ext i j
      have h := congrFun (congrFun c i) j
      rw [Matrix.neg_apply] at h
      change C i j = 0
      linear_combination h/2
  · rintro ⟨rfl,rfl⟩
    simp

variable (P : Matrix I I ℂ) (Q : Matrix J J ℂ)

def pair : (special P) × (special Q) →* GLc (I ⊕ J) :=
  MonoidHom.toHomUnits
    { toFun := fun g => block g.1.val.val g.2.val.val
      map_one' := fromBlocks_one
      map_mul' := fun _ _ => (block_mul _ _ _ _).symm }

theorem det_one {P : Matrix I I ℂ} (g : special P) : g.val.val.det = 1 :=
  congrArg Units.val (show GeneralLinearGroup.det g.val = 1 from g.property.2)

omit [DecidableEq I] [DecidableEq J] in
theorem block_iso (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    (block A B)ᵀ * block P Q * block A B = block P Q ↔
    Aᵀ * P * A = P ∧ Bᵀ * Q * B = Q := by
  rw [show (block A B)ᵀ = block Aᵀ Bᵀ by simp [block,fromBlocks_transpose],
    block_mul,block_mul,block_inj]

def includePair : (special P) × (special Q) →* special (block P Q) :=
  (pair P Q).codRestrict _ (by
    intro g
    refine ⟨(block_iso P Q _ _).mpr ⟨g.1.property.1,g.2.property.1⟩,Units.ext ?_⟩
    change (block g.1.val.val g.2.val.val).det = 1
    rw [block,det_fromBlocks_zero₂₁,det_one,det_one,one_mul])

theorem injective : Function.Injective (includePair P Q) := by
  intro g h e
  have E : block g.1.val.val g.2.val.val = block h.1.val.val h.2.val.val :=
    congrArg (fun x => x.val.val) e
  exact Prod.ext (Subtype.ext (Units.ext (block_inj.mp E).1))
    (Subtype.ext (Units.ext (block_inj.mp E).2))

/-- Component test: the first orthogonal block preserves orientation.
The second sign is forced by the ambient determinant. -/
theorem component (g : special (block P Q)) :
    g ∈ (includePair P Q).range ↔ Commute g.val.val (signMat I J) ∧
      g.val.val.toBlocks₁₁.det = 1 := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(commutes_iff _).mpr rfl,det_one x.1⟩
  · rintro ⟨hc,ha⟩
    have h := (commutes_iff _).mp hc
    have e := det_one g
    rw [h,block,det_fromBlocks_zero₂₁,ha,one_mul] at e
    have H : g.val.valᵀ * block P Q * g.val.val = block P Q := g.property.1
    rw [h,block_iso] at H
    let a : special P := ⟨GeneralLinearGroup.mkOfDetNeZero _ (ha.trans_ne one_ne_zero),
      H.1,Units.ext ha⟩
    let b : special Q := ⟨GeneralLinearGroup.mkOfDetNeZero _ (e.trans_ne one_ne_zero),
      H.2,Units.ext e⟩
    exact ⟨(a,b),Subtype.ext (Units.ext h.symm)⟩

def element (even : Even (Fintype.card J)) : special (block P Q) := by
  let u : GLc (I ⊕ J) := ⟨signMat I J,signMat I J,sign_square,sign_square⟩
  refine ⟨u,(block_iso P Q _ _).mpr (by simp),Units.ext ?_⟩
  change (signMat I J).det = 1
  rw [signMat,block,det_fromBlocks_zero₂₁,Matrix.det_one,det_neg,Matrix.det_one,even.neg_one_pow,one_mul,one_mul]

def xi (Γ : Type) [Group Γ] := LHom.split Γ (includePair P Q)

theorem embedding (Γ : Type) [Group Γ] : Function.Injective (xi P Q Γ).hom :=
  LHom.injective _ (injective P Q)

def s14 : SO₅ := element (1 : Matrix Unit Unit ℂ) orth (by decide)
def unitSO : special (1 : Matrix Unit Unit ℂ) := 1

theorem trivial (g : special (1 : Matrix Unit Unit ℂ)) : g = 1 := by
  apply Subtype.ext
  apply GeneralLinearGroup.ext
  rintro ⟨⟩ ⟨⟩
  have e := det_one g
  simpa [det_unique] using e

def so4Inclusion : SO₄ →* SO₅ :=
  (includePair (1 : Matrix Unit Unit ℂ) orth).comp
    ((1 : SO₄ →* special (1 : Matrix Unit Unit ℂ)).prod (MonoidHom.id _))

theorem so4_connected (g : SO₅) : g ∈ so4Inclusion.range ↔
    Commute g s14 ∧ g.val.val.toBlocks₁₁.det = 1 := by
  have eq : Commute g s14 ↔ Commute g.val.val (signMat Unit (Fin 4)) :=
    ⟨fun h => congrArg (fun x : SO₅ => x.val.val) h.eq,
     fun h => Subtype.ext (Units.ext h.eq)⟩
  rw [eq,← component (1 : Matrix Unit Unit ℂ) orth g]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(1,x),rfl⟩
  · rintro ⟨⟨a,x⟩,rfl⟩
    rw [trivial a]
    exact ⟨x,rfl⟩

def s32 := element (1 : Matrix (Fin 3) (Fin 3) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) (by decide)

end Blocks

end LanglandsGroups.EndoscopyLGroup
