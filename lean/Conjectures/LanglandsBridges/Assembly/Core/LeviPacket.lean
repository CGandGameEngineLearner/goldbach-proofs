import Conjectures.LanglandsBridges.Assembly.Core.ExcursionSpectrum
import Conjectures.LanglandsBridges.Assembly.Core.LeviNorm
noncomputable section
namespace LiuSynthesis
variable {H W : Type} [Group H] [Group W] {α : W →* MulAut H}

/-- Dual Levi and excursion inputs before choosing a global parameter. -/
structure LeviPacket (α : W →* MulAut H) where
  Γ : Type
  [grpΓ : Group Γ]
  [topΓ : TopologicalSpace Γ]
  [tgΓ : IsTopologicalGroup Γ]
  res : W →* Γ
  L : Type
  [groupL : Group L]
  Δ : Type
  [groupΔ : Group Δ]
  [finiteΔ : Finite Δ]
  δ : Γ →* Δ
  act : Δ →* MulAut L
  spectrum : ExcLabel.Spectrum (SemidirectProduct.rightHom (φ := act)) δ
  j : SemidirectProduct L W (act.comp (δ.comp res)) →* SemidirectProduct H W α
  projects : ∀ x, (j x).right = x.right
  r : ℕ
  η : Fin r → ℂˣ →* Subgroup.center L
  invariant : ∀ w i c, act (δ (res w)) (η i c).val = (η i c).val
  exponent : Fin r → ℂ

attribute [instance] LeviPacket.grpΓ LeviPacket.topΓ LeviPacket.tgΓ
  LeviPacket.groupL LeviPacket.groupΔ LeviPacket.finiteΔ
namespace LeviPacket
variable (B : LeviPacket α)
abbrev J := SemidirectProduct B.L B.Δ B.act

structure Label where
  χ : B.spectrum.R →ₐ[B.spectrum.k] B.spectrum.k
  σ : B.Γ →* B.J
  law : B.spectrum.Realizes χ σ

theorem exists_label : Nonempty B.Label := by
  obtain ⟨χ,σ,h⟩ := B.spectrum.exists_parameter
  exact ⟨⟨χ,σ,h⟩⟩

def pull (l : B.Label) : W →* SemidirectProduct B.L W (B.act.comp (B.δ.comp B.res)) where
  toFun w := ⟨(l.σ (B.res w)).left,w⟩
  map_one' := by ext <;> simp
  map_mul' w v := by
    refine SemidirectProduct.ext ?_ rfl
    have e : (l.σ (B.res w)).right = B.δ (B.res w) := l.law.1 _
    simp only [map_mul, SemidirectProduct.mul_left,e,MonoidHom.comp_apply]

def data (l : B.Label) : LeviSectionData α where
  L := B.L
  δ := B.act.comp (B.δ.comp B.res)
  j := B.j
  projects := B.projects
  ζ := B.pull l
  sectionEq _ := rfl
  r := B.r
  η := B.η
  invariant := B.invariant
  exponent := B.exponent

theorem unramified (l : B.Label) (w : W) (hw : B.res w = 1) :
    ((B.data l).ζ w).left = 1 := by
  change (l.σ (B.res w)).left = 1
  rw [hw,map_one]
  rfl

local instance centerComm (T : Type) [Group T] : CommGroup (Subgroup.center T) :=
  { (inferInstance : Group (Subgroup.center T)) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a.val) }

def localValue (d : W →* Multiplicative ℤ) (q : ℝ) (w : W) (a : B.J) :
    SemidirectProduct H W α :=
  B.j ⟨(∏ i, B.η i (normPower q (B.exponent i))).val ^ (d w).toAdd * a.left,w⟩
theorem local_source (l : B.Label) (d : W →* Multiplicative ℤ) (q : ℝ) (w : W) :
    (B.data l).source d q w = B.localValue d q w (l.σ (B.res w)) := rfl
end LeviPacket
end LiuSynthesis
#print axioms LiuSynthesis.LeviPacket.exists_label
#print axioms LiuSynthesis.LeviPacket.unramified
