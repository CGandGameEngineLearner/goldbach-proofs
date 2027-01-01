import Conjectures.LanglandsBridges.Assembly.MinimalSupport
import Conjectures.LanglandsBridges.Assembly.Cochar
import Conjectures.LanglandsBridges.Assembly.CentralClosed
import Conjectures.LanglandsBridges.Assembly.CentralDim
import Conjectures.LanglandsBridges.Assembly.CocharFinite
namespace V1Assembly
open LiuJordan
noncomputable section
variable {B L : Type} [Group B] [Group L] (Y : Realization B)

def centralFamily : LeviFamily Y where
  allowed := {M | ∃ a : ℂˣ →* B, AlgebraicCochar Y a ∧ M = coCentral a}
  whole := by
    refine ⟨1,trivialCochar Y,?_⟩
    ext x
    simp [coCentral_iff]
  dim := matrixDim Y.ι
  strict := by
    rintro _ ⟨a,_,rfl⟩ N _ h
    exact centralDimStrict Y.ι Y.faithful N (Set.range a) h
  closed := by
    rintro _ ⟨a,_,rfl⟩
    exact centralClosed Y (Set.range a)

variable {Y} {ρ : L →* B}

theorem centralRigidity (T : MinimalSupport (centralFamily Y) ρ)
    (b : ℂˣ →* B) (hb : AlgebraicCochar Y b)
    (hin : ∀ t, b t ∈ T.M) (hfix : ∀ t w, b t * ρ w = ρ w * b t) :
    ∀ t, ∀ x ∈ T.M, b t * x = x * b t := by
  obtain ⟨a,ha,eq⟩ := T.member
  have comm : ∀ t u, a t * b u = b u * a t :=
    fun t u => (coCentral_iff a _).mp (eq ▸ hin u) t
  obtain ⟨c,hc,he⟩ := combineCochar Y a b ha hb comm
  rw [← eq] at he
  have sub : T.M ≤ coCentral b := by
    by_contra h
    have hlt : coCentral c < T.M := by
      rw [he]
      exact lt_of_le_not_ge inf_le_left (fun h' => h (h'.trans inf_le_right))
    obtain ⟨w,hw⟩ := T.minimal (coCentral c) ⟨c,hc,rfl⟩ hlt
    rw [he] at hw
    exact hw ⟨T.contains ⟨w,rfl⟩,(coCentral_iff b _).mpr (fun t => hfix t w)⟩
  exact fun t x hx => (coCentral_iff b x).mp (sub hx) t

theorem geometricSupport {H Δ : Type} [Group H] [Group Δ] [Finite Δ]
    {α : Δ →* MulAut H} {Z : Realization (SemidirectProduct H Δ α)}
    {τ : L →* SemidirectProduct H Δ α} (T : MinimalSupport (centralFamily Z) τ) :
    ∃ a : ℂˣ →* H, AlgebraicCochar Z (SemidirectProduct.inl.comp a) ∧
      T.M = coCentral (SemidirectProduct.inl.comp a) ∧
      (∀ x : SemidirectProduct H Δ α, x ∈ T.M ↔
        ∀ t, a t * x.left = x.left * α x.right (a t)) ∧
      (∀ w t, a t * (τ w).left = (τ w).left * α (τ w).right (a t)) := by
  obtain ⟨b,hb,eq⟩ := T.member
  have h1 (t) : (b t).right = 1 :=
    cocharComponent (SemidirectProduct.rightHom (φ := α)) b t
  let a : ℂˣ →* H := {
    toFun := fun t => (b t).left
    map_one' := by simp
    map_mul' := by intro x y; simp [map_mul,h1] }
  have hab : SemidirectProduct.inl.comp a = b := by
    ext t
    · rfl
    · exact (h1 t).symm
  have mem (x : SemidirectProduct H Δ α) : x ∈ T.M ↔
      ∀ t, a t * x.left = x.left * α x.right (a t) := by
    rw [eq,← hab,coCentral_iff]
    constructor
    · intro hx t
      simpa using congrArg SemidirectProduct.left (hx t)
    · intro hx t
      ext
      · simpa using hx t
      · simp
  exact ⟨a,hab.symm ▸ hb,hab.symm ▸ eq,mem,fun w => (mem _).mp (T.contains ⟨w,rfl⟩)⟩
#print axioms centralRigidity
#print axioms geometricSupport
end
end V1Assembly
