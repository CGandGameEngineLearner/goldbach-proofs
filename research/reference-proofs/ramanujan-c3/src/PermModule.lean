import DeepAgreement
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
noncomputable section
variable {H X : Type} [Group H] [MulAction H X]

def permute (a : H) : End ℂ (X →₀ ℂ) :=
  Finsupp.lift _ ℂ X (fun x => Finsupp.single (a • x) 1)

theorem permute_single (a : H) (x : X) (c : ℂ) :
    permute a (Finsupp.single x c) = Finsupp.single (a • x) c := by
  simp [permute,Finsupp.lift_apply,Finsupp.smul_single]

def permAction : H →* End ℂ (X →₀ ℂ) where
  toFun := permute
  map_one' := by
    apply Finsupp.lhom_ext
    intro x c
    rw [permute_single,one_smul];rfl
  map_mul' a b := by
    apply Finsupp.lhom_ext
    intro x c
    rw [mul_apply_eq_comp,permute_single,permute_single,permute_single,mul_smul]

variable [TopologicalSpace H]
theorem smooth_perm (h : ∀ x y : X, IsOpen {a : H | a • x = y}) (f : X →₀ ℂ) :
    IsOpen {a : H | permute a f = f} := by
  suffices ∀ g : X →₀ ℂ, IsOpen {a : H | permute a f = g} from this f
  induction f using Finsupp.induction_linear with
  | zero =>
    intro g
    by_cases e : g = 0
    · simp [e]
    · simp [Ne.symm e]
  | add f g hf hg =>
    intro z
    apply isOpen_iff_forall_mem_open.mpr
    intro a ha
    refine ⟨_,?_,(hf (permute a f)).inter (hg (permute a g)),rfl,rfl⟩
    rintro b ⟨hb,hb'⟩
    change permute b (f+g) = z
    rw [map_add,show permute b f = _ from hb,show permute b g = _ from hb',← map_add]
    exact ha
  | single x c =>
    intro g
    apply isOpen_iff_forall_mem_open.mpr
    intro a ha
    refine ⟨_,?_,h x (a • x),rfl⟩
    intro b hb
    change permute b (Finsupp.single x c) = g
    rw [permute_single,show b • x = a • x from hb,← permute_single]
    exact ha
