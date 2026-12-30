import DirectAgreement122
namespace ResearchSupport.Defs.Ramanujan.C3
open Module WordComparison
noncomputable section
variable {W Δ : Type} [Group W] [Group Δ] {n : ℕ}
  {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}

def shiftLeg (a : W) : End ℂ (W →₀ V) :=
  Finsupp.lsum ℂ (fun b => Finsupp.lsingle (a*b))

theorem shift_single (a b : W) (x : V) :
    shiftLeg a (Finsupp.single b x) = Finsupp.single (a*b) x := by
  rw [shiftLeg,Finsupp.lsum_single]; rfl

def freeAction : W →* End ℂ (W →₀ V) where
  toFun := shiftLeg
  map_one' := by
    apply Finsupp.lhom_ext
    intro b x
    rw [shift_single,one_mul];rfl
  map_mul' a b := by
    apply Finsupp.lhom_ext
    intro c x
    rw [shift_single,mul_apply_eq_comp,shift_single,shift_single,mul_assoc]

theorem free_single (a b : W) (x : V) :
    freeAction a (Finsupp.single b x) = Finsupp.single (a*b) x := shift_single a b x

#print axioms free_single
