import Conjectures.LanglandsBridges.Assembly.LiuV4.GivenTasks
import Conjectures.LanglandsBridges.Assembly.SeparableFixed
namespace LiuGlobalTransfer
open Twisted
variable {F B : Type} [Field F] [Field B] [Algebra F B] [Normal F B]
  {m n : ℕ} {H : Subgroup (Mat B m)ˣ} {G : Subgroup (Mat B n)ˣ}
def point {s : ℕ} (x : (Mat B s)ˣ) (z : Bool × Fin s × Fin s) :=
  if z.1 then x.val z.2.1 z.2.2 else x.inv z.2.1 z.2.2
def SepPoly (F : Type) [Field F] [Algebra F B] (e : H ≃* G) :=
  ∀ i, ∃ f : MvPolynomial (Bool × Fin m × Fin m) B, (∀ j, IsSeparable F (f.coeff j)) ∧
    ∀ x : H, MvPolynomial.eval (point x.val) f = point (e x).val i

omit [Normal F B] in
theorem sepImage (e : H ≃* G) (he : SepPoly F e) (x : H)
    (hx : ∀ i j, IsSeparable F (x.val.val i j)) :
    ∀ i j, IsSeparable F ((e x).val.val i j) := by
  apply (sepCoordinates (e x).val).mpr
  intro z
  obtain ⟨f,co,ev⟩ := he z
  change point (e x).val z ∈ _
  rw [← ev x]
  apply MvPolynomial.eval_mem _ ((sepCoordinates x.val).mp hx)
  intro j _
  exact mem_separableClosure_iff.mpr (co j)

theorem givenRational (e : H ≃* G) (he : SepPoly F e) (hi : SepPoly F e.symm)
    (tw : (B ≃ₐ[F] B) → Mat B n → Mat B n)
    (eq : ∀ g, ∀ x : H, ∃ y : H, (∀ i j, y.val.val i j = g (x.val.val i j)) ∧
      (e y).val.val = tw g (e x).val.val) (x : H) :
    (∀ i j, ∃ a : F, algebraMap F B a = x.val.val i j) ↔
    (∀ i j, IsSeparable F ((e x).val.val i j)) ∧ ∀ g, tw g (e x).val.val = (e x).val.val := by
  constructor
  · intro h
    refine ⟨sepImage e he x ?_,?_⟩
    · intro i j
      obtain ⟨a,ha⟩ := h i j
      rw [← ha]
      apply isSeparable_algebraMap
    intro g
    obtain ⟨y,hy,ev⟩ := eq g x
    have : y = x := by
      apply Subtype.ext
      apply Units.ext
      ext i j
      obtain ⟨a,ha⟩ := h i j
      rw [hy,← ha,g.commutes]
    exact ev.symm.trans (by rw [this])
  · rintro ⟨s,t⟩ i j
    have sx := sepImage e.symm hi (e x)
    rw [e.symm_apply_apply] at sx
    apply LiuSpherical.separableFixed (sx s i j)
    intro g
    obtain ⟨y,hy,ev⟩ := eq g x
    have yx : y = x := e.injective (Subtype.ext (Units.ext (ev.trans (t g))))
    exact (hy i j).symm.trans (by rw [yx])
end LiuGlobalTransfer
