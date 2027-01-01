import Conjectures.LanglandsBridges.Assembly.Core.Series

namespace LiuEisenstein
noncomputable section

variable {n : ℕ}

def Values (D : Chart n) : Type := D.Ω → ℂ

namespace Values
variable {D : Chart n}

def val (d : Values D) : D.Ω → ℂ := d

def mk (f : D.Ω → ℂ) : Values D := f

theorem val_mk (f : D.Ω → ℂ) : (mk (D := D) f).val = f := rfl

theorem inj : Function.Injective (Values.val (D := D)) := fun _ _ h => h

instance : AddCommGroup (Values D) := inferInstanceAs (AddCommGroup (D.Ω → ℂ))

instance : Module (TorusRing n) (Values D) :=
  Module.compHom (D.Ω → ℂ) (RingHom.pi (fun x : D.Ω => (D.ev x).toRingHom))

theorem add (d e : Values D) (x : D.Ω) : (d + e).val x = d.val x + e.val x := rfl

theorem sm (a : TorusRing n) (d : Values D) (x : D.Ω) :
    (a • d).val x = D.ev x a * d.val x := rfl

theorem zero (x : D.Ω) : (0 : Values D).val x = 0 := rfl

theorem sum {m : ℕ} (f : Fin m → Values D) (x : D.Ω) :
    (∑ i, f i).val x = ∑ i, (f i).val x := by
  let e : Values D →+ ℂ := {
    toFun := fun d => d.val x
    map_zero' := zero x
    map_add' := fun d g => add d g x }
  exact map_sum e f Finset.univ

end Values
#print axioms Values.sm
#print axioms Values.sum
end
end LiuEisenstein
