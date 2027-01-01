import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Classical.Parameters

namespace LanglandsBCKit.LocalInterfaces

/-! Restriction and maps of L-groups on the ordinary parameter
category. The kernel condition on a change of coordinates is essential. -/

noncomputable section
namespace LanglandsBCLocal.Parameters

open CategoryTheory

variable {Γ Δ W L M N : Type*} [Group Γ] [Group Δ] [Group W]
  [Group L] [Group M] [Group N] {p : L →* W} {q : M →* W} {r : N →* W}
  {b : Γ →* W} {d : Δ →* W}

def onClasses (F : Lifts p b ⥤ Lifts q d) : Classes p b → Classes q d :=
  Quotient.map F.obj fun _ _ ⟨e⟩ => (show Nonempty (_ ≅ _) from ⟨F.mapIso e⟩)

theorem onLabel (F : Lifts p b ⥤ Lifts q d) (A : Lifts p b) :
    onClasses F (label A) = label (F.obj A) := rfl

theorem onIso {F H : Lifts p b ⥤ Lifts q d} (e : F ≅ H) : onClasses F = onClasses H := by
  funext a
  induction a using Quotient.inductionOn with
  | _ A => exact Quotient.sound (show Nonempty (F.obj A ≅ H.obj A) from ⟨e.app A⟩)

def restrict (p : L →* W) (b : Γ →* W) (i : Δ →* Γ) :
    Lifts p b ⥤ Lifts p (b.comp i) where
  obj A := ofHom ((read A).comp i) (by rw [← MonoidHom.comp_assoc, over])
  map {A B} a := arrow (value a) (vertical a) (fun g => by
    rw [readOf, readOf]
    exact natural a (i g))
  map_id _ := ext rfl
  map_comp _ _ := ext rfl

def push (b : Γ →* W) (f : L →* M) (hf : q.comp f = p) :
    Lifts p b ⥤ Lifts q b where
  obj A := ofHom (f.comp (read A)) (by rw [← MonoidHom.comp_assoc, hf, over])
  map {A B} a := arrow (f (value a)) (by
    change q.comp f (value a) = 1
    rw [hf, vertical]) (fun g => by
      rw [readOf, readOf, MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul, ← map_mul,
        natural])
  map_id _ := ext (map_one f)
  map_comp a c := ext (map_mul f (value c) (value a))

theorem readRestrict (A : Lifts p b) (i : Δ →* Γ) :
    read ((restrict p b i).obj A) = (read A).comp i := rfl

theorem readPush (A : Lifts p b) (f : L →* M) (hf : q.comp f = p) :
    read ((push b f hf).obj A) = f.comp (read A) := rfl

theorem readInjective : Function.Injective (read (p := p) (b := b)) := by
  intro A B h
  rw [← ofRead A, ← ofRead B]
  exact Subtype.ext (congrArg MonoidHom.toFunctor h)

theorem restriction (f : L →* M) (hf : q.comp f = p) (i : Δ →* Γ) :
    onClasses (restrict q b i) ∘ onClasses (push b f hf) =
      onClasses (push (b.comp i) f hf) ∘ onClasses (restrict p b i) := by
  funext a
  induction a using Quotient.inductionOn with
  | _ A =>
    change label _ = label _
    apply congrArg label
    apply readInjective
    rw [readRestrict, readPush, readPush, readRestrict]
    rfl

theorem composition (f : L →* M) (hf : q.comp f = p) (g : M →* N) (hg : r.comp g = q) :
    onClasses (push b g hg) ∘ onClasses (push b f hf) =
      onClasses (push b (g.comp f) (by rw [← MonoidHom.comp_assoc, hg, hf] : r.comp _ = p)) := by
  funext a
  induction a using Quotient.inductionOn with
  | _ A =>
    change label _ = label _
    apply congrArg label
    apply readInjective
    rw [readPush, readPush, readPush]
    rfl

theorem identity :
    onClasses (push b (MonoidHom.id L) (rfl : p.comp (MonoidHom.id L) = p)) = id := by
  funext a
  induction a using Quotient.inductionOn with
  | _ A =>
    change label _ = label A
    exact congrArg label (readInjective (readPush A _ _))

def conjugate {f g : L →* M} (hf : q.comp f = p) (hg : q.comp g = p)
    (z : q.ker) (hz : ∀ x, z.val * f x = g x * z.val) :
    push b f hf ≅ push b g hg :=
  NatIso.ofComponents (fun A => iso (arrow z.val z.property (fun a => by
    rw [readPush, readPush]
    exact hz (read A a)))) (fun a => ext (hz (value a)))

theorem transferIndependent {f g : L →* M} (hf : q.comp f = p) (hg : q.comp g = p)
    (z : q.ker) (hz : ∀ x, z.val * f x = g x * z.val) :
    onClasses (push b f hf) = onClasses (push b g hg) :=
  onIso (conjugate hf hg z hz)

end LanglandsBCLocal.Parameters
end

end LanglandsBCKit.LocalInterfaces
