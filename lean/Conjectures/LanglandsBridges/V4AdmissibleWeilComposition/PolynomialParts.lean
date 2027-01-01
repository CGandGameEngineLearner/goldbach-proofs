import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.Diagonal
import Conjectures.LanglandsBridges.V4AdmissibleWeilComposition.JordanPart

namespace AC
open FDJordan Conjectures.LanglandsBridges

set_option maxHeartbeats 400000 in
theorem polynomialParts {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    (G H : Subgroup (GLu k n)) (f : G →* H)
    (hf : ∀ i j, ∃ b : MvPolynomial (Bool × Fin n × Fin n) k, ∀ x : G,
      (f x).val.val i j = MvPolynomial.eval
        (fun t => if t.1 then x.val.val t.2.1 t.2.2 else x.val.inv t.2.1 t.2.2) b) :
    (∀ x : G, Module.End.IsSemisimple x.val.val.toLin' →
      Module.End.IsSemisimple (f x).val.val.toLin') ∧
    (∀ x : G, (x.val.val - 1)^n = 0 → ((f x).val.val - 1)^n = 0) := by
  classical
  choose P hp using hf
  let r : G →* GLu k n := H.subtype.comp f
  have hev : ∀ x : G, ∀ i j, (r x).val i j = valueP x.val (P i j) := by
    intro x i j
    rw [show (r x).val = (f x).val.val from rfl, hp i j x]
    unfold valueP
    congr 2
    funext t
    split <;> rfl
  have hu : IsNilpotent ((1 : G).val.val - 1) := by
    change IsNilpotent ((1 : Matrix (Fin n) (Fin n) k) - 1)
    rw [sub_self]
    exact ⟨1,pow_one _⟩
  have hs : Module.End.IsSemisimple (1 : G).val.val.toLin' := by
    apply (diag_iff _).mp
    refine ⟨1, ?_⟩
    intro i j h
    change (1 * 1 * 1 : Matrix (Fin n) (Fin n) k) i j = 0
    simp [Matrix.one_apply,h]
  have h := SatakeMultiplicativeJordanFunctor k n n G r P hev
  exact ⟨fun x hx => (h x 1 (Commute.one_right _) hx hu).1,
    fun x hx => nilpow (h 1 x (Commute.one_left _) hs ⟨n,hx⟩).2.1⟩

theorem ss_mul {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    (x y : GLu k n) (c : Commute x y) (hx : Module.End.IsSemisimple x.val.toLin')
    (hy : Module.End.IsSemisimple y.val.toLin') : Module.End.IsSemisimple (x*y).val.toLin' := by
  rw [Units.val_mul, Matrix.toLin'_mul]
  apply Module.End.IsSemisimple.mul_of_commute _ hx hy
  change x.val.toLin' ∘ₗ y.val.toLin' = y.val.toLin' ∘ₗ x.val.toLin'
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, ← Units.val_mul, ← Units.val_mul, c.eq]

end AC
