import Conjectures.CenterManuscripts.SystemAlgebraicDecision
import Conjectures.CenterManuscripts.PlaneHighDecision.Bounded

namespace Conjectures.CenterManuscripts.PlaneHighAux.Code

open Polynomial Primrec
open SystemOps (L mul mulP P)

abbrev Env := ℕ → Ground
abbrev S := List (ℕ × L)

def lit (i : ℤ) : L := [((i, 0), [])]
def sym (i : ℕ) : L := [((1, 0), [i])]
def minus (a b : L) := a ++ mul (lit (-1)) b

noncomputable def val (ρ : Env) (c : L) : Ground := MvPolynomial.aeval ρ (P c)

variable (ρ : Env)

@[simp] theorem val_lit (i : ℤ) : val ρ (lit i) = i := by
  rw [val, lit, SystemOps.constP, MvPolynomial.aeval_C]
  simp [SystemOps.val]

@[simp] theorem val_sym (i : ℕ) : val ρ (sym i) = ρ i := by
  rw [val, sym, SystemOps.split, SystemOps.constP, map_mul, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C]
  simp [SystemOps.val]

@[simp] theorem val_nil : val ρ [] = 0 := map_zero (MvPolynomial.aeval ρ)

@[simp] theorem val_app (a b : L) : val ρ (a ++ b) = val ρ a + val ρ b := by
  rw [val, SystemOps.app, map_add]
  rfl

@[simp] theorem val_mul (a b : L) : val ρ (mul a b) = val ρ a * val ρ b := by
  rw [val, SystemOps.valmul, map_mul]
  rfl

@[simp] theorem val_minus (a b : L) : val ρ (minus a b) = val ρ a - val ρ b := by
  simp [minus, sub_eq_add_neg]

def sc (c : L) : S := [(0, c)]
def mt (a b : ℕ × L) : ℕ × L := (a.1 + b.1, mul a.2 b.2)
def times (s t : S) : S := s.flatMap fun a => t.map (mt a)
def get (s : S) (i : ℕ) : L := s.flatMap fun a => if a.1 = i then a.2 else []
def equations (s : S) : List L := s.map fun a => get s a.1

noncomputable def read (s : S) : Ground[X] :=
  (s.map fun a => monomial a.1 (val ρ a.2)).sum

@[simp] theorem read_nil : read ρ [] = 0 := rfl
@[simp] theorem read_cons (a : ℕ × L) (s : S) :
    read ρ (a :: s) = monomial a.1 (val ρ a.2) + read ρ s := by simp [read]

@[simp] theorem read_app (s t : S) : read ρ (s ++ t) = read ρ s + read ρ t := by
  simp [read]

@[simp] theorem read_sc (c : L) : read ρ (sc c) = C (val ρ c) := by
  simp [sc]

@[simp] theorem read_times (s t : S) : read ρ (times s t) = read ρ s * read ρ t := by
  have h (a : ℕ × L) : read ρ (t.map (mt a)) = monomial a.1 (val ρ a.2) * read ρ t := by
    induction t with
    | nil => simp
    | cons b t ih => simp only [List.map_cons, read_cons, ih, mt, val_mul, mul_add,
        monomial_mul_monomial]
  unfold times
  induction s with
  | nil => simp
  | cons a s ih => rw [List.flatMap_cons, read_app, h, ih, read_cons, add_mul]

theorem get_ok (s : S) (i : ℕ) : val ρ (get s i) = (read ρ s).coeff i := by
  unfold get
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.flatMap_cons, val_app, ih, read_cons, coeff_add, coeff_monomial]
    split <;> simp_all [eq_comm]

theorem equations_ok (s : S) :
    (∀ c ∈ equations s, val ρ c = 0) ↔ read ρ s = 0 := by
  simp only [equations, List.forall_mem_map, get_ok]
  constructor
  · intro h
    ext i
    rw [coeff_zero]
    by_cases hi : ∃ a ∈ s, a.1 = i
    · obtain ⟨a, ha, rfl⟩ := hi
      exact h a ha
    rw [← get_ok]
    have hg : get s i = [] := by
      unfold get
      apply List.flatMap_eq_nil_iff.mpr
      intro a ha
      have hne : a.1 ≠ i := fun he => hi ⟨a, ha, he⟩
      simp [hne]
    rw [hg, val_nil]
  · intro h a _
    rw [h, coeff_zero]

theorem litP : Primrec lit :=
  list_cons.comp ((Primrec.id.pair (const 0)).pair (const [])) (const [])

theorem symP : Primrec sym :=
  list_cons.comp ((const (1, 0)).pair (list_cons.comp Primrec.id (const []))) (const [])

theorem minusP : Primrec₂ minus :=
  (list_append.comp fst (mulP.comp (const _) snd)).to₂

theorem scP : Primrec sc := list_cons.comp ((const 0).pair Primrec.id) (const [])

theorem timesP : Primrec₂ times := by
  have h : Primrec₂ mt := ((nat_add.comp (fst.comp fst) (fst.comp snd)).pair
    (mulP.comp (snd.comp fst) (snd.comp snd))).to₂
  exact (list_flatMap fst (list_map (snd.comp fst)
    (h.comp₂ (snd.comp₂ .left) .right)).to₂).to₂

theorem getP : Primrec₂ get :=
  (list_flatMap fst (Primrec.ite (Primrec.eq.comp (fst.comp snd) (snd.comp fst))
    (snd.comp snd) (const [])).to₂).to₂

theorem equationsP : Primrec equations :=
  list_map Primrec.id (getP.comp fst (fst.comp snd)).to₂

end Conjectures.CenterManuscripts.PlaneHighAux.Code
