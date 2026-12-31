import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.ChevalleyAllTypes.SteinbergGroup
import Mathlib.Tactic.Ring

namespace LanglandsGroups.ChevalleyAllTypes.Triality

/-- Coordinates in the simple basis, central node first. -/
abbrev L := ℤ × ℤ × ℤ × ℤ

def form (x y : L) : ℤ := x.1 * (y.1 - y.2.1 - y.2.2.1 - y.2.2.2) +
  x.2.1*y.2.1 + x.2.2.1*y.2.2.1 + x.2.2.2*y.2.2.2

abbrev Φ := {x : L // form x x = 1}

def rot (x : L) : L := (x.1,x.2.2.1,x.2.2.2,x.2.1)

theorem isometry (x y : L) : form (rot x) (rot y) = form x y := by
  simp only [form, rot]
  ring

def ρ (x : Φ) : Φ := ⟨rot x, (isometry _ _).trans x.property⟩

theorem cube (x : Φ) : ρ (ρ (ρ x)) = x := rfl

def leaf : Φ := ⟨(0,1,0,0), by decide⟩

theorem moved : ρ leaf ≠ leaf := by
  intro e
  have := congrArg (fun x : Φ => x.val.2.1) e
  exact (by decide : (0:ℤ) ≠ 1) this

def opp (x : Φ) : Φ := ⟨-x.val, by
  rw [show form (-x.val) (-x.val) = form x.val x.val by simp [form]; ring,x.property]⟩

def phase (v : L) : ℤ := if v.1 + v.2.1 + v.2.2.1 + v.2.2.2 < 0 then -1 else 1

def coeff (x y : L) : ℤ :=
  phase x * phase y * phase (x+y) * (if form x y % 2 = 0 then 1 else -1)

theorem invariant (x y : L) : coeff (rot x) (rot y) = coeff x y := by
  have p (v : L) : phase (rot v) = phase v := by
    unfold phase rot
    simp only
    rw [show v.1 + v.2.2.1 + v.2.2.2 + v.2.1 = v.1 + v.2.1 + v.2.2.1 + v.2.2.2 by ring]
  rw [coeff,coeff,p,p,show rot x + rot y = rot (x+y) by rfl,p,isometry]

def diagram : Table Φ where
  opp := opp
  terms x y :=
    if h : form (x.val+y.val) (x.val+y.val) = 1 then
      [⟨⟨x.val+y.val,h⟩,1,1,coeff x y,by decide,by decide⟩]
    else []

variable {R : Type*} [CommRing R]

def permute (f : Factor Φ) : Factor Φ :=
  ⟨ρ f.root,f.i,f.j,f.coeff,f.hi,f.hj⟩

theorem terms_rotate (i j : Φ) : diagram.terms (ρ i) (ρ j) =
    (diagram.terms i j).map permute := by
  have eq : form ((ρ i).val+(ρ j).val) ((ρ i).val+(ρ j).val) =
      form (i.val+j.val) (i.val+j.val) := by
        rw [show (ρ i).val+(ρ j).val = rot (i.val+j.val) from rfl, isometry]
  change (if h : form ((ρ i).val+(ρ j).val) ((ρ i).val+(ρ j).val) = 1 then
      [⟨⟨(ρ i).val+(ρ j).val,h⟩,1,1,coeff (ρ i) (ρ j),by decide,by decide⟩]
    else [] : List (Factor Φ)) = _
  rw [show coeff (ρ i) (ρ j) = coeff i j from invariant i j]
  by_cases h' : form (i.val+j.val) (i.val+j.val) = 1
  · rw [dite_eq_left (eq.trans h')]
    simp only [diagram,h',↓reduceDIte,List.map_cons,List.map_nil]
    rfl
  · rw [dite_eq_right (fun h => h' (eq.symm.trans h))]
    simp only [diagram,h',↓reduceDIte,List.map_nil]

theorem compatible : diagram.Model (fun i (t : R) => diagram.x (ρ i) t) where
  add i s t := diagram.relations.add (ρ i) s t
  chevall i j h k s t := by
    have inj : Function.Injective ρ :=
      fun x y e => (cube x).symm.trans ((congrArg (fun z => ρ (ρ z)) e).trans (cube y))
    have h' : diagram.opp (ρ i) ≠ ρ j := show ρ (diagram.opp i) ≠ ρ j from fun e => k (inj e)
    rw [diagram.relations.chevall (ρ i) (ρ j) (fun e => h (inj e)) h',terms_rotate]
    simp only [Table.rhs,List.map_map,Function.comp_def,permute]

def turn : diagram.St R →* diagram.St R := Table.lift compatible

theorem turn_x (i : Φ) (t : R) : turn (diagram.x i t) = diagram.x (ρ i) t :=
  Table.lift_x compatible i t

theorem turn_cube (g : diagram.St R) : turn (turn (turn g)) = g := by
  have eq : turn.comp (turn.comp turn) = MonoidHom.id (diagram.St R) := by
    apply Table.unique
    intro i t
    simp [turn_x,cube]
  exact DFunLike.congr_fun eq g

def triality : MulAut (diagram.St R) :=
  { (turn (R := R)) with invFun := fun g => turn (turn g)
                         left_inv := turn_cube, right_inv := turn_cube }

theorem period : (triality (R := R)) ^ 3 = 1 := by
  apply MulEquiv.ext
  intro g
  exact turn_cube g

theorem nonidentity (h : Function.Injective fun i => diagram.x i (1:R)) :
    (triality (R := R)) ≠ 1 := by
  intro eq
  apply moved
  apply h
  change diagram.x (ρ leaf) (1:R) = diagram.x leaf 1
  rw [← turn_x]
  exact DFunLike.congr_fun eq (diagram.x leaf 1)

end LanglandsGroups.ChevalleyAllTypes.Triality
