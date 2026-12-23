import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC05Ext

/-! Task L-bsd-closure-p14-diagonal-sign-add. Both sides have source and target `s.total`, so it
is enough to compare them on elements. `Ob.sumAll_apply` evaluates a diagonal sign map as a finite
sum, `Stack.pr_inc_apply` collapses the double sum, and `pr_self` with `pr_mem` of the sheet gives
idempotence of the summand identity; a case split on the two bits (`PermCharge.eq_zero_or_one`)
finishes the proof. -/

namespace ClosureP14DiagonalSignAddAux

theorem arr_ext {C : Conjectures.Bsd.SeedC03.Sheet} {f g : C.Arr} (hs : f.src = g.src)
    (ht : f.tgt = g.tgt) (h : ∀ x : C.El, f x = g x) : f = g := by
  have h' : f.run = g.run := AddMonoidHom.ext h
  rcases f with ⟨⟩
  rcases g with ⟨⟩
  cases hs
  cases ht
  cases h'
  rfl

theorem diagSign_apply {C : Conjectures.Bsd.SeedC03.Sheet} {ι : Type} [Fintype ι]
    (s : C.Stack ι) (c : ι → ZMod 2) (x : C.El) :
    s.diagSign c x = ∑ i, s.inc i (if c i = 0 then C.pr (s.part i) (s.pr i x)
      else -C.pr (s.part i) (s.pr i x)) := by
  unfold Conjectures.Bsd.SeedC03.Sheet.Stack.diagSign Conjectures.Bsd.SeedC03.Sheet.Stack.diag
  rw [Conjectures.Bsd.SeedC03.Sheet.Ob.sumAll_apply (X := s.total) (Y := s.total)
    (f := fun i => Conjectures.Bsd.SeedC03.Sheet.Arr.comp
      (Conjectures.Bsd.SeedC03.Sheet.Arr.comp (s.inc i)
        (if c i = 0 then (s.part i).id else -(s.part i).id)) (s.pr i))
    (fun i => ⟨(s.pr_on i).src, (s.inc_on i).tgt⟩)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : c i = 0
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

theorem pr_sum_inc {C : Conjectures.Bsd.SeedC03.Sheet} {ι : Type} [Fintype ι]
    (s : C.Stack ι) (y : ι → C.El) (i : ι) :
    s.pr i (∑ j, s.inc j (y j)) = C.pr (s.part i) (y i) := by
  classical
  rw [map_sum]
  simp only [Conjectures.Bsd.SeedC03.Sheet.Stack.pr_inc_apply]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
  rfl

end ClosureP14DiagonalSignAddAux

theorem Conjectures.Bsd.ClosureP14DiagonalSignAdd : (∀ (C : Conjectures.Bsd.SeedC03.Sheet) (ι : Type) [Finite ι] (s : C.Stack ι) (a b : ι → ZMod 2), s.diagSign (a + b) = Conjectures.Bsd.SeedC03.Sheet.Arr.comp (s.diagSign a) (s.diagSign b)) := by
  intro C ι _ s a b
  let _ := Fintype.ofFinite ι
  refine ClosureP14DiagonalSignAddAux.arr_ext rfl rfl fun x => ?_
  change s.diagSign (a + b) x = s.diagSign a (s.diagSign b x)
  rw [ClosureP14DiagonalSignAddAux.diagSign_apply s (a + b),
    ClosureP14DiagonalSignAddAux.diagSign_apply s a,
    ClosureP14DiagonalSignAddAux.diagSign_apply s b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ClosureP14DiagonalSignAddAux.pr_sum_inc]
  have hP : ∀ y, C.pr (s.part i) (C.pr (s.part i) y) = C.pr (s.part i) y :=
    fun y => C.pr_self _ (C.pr_mem _ y)
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases Conjectures.Bsd.SeedC05.PermCharge.eq_zero_or_one (a i) with ha | ha <;>
    rcases Conjectures.Bsd.SeedC05.PermCharge.eq_zero_or_one (b i) with hb | hb <;>
    simp [ha, hb, hP, h11, h10]
