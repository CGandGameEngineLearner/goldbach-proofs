
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.SatakeIC.Triangular
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.SatakeIC.HalfDegree
import Mathlib.Tactic.Abel


/-! The two KLS recursions use one finite iteration. The low coefficients force
the fixed point. The defect of that fixed point is twisted anti-invariant,
so its first nonzero interval would contradict integral anti-symmetry. -/
noncomputable section
namespace LFInfra.SatakeIC

variable {P : Type*} [PartialOrder P] [LocallyFiniteOrder P] [DecidableEq P]
  (w : Grading P) (s : Side)

structure Kernel (k : Table P) : Prop where
  diag : Unitriangular k
  bounded : Bounded w k
  cancel : bar w k * k = 1

def IsKLS (k f : Table P) : Prop := Half w f ∧ bar w f = act s k f

def step (k f : Table P) : Table P := 1 - lower w (act s (k - 1) f)

variable {w} {k f g : Table P} {n : ℕ}

theorem Kernel.cancel' (hk : Kernel w k) : k * bar w k = 1 := by
  have h := congrArg (bar w) hk.cancel
  rwa [bar_mul hk.bounded.bar hk.bounded, bar_bar, bar_one] at h

theorem Kernel.conjugate (hk : Kernel w k) : Kernel w (bar w k) :=
  ⟨hk.diag.bar w, hk.bounded.bar, by rw [bar_bar, hk.cancel']⟩

theorem Kernel.undo (hk : Kernel w k) (f : Table P) :
    act s (bar w k) (act s k f) = f := by
  cases s
  · rw [act, act, ← mul_assoc, hk.cancel, one_mul]
  · rw [act, act, mul_assoc, hk.cancel', mul_one]

theorem Agree.step (hk : Unitriangular k) (h : Agree w n f g) :
    Agree w (n + 1) (step w s k f) (step w s k g) := by
  intro x y l r
  simp only [LFInfra.SatakeIC.step, IncidenceAlgebra.sub_apply, lower_apply,
    h.advance s hk.off x y l r]

theorem step_of_solution (hf : IsKLS w s k f) : step w s k f = f := by
  rw [step, act_sub_one, ← hf.2, lower_sub, hf.1.lower_bar, hf.1.lower_eq]
  abel

theorem Kernel.defect (hk : Kernel w k) (hf : Bounded w f) :
    bar w (bar w f - act s k f) = -act s (bar w k) (bar w f - act s k f) := by
  have h : bar w (act s k f) = act s (bar w k) (bar w f) := by
    cases s
    · exact bar_mul hk.bounded hf
    · exact bar_mul hf hk.bounded
  have sub (a b c : Table P) : act s a (b - c) = act s a b - act s a c := by
    cases s
    · exact mul_sub _ _ _
    · exact sub_mul _ _ _
  rw [bar_sub, bar_bar, h, sub, hk.undo, neg_sub]

omit [DecidableEq P] in
theorem twisted_vanish (ha : Unitriangular k) (hb : Bounded w f)
    (hl : lower w f = 0) (ht : bar w f = -act s k f) :
    ∀ n, Agree w n f 0 := by
  classical
  intro n
  induction n with
  | zero => exact fun _ _ _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro x y h r
    have e := ih.advance s ha.off x y h r
    rw [act_zero, act_sub_one, IncidenceAlgebra.sub_apply, IncidenceAlgebra.zero_apply,
      sub_eq_zero] at e
    apply zero_of_low_anti (hb x y h)
    · exact congrArg (fun a : Table P => a x y) hl
    · rw [← bar_apply, ht, IncidenceAlgebra.neg_apply, e]

variable [Fintype P]

theorem solution_of_step (hk : Kernel w k) (he : step w s k f = f) :
    IsKLS w s k f := by
  have hf : Half w f := he ▸ (show Half w (step w s k f) from half_project _ _)
  refine ⟨hf, sub_eq_zero.mp (Agree.eq (w := w) ?_)⟩
  apply twisted_vanish s (hk.diag.bar w) (hf.bounded.bar.sub (Bounded.act s hk.bounded hf.bounded))
    _ (hk.defect s hf.bounded)
  rw [lower_sub, hf.lower_bar]
  rw [step, act_sub_one, lower_sub, hf.lower_eq] at he
  apply sub_eq_zero.mpr
  symm
  exact sub_eq_self.mp <| (show f - lower w (act s k f) = 1 - (lower w (act s k f) - (f - 1)) by abel).trans he

variable (w)

/-- Explicit stabilised recursion. Each iteration settles one more rank. -/
def kls (k : Table P) : Table P := (step w s k)^[w.depth] 1

variable {w}

omit [Fintype P] in
theorem iterate_agree (hk : Unitriangular k) (f g : Table P) (n : ℕ) :
    Agree w n ((step w s k)^[n] f) ((step w s k)^[n] g) := by
  induction n with
  | zero => exact fun _ _ _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.step s hk

theorem kls_spec (hk : Kernel w k) : IsKLS w s k (kls w s k) := by
  apply solution_of_step s hk
  unfold kls
  rw [← Function.iterate_succ_apply' (step w s k), Function.iterate_succ_apply]
  exact (iterate_agree s hk.diag _ _ _).eq

theorem kls_unique (hk : Kernel w k) (hf : IsKLS w s k f) : f = kls w s k := by
  have h := (iterate_agree (w := w) s hk.diag f 1 w.depth).eq
  rwa [Function.iterate_fixed (step_of_solution s hf)] at h

theorem right_existsUnique (hk : Kernel w k) :
    ∃! f, Half w f ∧ bar w f = k * f :=
  ⟨_, kls_spec .right hk, fun _ h => kls_unique .right hk h⟩

theorem left_existsUnique (hk : Kernel w k) :
    ∃! g, Half w g ∧ bar w g = g * k :=
  ⟨_, kls_spec .left hk, fun _ h => kls_unique .left hk h⟩

end LFInfra.SatakeIC
