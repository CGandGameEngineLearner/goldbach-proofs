import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.ChevalleyAllTypes.RootStrings
import Mathlib.Tactic.Abel

namespace LanglandsGroups.ChevalleyAllTypes

variable {M : Type*} [AddCommGroup M]

/-- w separates roots from 0. Lengths are squared and scaled to integers.
Extend N by zero, including on opposite roots. -/
structure SignDomain (M : Type*) [AddCommGroup M] where
  root : M → Prop
  w : M →+ ℤ
  len : M → ℤ
  opposite : ∀ x, root x → root (-x)
  regular : ∀ x, root x → w x ≠ 0
  positive : ∀ x, root x → len x ≠ 0

namespace SignDomain
variable (D : SignDomain M)

def valid (x y : M) : Prop := D.root x ∧ D.root y ∧ D.root (x+y)

def earlier (x y a b : M) : Prop :=
  D.valid a b ∧ a+b = x+y ∧ 0 < D.w a ∧ 0 < D.w b ∧ D.w a < D.w x ∧ D.w a < D.w y

/-- First summand minimal in a positive decomposition, with ties retained. -/
def extra (x y : M) : Prop :=
  D.valid x y ∧ 0 < D.w x ∧ 0 < D.w y ∧ D.w x ≤ D.w y ∧ ¬ ∃ a b, D.earlier x y a b

/-- The cyclic relation is cleared of denominators. Only the root component
of Jacobi for a+b=x+y, with a smaller than both x and y, is needed. -/
structure Laws (N : M → M → ℤ) : Prop where
  support : ∀ x y, N x y ≠ 0 ↔ D.valid x y
  skew : ∀ x y, N x y = -N y x
  neg : ∀ x y, N (-x) (-y) = -N x y
  cyclic : ∀ x y, D.valid x (-y) →
    D.len x * N x (-y) = -(D.len (x-y) * N y (x-y))
  quad : ∀ x y a b, D.valid x y → D.earlier x y a b →
    N a b * N (x+y) (-x) =
      N b (-x) * N a (b-x) - N a (-x) * N b (a-x)

variable {D} {N N' : M → M → ℤ} (L : D.Laws N) (K : D.Laws N')
include L K

theorem off_support (x y : M) (h : ¬ D.valid x y) : N x y = N' x y := by
  exact (not_ne_iff.mp (mt (L.support x y).mp h)).trans
    (not_ne_iff.mp (mt (K.support x y).mp h)).symm

theorem mixed (x y : M) (h : N y (x-y) = N' y (x-y)) : N x (-y) = N' x (-y) := by
  by_cases hx : D.valid x (-y)
  · apply mul_left_cancel₀ (D.positive x hx.1)
    rw [L.cyclic x y hx, K.cyclic x y hx, h]
  · exact off_support L K _ _ hx

theorem from_positive (n : ℤ)
    (ih : ∀ a b, 0 < D.w a → 0 < D.w b → D.w a + D.w b < n → N a b = N' a b)
    (x y : M) (hx : -n < D.w x ∧ D.w x < n) (hy : -n < D.w y ∧ D.w y < n)
    (hs : -n < D.w x + D.w y ∧ D.w x + D.w y < n) : N x y = N' x y := by
  by_cases hv : D.valid x y
  swap
  · exact off_support L K _ _ hv
  have h₁ := D.regular x hv.1
  have h₂ := D.regular y hv.2.1
  have h₃ := D.regular _ hv.2.2
  rw [map_add] at h₃
  have aux (a b : M) (ha : 0 < D.w a) (hb : D.w b < 0)
      (hab : 0 < D.w a + D.w b) (han : D.w a < n) : N a b = N' a b := by
    suffices N a (- -b) = N' a (- -b) by simpa
    apply mixed L K
    apply ih <;> simp only [map_neg, map_sub] <;> omega
  rcases lt_or_gt_of_ne h₁ with h|h <;> rcases lt_or_gt_of_ne h₂ with k|k
  · have e := ih (-x) (-y) (by rw [map_neg]; omega) (by rw [map_neg]; omega)
      (by rw [map_neg, map_neg]; omega)
    rwa [L.neg, K.neg, neg_inj] at e
  · rcases lt_or_gt_of_ne h₃ with s|s
    · have e := aux (-x) (-y) (by rw [map_neg]; omega) (by rw [map_neg]; omega)
        (by rw [map_neg, map_neg]; omega) (by rw [map_neg]; omega)
      rwa [L.neg, K.neg, neg_inj] at e
    · rw [L.skew, K.skew, aux y x k h (by omega) hy.2]
  · rcases lt_or_gt_of_ne h₃ with s|s
    · have e := aux (-y) (-x) (by rw [map_neg]; omega) (by rw [map_neg]; omega)
        (by rw [map_neg, map_neg]; omega) (by rw [map_neg]; omega)
      rw [L.neg, K.neg, neg_inj] at e
      rw [L.skew, K.skew, e]
    · exact aux x y h k s hx.2
  · exact ih x y h k hs.2

/-- Carter descent. We do not divide by any integer in the base ring. -/
theorem unique (base : ∀ x y, D.extra x y → N x y = N' x y) : N = N' := by
  have pos (n : ℕ) (x y : M) (hx : 0 < D.w x) (hy : 0 < D.w y)
      (hn : D.w x + D.w y < n) : N x y = N' x y := by
    induction n generalizing x y with
    | zero => omega
    | succ n ih =>
      have step (c d : M) (hc : 0 < D.w c) (hd : 0 < D.w d) (hle : D.w c ≤ D.w d)
          (hs : D.w c + D.w d ≤ n) : N c d = N' c d := by
        by_cases hv : D.valid c d
        swap
        · exact off_support L K _ _ hv
        by_cases he : ∃ a b, D.earlier c d a b
        swap
        · exact base c d ⟨hv,hc,hd,hle,he⟩
        classical
        let Q (m : ℕ) := ∃ a b, D.earlier c d a b ∧ (D.w a).toNat = m
        have hQ : ∃ m, Q m := by
          obtain ⟨a,b,e⟩ := he
          exact ⟨_,a,b,e,rfl⟩
        obtain ⟨a,b,e,hm⟩ := Nat.find_spec hQ
        obtain ⟨hab,eq,ha,hb,hac,had⟩ := e
        have wt := congrArg D.w eq
        rw [map_add,map_add] at wt
        have lower := from_positive L K (n : ℤ) ih
        have h₁ := lower b (-c) (by omega) (by rw [map_neg]; omega) (by rw [map_neg]; omega)
        have h₂ := lower a (b-c) (by omega) (by rw [map_sub]; omega) (by rw [map_sub]; omega)
        have h₃ := lower a (-c) (by omega) (by rw [map_neg]; omega) (by rw [map_neg]; omega)
        have h₄ := lower b (a-c) (by omega) (by rw [map_sub]; omega) (by rw [map_sub]; omega)
        have q := L.quad c d a b hv ⟨hab,eq,ha,hb,hac,had⟩
        rw [h₁,h₂,h₃,h₄, ← K.quad c d a b hv ⟨hab,eq,ha,hb,hac,had⟩] at q
        -- The pivot is itself an earlier decomposition. Choose it minimal.
        have pivot : N a b = N' a b := by
          exact base a b ⟨hab,ha,hb,by omega,by
            rintro ⟨u,v,h⟩
            obtain ⟨huv,eq',hu,hv',hua,_⟩ := h
            have le := Nat.find_min' hQ (m := (D.w u).toNat)
              ⟨u,v,⟨huv,eq'.trans eq,hu,hv',by omega,by omega⟩,rfl⟩
            omega⟩
        rw [← pivot] at q
        have t := mul_left_cancel₀ ((L.support a b).mpr hab) q
        have vs : D.valid (c+d) (-c) :=
          ⟨hv.2.2,D.opposite _ hv.1,by simpa [← sub_eq_add_neg] using hv.2.1⟩
        have r := L.cyclic (c+d) c vs
        rw [t,K.cyclic (c+d) c vs,add_sub_cancel_left,neg_inj] at r
        exact mul_left_cancel₀ (D.positive _ hv.2.1) r.symm
      rcases le_total (D.w x) (D.w y) with e|e
      · exact step x y hx hy e (by omega)
      · rw [L.skew,K.skew,step y x hy hx e (by omega)]
  funext x y
  exact from_positive L K ((D.w x).natAbs + (D.w y).natAbs + 1 : ℕ)
    (pos _) x y (by omega) (by omega) (by omega)

end SignDomain
end LanglandsGroups.ChevalleyAllTypes
