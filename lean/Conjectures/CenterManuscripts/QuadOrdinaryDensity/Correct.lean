import Conjectures.CenterManuscripts.QuadOrdinaryDensity.Query

/- Apache-2.0. Soundness of the directed integer recurrence. -/
namespace OrdinaryQ
open Finset

def Encloses (b n : ℕ) (w x : ℝ) : Prop :=
  if b = 0 then w*n ≤ x*unitN else x*unitN ≤ w*n

theorem rounded {b p y n : ℕ} {w x z : ℝ} (hb : b = 0 ∨ b = 1)
    (hp : 2 < p) (hw : 0 ≤ w)
    (hy : Encloses b y (w/p-w/p/p) x) (hn : Encloses b n (w-w/p) z) :
    Encloses b ((unitN+(p-1)*(y+p*n))/(p*p) + b) w (w/p/p+x+z) := by
  let M := unitN+(p-1)*(y+p*n)
  have h0 : 0 < p := by omega
  have hr : 0 < (p:ℝ) := by exact_mod_cast h0
  have he : w*((M:ℝ)/(↑p*↑p)) =
      w/p/p*unitN+(w/p-w/p/p)*y+(w-w/p)*n := by
    unfold M
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p)]
    push_cast
    field_simp
    ring
  rcases hb with rfl|rfl
  · have hq : ↑(M/(p*p):ℕ) ≤ (M:ℝ)/(↑p*↑p) :=
      Nat.cast_div_le.trans (by rw [Nat.cast_mul])
    simp only [Encloses,ite_true,Nat.add_zero] at hy hn ⊢
    refine (mul_le_mul_of_nonneg_left hq hw).trans ?_
    rw [he]
    linarith
  have hq : (M:ℝ)/(↑p*↑p) ≤ ↑(M/(p*p)+1:ℕ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (Nat.lt_mul_div_succ M (Nat.mul_pos h0 h0)).le.trans_eq (mul_comm _ _)
  simp only [Encloses,one_ne_zero,ite_false] at hy hn ⊢
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq hw)
  rw [he]
  linarith

variable {b : ℕ} {s : Sample}

theorem unresolved {t B : ℕ} {F : Finset ℕ} {E : Event} {w : ℝ} (hb : b = 0 ∨ b = 1)
    (h : State B F E w) (hr : Reserve F t) : Encloses b (b*t) w (mass s (good B E)) := by
  rcases hb with rfl|rfl
  · simp only [Encloses,ite_true,zero_mul,Nat.cast_zero,mul_zero]
    exact mul_nonneg (mass_nonneg _ _) (by positivity)
  simpa [Encloses] using leaf_bound h hr s

def Bounds (z : ℕ × ℕ) (w x : ℝ) :=
  Encloses 0 z.1 w x ∧ Encloses 1 z.2 w x

theorem leaf_ok {t B : ℕ} {F : Finset ℕ} {E : Event} {w : ℝ}
    (h : State B F E w) (hr : Reserve F t) : Bounds (0,t) w (mass s (good B E)) := by
  constructor
  · simpa only [zero_mul] using unresolved (s:=s) (b:=0) (Or.inl rfl) h hr
  simpa only [one_mul] using unresolved (s:=s) (b:=1) (Or.inr rfl) h hr

theorem runList_ok {B f t : ℕ} {F : Finset ℕ} {E : Event} {w : ℝ}
    (next : ℕ → ℕ → ℕ → ℕ × ℕ)
    (ih : ∀ (p f' t' : ℕ) (F' : Finset ℕ) (E' : Event) (w' : ℝ),
      p.Prime → ¬ p ∣ B → State (B*p) F' E' w' → Marked (B*p) F' f' → Reserve F' t' →
      Bounds (next p f' t') w' (mass s (good (B*p) E')))
    (ps : List ℕ) (h : State B F E w) (hm : Marked B F f) (hr : Reserve F t)
    (he : ExactList B F ps) : Bounds (runList next ps f t) w (mass s (good B E)) := by
  induction ps generalizing f t F E w with
  | nil =>
    have hn : ¬ ∃ p, Active B F p := fun ⟨p,hp⟩ => List.not_mem_nil ((he.2 p).mpr hp)
    simp [runList,h.zero hn,Bounds,Encloses]
  | cons p ps ir =>
    have ha := (he.2 p).mp List.mem_cons_self
    have hr' := hr.step ha.1 ha.2.1 ha.2.2.2.1
    obtain ⟨hm1,hm2⟩ := hm.add ha.1
    rw [runList,h.step ha s]
    have y := ih p _ _ _ _ _ ha.1 ha.2.2.1 (h.yes ha) hm2 hr'
    have z := ir (h.no ha) hm1 hr' he.tail
    exact ⟨rounded (Or.inl rfl) ha.2.1 h.2.1.nonneg y.1 z.1,
      rounded (Or.inr rfl) ha.2.1 h.2.1.nonneg y.2 z.2⟩

theorem run_ok (s : Sample) (k : ℕ) (plan : Guide)
    {B f t : ℕ} {F : Finset ℕ} {E : Event} {w : ℝ} {D L : List ℕ}
    (h : State B F E w) (hm : Marked B F f) (hr : Reserve F t) (hd : Table B D)
    (hx : Matches D L) :
    Bounds (run tables k plan L D.length f t) w (mass s (good B E)) := by
  induction k generalizing plan B f t F E w D L with
  | zero => exact leaf_ok h hr
  | succ k ih =>
    cases plan with
    | leaf => exact leaf_ok h hr
    | fork ends more =>
      rw [run]
      split
      · exact leaf_ok h hr
      next hh =>
        apply runList_ok _ _ _ h hm hr (query_exact h.1 hd hx hm (by omega))
        intro p f' t' F' E' w' hp hf h' hm' hr'
        have hs : D.length*2 = (expand p D).length := by simp [expand,mul_two]
        rw [hs]
        exact ih _ h' hm' hr' (hd.grow hp hf) (hx.grow p)

end OrdinaryQ
