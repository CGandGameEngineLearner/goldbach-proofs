import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.PolynomialPart

namespace LanglandsBCKit.GlobalInterfaces

/-! Polynomial comparison along all translates of one ray. A mode
may be constant on the sampling direction. A difference in a second
direction still removes it. Each mode may use a different direction. -/

noncomputable section
namespace LanglandsBCGlobal.Arthur.Chamber

open Polynomial Filter Topology
variable {A : Type*} [AddCommMonoid A]

def delta (v : A) (r : ℂ) (f : A → ℂ) (x : A) := f (x + v) - r * f x

inductive Oscillatory : (A → ℂ) → Prop
  | zero : Oscillatory 0
  | step {f : A → ℂ} (v : A) (r : ℂ) (hr : r ≠ 1)
      (h : Oscillatory (delta v r f)) : Oscillatory f

variable {f g : A → ℂ}

namespace Oscillatory

theorem diff (h : Oscillatory f) (v : A) (r : ℂ) : Oscillatory (delta v r f) := by
  induction h with
  | zero =>
    have e : delta v r (0 : A → ℂ) = 0 := by funext; simp [delta]
    rw [e]
    exact zero
  | @step f w s hs _ ih =>
    apply step w s hs
    have e : delta w s (delta v r f) = delta v r (delta w s f) := by
      funext x
      unfold delta
      rw [add_right_comm x w v]
      ring
    rw [e]
    exact ih

theorem add (h : Oscillatory f) (hg : Oscillatory g) : Oscillatory (f + g) := by
  induction h generalizing g with
  | zero => simpa using hg
  | @step f v r hr _ ih =>
    apply step v r hr
    have e : delta v r (f+g) = delta v r f + delta v r g := by
      funext x
      simp only [delta, Pi.add_apply]
      ring
    rw [e]
    exact ih (hg.diff v r)

theorem scale (h : Oscillatory f) (a : ℂ) : Oscillatory (fun x => a * f x) := by
  induction h with
  | zero =>
    convert zero using 1
    funext x
    simp
  | @step f v r hr _ ih =>
    apply step v r hr
    convert ih using 1
    funext x
    unfold delta
    ring

theorem sub (h : Oscillatory f) (hg : Oscillatory g) : Oscillatory (f - g) := by
  simpa only [sub_eq_add_neg, neg_one_mul, Pi.neg_def] using h.add (hg.scale (-1))

theorem total {I : Type*} (s : Finset I) (F : I → A → ℂ) (h : ∀ i ∈ s, Oscillatory (F i)) :
    Oscillatory (fun x => ∑ i ∈ s, F i x) := by
  have e : (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, F i := by funext x; rw [Finset.sum_apply]
  rw [e]
  exact Finset.sum_induction F Oscillatory (fun _ _ => add) zero h

theorem character {v : A} {r : ℂ} (hr : r ≠ 1) (h : ∀ x, f (x + v) = r * f x) :
    Oscillatory f := by
  apply step v r hr
  have e : delta v r f = 0 := by funext x; simp [delta,h]
  rw [e]
  exact zero

theorem coordinate (h : Oscillatory f) (a : A → ℂ) (ha : ∀ x y, a (x+y) = a x + a y) :
    Oscillatory (fun x => a x * f x) := by
  induction h with
  | zero =>
    convert zero using 1
    funext x
    simp
  | @step f v r hr h ih =>
    apply step v r hr
    have hw := step v r hr h
    convert (ih.add (h.scale (a v))).add (hw.scale (a v * r)) using 1
    funext x
    simp only [delta,ha,Pi.add_apply]
    ring

end Oscillatory

def Along (p : A → ℂ) : Prop :=
  ∀ x v : A, ∃ P : ℂ[X], ∀ n : ℕ, P.eval (n : ℂ) = p (x + n • v)

namespace Along

theorem diff (h : Along f) (v : A) (r : ℂ) : Along (delta v r f) := by
  intro x w
  obtain ⟨p,hp⟩ := h (x+v) w
  obtain ⟨q,hq⟩ := h x w
  refine ⟨p - C r * q, fun n => ?_⟩
  rw [eval_sub,eval_mul,eval_C,hp,hq,add_right_comm x v]
  rfl

theorem sub (h : Along f) (k : Along g) : Along (f - g) := by
  intro x w
  obtain ⟨p,hp⟩ := h x w
  obtain ⟨q,hq⟩ := k x w
  exact ⟨p-q, fun n => by rw [eval_sub,hp,hq]; rfl⟩

theorem noEigenvalue (h : Along f) {v : A} {r : ℂ} (hr : r ≠ 1)
    (e : delta v r f = 0) : f = 0 := by
  funext x
  obtain ⟨p,hp⟩ := h x v
  have hval (n : ℕ) : f (x + n • v) = f x * r^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have t : f (x+n • v+v) = r * f (x+n • v) := sub_eq_zero.mp (congrFun e (x+n • v))
      rw [succ_nsmul, ← add_assoc,t,ih,pow_succ]
      ring
  have he : p = 0 := by
    apply (Modes.single (-f x) r hr).eliminates
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    rw [hp,hval,neg_mul,add_neg_cancel]
  simpa [he] using (hp 0).symm

theorem removes (h : Along f) (m : Oscillatory g) (w : A)
    (ht : ∀ x, Tendsto (fun n : ℕ => f (x+n • w) + g (x+n • w)) atTop (𝓝 0)) :
    f = 0 := by
  induction m generalizing f with
  | zero =>
    funext x
    obtain ⟨p,hp⟩ := h x w
    have he : p = 0 := Modes.polynomialVanishes (by simpa only [hp,Pi.zero_apply,add_zero]
      using (show Tendsto (fun n : ℕ => f (x+n • w) + (0 : A → ℂ) (x+n • w)) atTop (𝓝 0)
        from ht x))
    simpa [he] using (hp 0).symm
  | @step g v r hr _ ih =>
    apply h.noEigenvalue hr (v := v)
    apply ih (h.diff v r)
    intro x
    have t := (ht (x+v)).sub ((ht x).const_mul r)
    rw [mul_zero,sub_zero] at t
    apply t.congr'
    filter_upwards with n
    unfold delta
    rw [add_right_comm x v]
    ring

end Along

def Pattern (w : A) (F : A → ℕ → ℂ) (p : A → ℂ) : Prop :=
  ∃ f, Oscillatory f ∧ ∀ x, Tendsto
    (fun n : ℕ => F x n - (p (x+n • w) + f (x+n • w))) atTop (𝓝 0)

theorem comparePattern {F G : A → ℕ → ℂ} {p q : A → ℂ} {w : A} (hp : Along p) (hq : Along q)
    (hg : Pattern w F p) (hs : Pattern w G q)
    (h : ∀ x, Tendsto (fun n : ℕ => F x n - G x n) atTop (𝓝 0)) : p = q := by
  obtain ⟨a,ha,h₁⟩ := hg
  obtain ⟨b,hb,h₂⟩ := hs
  apply sub_eq_zero.mp
  apply (hp.sub hq).removes (ha.sub hb) w
  intro x
  have ht := ((h x).sub (h₁ x)).add (h₂ x)
  rw [sub_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards with n
  simp only [Pi.sub_apply]
  ring

abbrev Expansion (w : A) (F p : A → ℂ) : Prop :=
  Pattern w (fun x n => F (x+n • w)) p

theorem compare {F G p q : A → ℂ} {w : A} (hp : Along p) (hq : Along q)
    (hg : Expansion w F p) (hs : Expansion w G q)
    (h : ∀ x, Tendsto (fun n : ℕ => F (x+n • w) - G (x+n • w)) atTop (𝓝 0)) : p = q :=
  comparePattern hp hq hg hs h

end LanglandsBCGlobal.Arthur.Chamber
end

end LanglandsBCKit.GlobalInterfaces
