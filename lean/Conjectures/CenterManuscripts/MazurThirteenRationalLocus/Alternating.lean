import Mathlib
import Conjectures.CenterManuscripts.MazurThirteenRationalLocus.Duality

namespace X13.Cover

open Polynomial NumberField

noncomputable section

/- An odd dimensional alternating form has a radical. We give the
   three coordinates explicitly to avoid any choices of bases. -/
private theorem radical (β : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (hd : ∀ x, β x x = 0) :
    ∃ x : V, x ≠ 0 ∧ ∀ y : V, β x y = 0 := by
  let e : V := ![1,0,0]
  let f : V := ![0,1,0]
  let g : V := ![0,0,1]
  have rep (y : V) : y = y 0 • e + y 1 • f + y 2 • g := by
    funext i
    fin_cases i <;> simp [e,f,g]
  have test (x : V) (he : β x e = 0) (hf : β x f = 0) (hg : β x g = 0) :
      ∀ y : V, β x y = 0 := by
    intro y
    rw [rep y]
    simp [he, hf, hg]
  have skew (x y : V) : β y x = -β x y := by
    have h := hd (x+y)
    simp only [map_add, LinearMap.add_apply, hd] at h
    linarith
  let a := (β f g) • e - (β e g) • f + (β e f) • g
  by_cases ha : a = 0
  · have h1 := congrFun ha 1
    have h2 := congrFun ha 2
    simp [a,e,f,g] at h1 h2
    exact ⟨e, fun h => by simpa [e] using congrFun h 0, test e (hd e) h2 h1⟩
  · refine ⟨a, ha, test a ?_ ?_ ?_⟩ <;>
      simp only [a, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, smul_eq_mul, hd, skew e f, skew e g, skew f g] <;> ring

private theorem total (x : V) (h : ∀ y : V, top (iota * Q x * Q y) = 0) : x = 0 := by
  by_contra hx
  have hx' : Q x ≠ 0 := fun hq => hx (Q_inj (by rw [hq, map_zero]))
  obtain ⟨⟨c,d⟩, hc⟩ := splitEquiv.surjective (z^5 / Q x)
  rw [split_apply] at hc
  change Q c + iota * Q d = _ at hc
  have he : z^5 = Q x * Q c + iota * Q x * Q d := by
    calc
      _ = Q x * (z^5 / Q x) := (mul_div_cancel₀ _ hx').symm
      _ = _ := by rw [← hc]; ring
  have ht := top_high
  rw [he, map_add, top_mul_Q, h] at ht
  norm_num at ht

private theorem cross_zero (x y : V)
    (h : top ((Q x + iota * Q y)^2) = 0) :
    top (iota * Q x * Q y) = 0 := by
  have he : (Q x + iota * Q y)^2 =
      Q x * Q x - Q y * Q y + (iota * Q x * Q y + iota * Q x * Q y) := by
    linear_combination Q y^2 * iota_sq
  rw [he, map_add, map_sub, map_add, top_mul_Q, top_mul_Q] at h
  linarith

private def pairing (A B : V →ₗ[ℚ] V) : V →ₗ[ℚ] V →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ (fun x y => top (iota * Q (A x) * Q (B y)))
    (by intros; simp [mul_add, add_mul])
    (by intros; simp)
    (by intros; simp [mul_add])
    (by intros; simp)

theorem either_axis (D : V →ₗ[ℚ] (V × V))
    (h : ∀ a : V, top ((splitEquiv (D a))^2) = 0) :
    ∃ a : V, a ≠ 0 ∧ ((D a).1 = 0 ∨ (D a).2 = 0) := by
  let A := (LinearMap.fst ℚ V V).comp D
  let B := (LinearMap.snd ℚ V V).comp D
  by_cases hb : Function.Injective B
  · have hb' := LinearMap.injective_iff_surjective.mp hb
    have halt : ∀ x, pairing A B x x = 0 := fun x => cross_zero (A x) (B x) (h x)
    obtain ⟨a, ha, hr⟩ := radical _ halt
    refine ⟨a, ha, Or.inl (total (A a) ?_)⟩
    intro y
    obtain ⟨b, rfl⟩ := hb' y
    exact hr b
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at hb
    push Not at hb
    obtain ⟨a, hzero, ha⟩ := hb
    exact ⟨a, ha, Or.inr hzero⟩

end
end X13.Cover
