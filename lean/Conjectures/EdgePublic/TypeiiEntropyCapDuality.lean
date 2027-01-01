import Mathlib
namespace EntropyCap

theorem positive_case (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    IsGLB ((fun p : ℝ => a*p-r*Real.log p) '' Set.Ioi 0)
      (r*(1+Real.log (a/r))) ∧
    ∀ p : ℝ, 0 < p → (a*p-r*Real.log p = r*(1+Real.log (a/r)) ↔ p=r/a) := by
  let C := r*(1+Real.log (a/r))
  let f := fun p : ℝ => a*p-r*Real.log p
  have gap (p : ℝ) (hp : 0 < p) :
      f p-C = r*((a/r)*p-1-Real.log ((a/r)*p)) := by
    rw [Real.log_mul (div_pos ha hr).ne' hp.ne']
    dsimp [f,C]
    field_simp [ha.ne',hr.ne']
    ring
  have low (p : ℝ) (hp : 0 < p) : C ≤ f p := by
    have hl := Real.log_le_sub_one_of_pos (mul_pos (div_pos ha hr) hp)
    have hm := mul_nonneg hr.le (sub_nonneg.mpr hl)
    rw [← gap p hp] at hm
    linarith
  have hp0 : 0 < r/a := div_pos hr ha
  have hx0 : (a/r)*(r/a) = 1 := by field_simp [ha.ne',hr.ne']
  have val : f (r/a) = C := by
    have h := gap (r/a) hp0
    rw [hx0,Real.log_one] at h
    linarith
  refine ⟨?_,?_⟩
  · change IsGLB (f '' Set.Ioi 0) C
    constructor
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := hx
      exact low p hp
    · intro x hx
      have h := hx (show f (r/a) ∈ f '' Set.Ioi 0 from ⟨r/a,hp0,rfl⟩)
      rwa [val] at h
  · intro p hp
    change f p=C ↔ p=r/a
    constructor
    · intro he
      by_contra hn
      have hne : (a/r)*p ≠ 1 := by
        intro hx
        apply hn
        field_simp [ha.ne',hr.ne'] at hx ⊢
        nlinarith
      have hl := Real.log_lt_sub_one_of_pos (mul_pos (div_pos ha hr) hp) hne
      have hm := mul_pos hr (sub_pos.mpr hl)
      rw [← gap p hp,he] at hm
      linarith
    · intro he
      simpa [he] using val

end EntropyCap

theorem Conjectures.EdgePublic.TypeiiEntropyCapDuality : (by
  classical
  exact (∀ ρ : ℝ, 0 ≤ ρ →
  let g := fun p : ℝ => p - ρ * (Real.log p + 4*Real.pi*p)
  let S := g '' Set.Ioi 0
  (ρ < 1/(4*Real.pi) →
    IsGLB S (ρ * (1 + Real.log ((1-4*Real.pi*ρ)/ρ))) ∧
    (∀ p : ℝ, 0 < p →
      (g p = ρ * (1 + Real.log ((1-4*Real.pi*ρ)/ρ)) ↔
        0 < ρ ∧ p = ρ / (1-4*Real.pi*ρ)))) ∧
  (1/(4*Real.pi) ≤ ρ → ¬ BddBelow S))) := by
  classical
  intro ρ hρ g S
  have hpi : 0 < 4*Real.pi := by positivity
  constructor
  · intro hsub
    by_cases hzero : ρ=0
    · subst ρ
      have hz : IsGLB (Set.Ioi (0:ℝ)) 0 := by
        constructor
        · intro x hx
          exact hx.le
        · intro x hx
          by_contra hn
          have hp : 0 < x/2 := by linarith
          have hh : x ≤ x/2 := hx (show x/2 ∈ Set.Ioi (0:ℝ) from hp)
          linarith
      constructor
      · simpa [S,g] using hz
      · intro p hp
        simp [g,hp.ne']
    · have hr : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hzero)
      have ha : 0 < 1-4*Real.pi*ρ := by
        have hh := (lt_div_iff₀ hpi).mp hsub
        nlinarith
      have heq : g = fun p : ℝ => (1-4*Real.pi*ρ)*p-ρ*Real.log p := by
        funext p
        dsimp [g]
        ring
      obtain ⟨hl,hu⟩ := EntropyCap.positive_case (1-4*Real.pi*ρ) ρ ha hr
      constructor
      · change IsGLB (g '' Set.Ioi 0) _
        rw [heq]
        exact hl
      · intro p hp
        rw [heq]
        exact (hu p hp).trans (by simp [hr])
  · intro hsuper hbounded
    obtain ⟨b,hb⟩ := hbounded
    have hr : 0 < ρ := (one_div_pos.mpr hpi).trans_le hsuper
    have ha : 1-4*Real.pi*ρ ≤ 0 := by
      have hh := (div_le_iff₀ hpi).mp hsuper
      nlinarith
    let p := Real.exp ((1-b)/ρ)
    have hp : 0 < p := Real.exp_pos _
    have hlin : (1-4*Real.pi*ρ)*p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha hp.le
    have hlog : Real.log p = (1-b)/ρ := Real.log_exp _
    have hc : ρ*((1-b)/ρ) = 1-b := by field_simp [hr.ne']
    have hh := hb (show g p ∈ S from ⟨p,hp,rfl⟩)
    change b ≤ p-ρ*(Real.log p+4*Real.pi*p) at hh
    rw [hlog] at hh
    nlinarith
