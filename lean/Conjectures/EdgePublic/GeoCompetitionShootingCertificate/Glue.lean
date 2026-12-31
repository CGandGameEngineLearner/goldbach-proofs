import Mathlib

namespace GeoShootAux

section

/-- Glue two differentiable functions at a point where value and derivative agree. -/
theorem glu_pw (f g f' g' : ℝ → ℝ) (c t : ℝ) (hfg : f c = g c) (hfg' : f' c = g' c)
    (hf : t ≤ c → HasDerivAt f (f' t) t) (hg : c ≤ t → HasDerivAt g (g' t) t) :
    HasDerivAt (fun s => if s ≤ c then f s else g s) (if t ≤ c then f' t else g' t) t := by
  rcases lt_trichotomy t c with h | h | h
  · have h1 : (fun s => if s ≤ c then f s else g s) =ᶠ[nhds t] f := by
      filter_upwards [Iio_mem_nhds h] with s hs
      have hs' : s ≤ c := le_of_lt hs
      simp only [ite_eq_left hs']
    rw [ite_eq_left h.le]
    exact (hf h.le).congr_of_eventuallyEq h1
  · subst h
    rw [ite_eq_left le_rfl]
    have hl : HasDerivWithinAt (fun s => if s ≤ t then f s else g s) (f' t) (Set.Iic t) t := by
      refine (hf le_rfl).hasDerivWithinAt.congr (fun s hs => ?_) ?_
      · have hs' : s ≤ t := hs
        simp only [ite_eq_left hs']
      · simp only [ite_eq_left (le_refl t)]
    have hr : HasDerivWithinAt (fun s => if s ≤ t then f s else g s) (f' t) (Set.Ici t) t := by
      have hg' := hg le_rfl
      rw [← hfg'] at hg'
      refine hg'.hasDerivWithinAt.congr (fun s hs => ?_) ?_
      · have hs' : t ≤ s := hs
        rcases eq_or_lt_of_le hs' with h | h
        · subst h
          simp only [ite_eq_left (le_refl t)]
          exact hfg
        · simp only [ite_eq_right (not_le.2 h)]
      · simp only [ite_eq_left (le_refl t)]
        exact hfg
    have h3 := hl.union hr
    rw [Set.Iic_union_Ici] at h3
    exact h3.hasDerivAt Filter.univ_mem
  · have h1 : (fun s => if s ≤ c then f s else g s) =ᶠ[nhds t] g := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      have hs' : c < s := hs
      simp only [ite_eq_right (not_le.2 hs')]
    rw [ite_eq_right (not_le.2 h)]
    exact (hg h.le).congr_of_eventuallyEq h1

/-- A derivative chain with continuous second derivative gives a `C^2` function. -/
theorem glu_cd (u u1 u2 : ℝ → ℝ) (h1 : ∀ t, HasDerivAt u (u1 t) t)
    (h2 : ∀ t, HasDerivAt u1 (u2 t) t) (hc : Continuous u2) :
    ContDiff ℝ 2 u ∧ deriv u = u1 ∧ deriv (deriv u) = u2 := by
  have e1 : deriv u = u1 := funext fun t => (h1 t).deriv
  have e2 : deriv u1 = u2 := funext fun t => (h2 t).deriv
  refine ⟨?_, e1, by rw [e1, e2]⟩
  have h3 : ContDiff ℝ 1 u1 :=
    contDiff_one_iff_deriv.2 ⟨fun t => (h2 t).differentiableAt, by rw [e2]; exact hc⟩
  have h4 : ContDiff ℝ (1 + 1) u := by
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun t => (h1 t).differentiableAt, ?_, ?_⟩
    · intro h
      exact absurd h (by simp)
    · rw [e1]
      exact h3
  have e3 : ((1 : WithTop ℕ∞) + 1) = 2 := one_add_one_eq_two
  rw [e3] at h4
  exact h4

theorem glu_quad (A B C a t : ℝ) :
    HasDerivAt (fun s => A + B * (s - a) + C * (s - a) ^ 2 / 2) (B + C * (t - a)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s - a) 1 t := (hasDerivAt_id t).sub_const a
  have h2 := ((h1.const_mul B).add (((h1.pow 2).const_mul C).div_const 2)).const_add A
  have e : (B * 1 + C * (((2:ℕ):ℝ) * (t - a) ^ (2 - 1) * 1) / 2) = B + C * (t - a) := by
    norm_num
    ring
  rw [e] at h2
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply, Pi.pow_apply]
  ring

theorem glu_lin (B C a t : ℝ) :
    HasDerivAt (fun s => B + C * (s - a)) C t := by
  have h1 : HasDerivAt (fun s : ℝ => s - a) 1 t := (hasDerivAt_id t).sub_const a
  have h2 := (h1.const_mul C).const_add B
  rw [mul_one] at h2
  exact h2

/-- Quadratic extension of a derivative chain on `[a, b]` to a `C^2` function on the line. -/
theorem glu_ext (a b : ℝ) (hab : a ≤ b) (f f1 f2 : ℝ → ℝ)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f1 t) t ∧ HasDerivAt f1 (f2 t) t)
    (hc : ContinuousOn f2 (Set.Icc a b)) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧
      ∀ t ∈ Set.Icc a b, u t = f t ∧ deriv u t = f1 t ∧ deriv (deriv u) t = f2 t := by
  obtain ⟨r0, hr0⟩ : ∃ r : ℝ → ℝ, r = fun s =>
      if s ≤ b then f s else f b + f1 b * (s - b) + f2 b * (s - b) ^ 2 / 2 := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ r : ℝ → ℝ, r = fun s =>
      if s ≤ b then f1 s else f1 b + f2 b * (s - b) := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r : ℝ → ℝ, r = fun s => if s ≤ b then f2 s else f2 b := ⟨_, rfl⟩
  have hR : ∀ t, a ≤ t → HasDerivAt r0 (r1 t) t ∧ HasDerivAt r1 (r2 t) t := by
    intro t hat
    rw [hr0, hr1, hr2]
    constructor
    · exact glu_pw f (fun s => f b + f1 b * (s - b) + f2 b * (s - b) ^ 2 / 2) f1
        (fun s => f1 b + f2 b * (s - b)) b t (by simp) (by simp)
        (fun h => (hf t ⟨hat, h⟩).1) (fun _ => glu_quad _ _ _ _ _)
    · exact glu_pw f1 (fun s => f1 b + f2 b * (s - b)) f2 (fun _ => f2 b) b t (by simp) rfl
        (fun h => (hf t ⟨hat, h⟩).2) (fun _ => glu_lin _ _ _ _)
  have hr0a : r0 a = f a := by
    rw [hr0]
    exact ite_eq_left hab
  have hr1a : r1 a = f1 a := by
    rw [hr1]
    exact ite_eq_left hab
  have hr2a : r2 a = f2 a := by
    rw [hr2]
    exact ite_eq_left hab
  obtain ⟨u0, hu0⟩ : ∃ u : ℝ → ℝ, u = fun s =>
      if s ≤ a then f a + f1 a * (s - a) + f2 a * (s - a) ^ 2 / 2 else r0 s := ⟨_, rfl⟩
  obtain ⟨u1, hu1⟩ : ∃ u : ℝ → ℝ, u = fun s =>
      if s ≤ a then f1 a + f2 a * (s - a) else r1 s := ⟨_, rfl⟩
  obtain ⟨u2, hu2⟩ : ∃ u : ℝ → ℝ, u = fun s => if s ≤ a then f2 a else r2 s := ⟨_, rfl⟩
  have h1 : ∀ t, HasDerivAt u0 (u1 t) t := by
    intro t
    rw [hu0, hu1]
    exact glu_pw (fun s => f a + f1 a * (s - a) + f2 a * (s - a) ^ 2 / 2) r0
      (fun s => f1 a + f2 a * (s - a)) r1 a t (by simp [hr0a]) (by simp [hr1a])
      (fun _ => glu_quad _ _ _ _ _) (fun h => (hR t h).1)
  have h2 : ∀ t, HasDerivAt u1 (u2 t) t := by
    intro t
    rw [hu1, hu2]
    exact glu_pw (fun s => f1 a + f2 a * (s - a)) r1 (fun _ => f2 a) r2 a t (by simp [hr1a])
      hr2a.symm (fun _ => glu_lin _ _ _ _) (fun h => (hR t h).2)
  have h3 : Continuous u2 := by
    have e : u2 = f2 ∘ (fun t => max a (min b t)) := by
      funext t
      rw [hu2, hr2]
      simp only [Function.comp]
      by_cases h1 : t ≤ a
      · rw [ite_eq_left h1, max_eq_left ((min_le_right b t).trans h1)]
      · rw [ite_eq_right h1]
        have h1' : a < t := not_le.1 h1
        by_cases h2 : t ≤ b
        · rw [ite_eq_left h2, min_eq_right h2, max_eq_right h1'.le]
        · have h2' : b < t := not_le.1 h2
          rw [ite_eq_right h2, min_eq_left h2'.le, max_eq_right hab]
    rw [e]
    exact hc.comp_continuous (by fun_prop)
      (fun t => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩)
  obtain ⟨hcd, e1, e2⟩ := glu_cd u0 u1 u2 h1 h2 h3
  refine ⟨u0, hcd, fun t ht => ?_⟩
  rw [e2, e1]
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [← h, hu0, hu1, hu2]
    simp
  · have h' : ¬ t ≤ a := not_le.2 h
    rw [hu0, hu1, hu2, hr0, hr1, hr2]
    simp only [ite_eq_right h', ite_eq_left ht.2]
    exact ⟨trivial, trivial, trivial⟩

/-- The glued function: piece `k` lives on global times `[k/H, (k+1)/H]`. -/
noncomputable def glu_fn (H : ℝ) (F : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => F 0
  | m + 1 => fun t =>
      if t ≤ ((m:ℝ) + 1) / H then glu_fn H F m t else F (m + 1) (t - ((m:ℝ) + 1) / H)

theorem glu_fn_zero (H : ℝ) (F : ℕ → ℝ → ℝ) : glu_fn H F 0 = F 0 := rfl

theorem glu_fn_succ (H : ℝ) (F : ℕ → ℝ → ℝ) (m : ℕ) :
    glu_fn H F (m + 1) = fun t =>
      if t ≤ ((m:ℝ) + 1) / H then glu_fn H F m t else F (m + 1) (t - ((m:ℝ) + 1) / H) := rfl

theorem glu_fn_at0 (H : ℝ) (hH : 0 < H) (F : ℕ → ℝ → ℝ) (m : ℕ) :
    glu_fn H F m 0 = F 0 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : (0:ℝ) ≤ ((m:ℝ) + 1) / H := by positivity
    simp only [glu_fn_succ]
    rw [ite_eq_left h]
    exact ih

theorem glu_fn_right (H : ℝ) (hH : 0 < H) (F : ℕ → ℝ → ℝ) (m : ℕ)
    (hm : ∀ k < m, F (k + 1) 0 = F k (1 / H)) (t : ℝ) (ht : (m:ℝ) / H ≤ t) :
    glu_fn H F m t = F m (t - (m:ℝ) / H) := by
  induction m generalizing t with
  | zero =>
    rw [glu_fn_zero]
    simp
  | succ m ih =>
    have hc : ((m + 1 : ℕ) : ℝ) = (m:ℝ) + 1 := by push_cast; ring
    rw [hc] at ht ⊢
    simp only [glu_fn_succ]
    by_cases h : t ≤ ((m:ℝ) + 1) / H
    · have e : t = ((m:ℝ) + 1) / H := le_antisymm h ht
      rw [ite_eq_left h, e]
      have h0 : (m:ℝ) / H ≤ ((m:ℝ) + 1) / H := by
        apply div_le_div_of_nonneg_right _ hH.le
        linarith
      rw [ih (fun k hk => hm k (Nat.lt_succ_of_lt hk)) _ h0]
      have e1 : ((m:ℝ) + 1) / H - (m:ℝ) / H = 1 / H := by ring
      have e2 : ((m:ℝ) + 1) / H - ((m:ℝ) + 1) / H = 0 := sub_self _
      rw [e1, e2]
      exact (hm m (Nat.lt_succ_self m)).symm
    · rw [ite_eq_right h]

theorem glu_fn_mul (H : ℝ) (U V : ℕ → ℝ → ℝ) (m : ℕ) (t : ℝ) :
    glu_fn H (fun k τ => V k τ ^ 2 * U k τ) m t = glu_fn H V m t ^ 2 * glu_fn H U m t := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [glu_fn_succ]
    split_ifs
    · exact ih
    · rfl

theorem glu_fn_deriv (H : ℝ) (hH : 0 < H) (F F1 : ℕ → ℝ → ℝ) (m : ℕ)
    (hd : ∀ k ≤ m, ∀ τ : ℝ, |τ| < 2 / H → HasDerivAt (F k) (F1 k τ) τ)
    (hm : ∀ k < m, F (k + 1) 0 = F k (1 / H))
    (hm1 : ∀ k < m, F1 (k + 1) 0 = F1 k (1 / H))
    (t : ℝ) (ht0 : -(1 / H) < t) (ht1 : t < ((m:ℝ) + 2) / H) :
    HasDerivAt (glu_fn H F m) (glu_fn H F1 m t) t := by
  induction m generalizing t with
  | zero =>
    rw [glu_fn_zero, glu_fn_zero]
    refine hd 0 le_rfl t ?_
    rw [abs_lt]
    have e : ((0:ℕ):ℝ) = 0 := Nat.cast_zero
    rw [e, zero_add] at ht1
    have h1 : (0:ℝ) < 1 / H := by positivity
    have h2 : (2:ℝ) / H = 1 / H + 1 / H := by ring
    constructor <;> linarith
  | succ m ih =>
    have hc : ((m + 1 : ℕ) : ℝ) = (m:ℝ) + 1 := by push_cast; ring
    rw [hc] at ht1
    have hpos : (0:ℝ) < 1 / H := by positivity
    obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = ((m:ℝ) + 1) / H := ⟨_, rfl⟩
    have e1 : c - (m:ℝ) / H = 1 / H := by rw [hcdef]; ring
    have h0 : (m:ℝ) / H ≤ c := by linarith
    have e2 : ((m:ℝ) + 1 + 2) / H - c = 2 / H := by rw [hcdef]; ring
    have e3 : ((m:ℝ) + 2) / H - c = 1 / H := by rw [hcdef]; ring
    have e4 : (2:ℝ) / H = 1 / H + 1 / H := by ring
    have hm' : ∀ k < m, F (k + 1) 0 = F k (1 / H) := fun k hk => hm k (Nat.lt_succ_of_lt hk)
    have hm1' : ∀ k < m, F1 (k + 1) 0 = F1 k (1 / H) :=
      fun k hk => hm1 k (Nat.lt_succ_of_lt hk)
    have hfg : glu_fn H F m c = (fun s => F (m + 1) (s - c)) c := by
      rw [glu_fn_right H hH F m hm' c h0, e1]
      simp only [sub_self]
      exact (hm m (Nat.lt_succ_self m)).symm
    have hfg' : glu_fn H F1 m c = (fun s => F1 (m + 1) (s - c)) c := by
      rw [glu_fn_right H hH F1 m hm1' c h0, e1]
      simp only [sub_self]
      exact (hm1 m (Nat.lt_succ_self m)).symm
    have key : HasDerivAt (fun s => if s ≤ c then glu_fn H F m s else F (m + 1) (s - c))
        (if t ≤ c then glu_fn H F1 m t else F1 (m + 1) (t - c)) t := by
      refine glu_pw (glu_fn H F m) (fun s => F (m + 1) (s - c)) (glu_fn H F1 m)
        (fun s => F1 (m + 1) (s - c)) c t hfg hfg' ?_ ?_
      · intro htc
        refine ih (fun k hk => hd k (Nat.le_succ_of_le hk)) hm' hm1' t ht0 ?_
        linarith
      · intro htc
        refine HasDerivAt.comp_sub_const t c ?_
        refine hd (m + 1) le_rfl (t - c) ?_
        rw [abs_lt]
        constructor <;> linarith
    rw [glu_fn_succ, glu_fn_succ, ← hcdef]
    exact key

theorem glue_ode (n : ℕ) (hn : 0 < n) (H : ℝ) (hH : 0 < H) (U U1 V V1 : ℕ → ℝ → ℝ)
    (hd : ∀ k < n, ∀ τ : ℝ, |τ| < 2/H →
      HasDerivAt (U k) (U1 k τ) τ ∧ HasDerivAt (U1 k) (V k τ ^ 2 * U k τ) τ ∧
      HasDerivAt (V k) (V1 k τ) τ ∧ HasDerivAt (V1 k) (U k τ ^ 2 * V k τ) τ)
    (hm : ∀ k, k + 1 < n → U (k+1) 0 = U k (1/H) ∧ U1 (k+1) 0 = U1 k (1/H) ∧
      V (k+1) 0 = V k (1/H) ∧ V1 (k+1) 0 = V1 k (1/H)) :
    ∃ u v : ℝ → ℝ, ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧
      u 0 = U 0 0 ∧ v 0 = V 0 0 ∧ deriv u 0 = U1 0 0 ∧ deriv v 0 = V1 0 0 ∧
      (∀ t ∈ Set.Icc (0:ℝ) ((n:ℝ) / H),
        deriv (deriv u) t = v t ^ 2 * u t ∧ deriv (deriv v) t = u t ^ 2 * v t) ∧
      u ((n:ℝ) / H) = U (n-1) (1/H) ∧ v ((n:ℝ) / H) = V (n-1) (1/H) ∧
      deriv u ((n:ℝ) / H) = U1 (n-1) (1/H) ∧ deriv v ((n:ℝ) / H) = V1 (n-1) (1/H) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub]
  have hcast : ((m + 1 : ℕ) : ℝ) = (m:ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hpos : (0:ℝ) < 1 / H := by positivity
  have hT0 : (0:ℝ) ≤ ((m:ℝ) + 1) / H := by positivity
  have eT : ((m:ℝ) + 1) / H - (m:ℝ) / H = 1 / H := by ring
  have eT2 : ((m:ℝ) + 2) / H - ((m:ℝ) + 1) / H = 1 / H := by ring
  have hTm : (m:ℝ) / H ≤ ((m:ℝ) + 1) / H := by linarith
  have hmU : ∀ k < m, U (k + 1) 0 = U k (1 / H) := fun k hk => (hm k (by omega)).1
  have hmU1 : ∀ k < m, U1 (k + 1) 0 = U1 k (1 / H) := fun k hk => (hm k (by omega)).2.1
  have hmV : ∀ k < m, V (k + 1) 0 = V k (1 / H) := fun k hk => (hm k (by omega)).2.2.1
  have hmV1 : ∀ k < m, V1 (k + 1) 0 = V1 k (1 / H) := fun k hk => (hm k (by omega)).2.2.2
  have hmU2 : ∀ k < m, (fun k τ => V k τ ^ 2 * U k τ) (k + 1) 0
      = (fun k τ => V k τ ^ 2 * U k τ) k (1 / H) := by
    intro k hk
    simp only [hmU k hk, hmV k hk]
  have hmV2 : ∀ k < m, (fun k τ => U k τ ^ 2 * V k τ) (k + 1) 0
      = (fun k τ => U k τ ^ 2 * V k τ) k (1 / H) := by
    intro k hk
    simp only [hmU k hk, hmV k hk]
  have hD : ∀ t, -(1 / H) < t → t < ((m:ℝ) + 2) / H →
      HasDerivAt (glu_fn H U m) (glu_fn H U1 m t) t ∧
      HasDerivAt (glu_fn H U1 m) (glu_fn H V m t ^ 2 * glu_fn H U m t) t ∧
      HasDerivAt (glu_fn H V m) (glu_fn H V1 m t) t ∧
      HasDerivAt (glu_fn H V1 m) (glu_fn H U m t ^ 2 * glu_fn H V m t) t := by
    intro t ht0 ht1
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact glu_fn_deriv H hH U U1 m (fun k hk τ hτ => (hd k (by omega) τ hτ).1)
        hmU hmU1 t ht0 ht1
    · rw [← glu_fn_mul]
      exact glu_fn_deriv H hH U1 (fun k τ => V k τ ^ 2 * U k τ) m
        (fun k hk τ hτ => (hd k (by omega) τ hτ).2.1) hmU1 hmU2 t ht0 ht1
    · exact glu_fn_deriv H hH V V1 m (fun k hk τ hτ => (hd k (by omega) τ hτ).2.2.1)
        hmV hmV1 t ht0 ht1
    · rw [← glu_fn_mul]
      exact glu_fn_deriv H hH V1 (fun k τ => U k τ ^ 2 * V k τ) m
        (fun k hk τ hτ => (hd k (by omega) τ hτ).2.2.2) hmV1 hmV2 t ht0 ht1
  have hI : ∀ t ∈ Set.Icc (0:ℝ) (((m:ℝ) + 1) / H),
      -(1 / H) < t ∧ t < ((m:ℝ) + 2) / H := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcU : ContinuousOn (glu_fn H U m) (Set.Icc (0:ℝ) (((m:ℝ) + 1) / H)) :=
    fun t ht => (hD t (hI t ht).1 (hI t ht).2).1.continuousAt.continuousWithinAt
  have hcV : ContinuousOn (glu_fn H V m) (Set.Icc (0:ℝ) (((m:ℝ) + 1) / H)) :=
    fun t ht => (hD t (hI t ht).1 (hI t ht).2).2.2.1.continuousAt.continuousWithinAt
  obtain ⟨u, hu, hu'⟩ := glu_ext 0 (((m:ℝ) + 1) / H) hT0 (glu_fn H U m) (glu_fn H U1 m)
    (fun t => glu_fn H V m t ^ 2 * glu_fn H U m t)
    (fun t ht => ⟨(hD t (hI t ht).1 (hI t ht).2).1, (hD t (hI t ht).1 (hI t ht).2).2.1⟩)
    ((hcV.pow 2).mul hcU)
  obtain ⟨v, hv, hv'⟩ := glu_ext 0 (((m:ℝ) + 1) / H) hT0 (glu_fn H V m) (glu_fn H V1 m)
    (fun t => glu_fn H U m t ^ 2 * glu_fn H V m t)
    (fun t ht => ⟨(hD t (hI t ht).1 (hI t ht).2).2.2.1, (hD t (hI t ht).1 (hI t ht).2).2.2.2⟩)
    ((hcU.pow 2).mul hcV)
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) (((m:ℝ) + 1) / H) := ⟨le_rfl, hT0⟩
  have hT : ((m:ℝ) + 1) / H ∈ Set.Icc (0:ℝ) (((m:ℝ) + 1) / H) := ⟨hT0, le_rfl⟩
  refine ⟨u, v, hu, hv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hu' 0 h0).1]
    exact glu_fn_at0 H hH U m
  · rw [(hv' 0 h0).1]
    exact glu_fn_at0 H hH V m
  · rw [(hu' 0 h0).2.1]
    exact glu_fn_at0 H hH U1 m
  · rw [(hv' 0 h0).2.1]
    exact glu_fn_at0 H hH V1 m
  · intro t ht
    rw [(hu' t ht).2.2, (hv' t ht).2.2, (hu' t ht).1, (hv' t ht).1]
    exact ⟨rfl, rfl⟩
  · rw [(hu' _ hT).1, glu_fn_right H hH U m hmU _ hTm, eT]
  · rw [(hv' _ hT).1, glu_fn_right H hH V m hmV _ hTm, eT]
  · rw [(hu' _ hT).2.1, glu_fn_right H hH U1 m hmU1 _ hTm, eT]
  · rw [(hv' _ hT).2.1, glu_fn_right H hH V1 m hmV1 _ hTm, eT]

end

end GeoShootAux
