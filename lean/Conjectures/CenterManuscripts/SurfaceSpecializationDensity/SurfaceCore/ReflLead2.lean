import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.ReflSign

/-!
Two-level leading terms: `W = 1 + U + V` modulo `m^(k+2)` with `U` in `m^k` and `V` in `m^(k+1)`.
For `k >= 2` both levels are additive in products, so integer powers of words just scale them.
Also: integer powers of words (`zword`), products of lists of words, homogeneous components.
-/

namespace SurfaceCore

open MvPolynomial Matrix

noncomputable section

/-- Two-level leading data. -/
def Lead2 (k : ℕ) (W U V : M3) : Prop :=
  mlow k U ∧ mlow (k + 1) V ∧ mlow (k + 2) (W - 1 - U - V)

theorem Lead2.sub_one {k : ℕ} {W U V : M3} (h : Lead2 k W U V) : mlow k (W - 1) := by
  have := mlow_add (mlow_add (mlow_mono (by omega) h.2.2) h.1) (mlow_mono (by omega) h.2.1)
  have e : W - 1 - U - V + U + V = W - 1 := by abel
  rwa [e] at this

theorem lead2_one (k : ℕ) : Lead2 k 1 0 0 :=
  ⟨mlow_zero k, mlow_zero (k + 1), by simpa using mlow_zero (k + 2)⟩

theorem lead2_mul {k : ℕ} (hk : 2 ≤ k) {W₁ W₂ U₁ U₂ V₁ V₂ : M3} (h₁ : Lead2 k W₁ U₁ V₁)
    (h₂ : Lead2 k W₂ U₂ V₂) : Lead2 k (W₁ * W₂) (U₁ + U₂) (V₁ + V₂) := by
  refine ⟨mlow_add h₁.1 h₂.1, mlow_add h₁.2.1 h₂.2.1, ?_⟩
  have e : W₁ * W₂ - 1 - (U₁ + U₂) - (V₁ + V₂) =
      (W₁ - 1 - U₁ - V₁) + (W₂ - 1 - U₂ - V₂) + (W₁ - 1) * (W₂ - 1) := by noncomm_ring
  rw [e]
  exact mlow_add (mlow_add h₁.2.2 h₂.2.2) (mlow_mono (by omega) (mlow_mul h₁.sub_one h₂.sub_one))

theorem lead2_inv {k : ℕ} (hk : 2 ≤ k) {W W' U V : M3} (hWW : W * W' = 1) (h : Lead2 k W U V) :
    Lead2 k W' (-U) (-V) := by
  refine ⟨mlow_neg h.1, mlow_neg h.2.1, ?_⟩
  have hV : W' - 1 = -((W - 1) * W') := by
    have h2 : -((W - 1) * W') = W' - W * W' := by noncomm_ring
    rw [h2, hWW]
  have hV1 : mlow k (W' - 1) := by
    rw [hV]
    have := mlow_mul h.sub_one (mlow_zero_left W')
    simpa using mlow_neg this
  have e : W' - 1 - -U - -V = -((W - 1) * (W' - 1)) - (W - 1 - U - V) := by
    have h2 : -((W - 1) * (W' - 1)) - (W - 1) = W' - W * W' := by noncomm_ring
    rw [hWW] at h2
    calc W' - 1 - -U - -V = (-((W - 1) * (W' - 1)) - (W - 1)) + U + V := by
          rw [h2]; noncomm_ring
      _ = -((W - 1) * (W' - 1)) - (W - 1 - U - V) := by noncomm_ring
  rw [e]
  exact mlow_sub (mlow_neg (mlow_mono (by omega) (mlow_mul h.sub_one hV1))) h.2.2

theorem lead2_pow {k : ℕ} (hk : 2 ≤ k) {W U V : M3} (h : Lead2 k W U V) (n : ℕ) :
    Lead2 k (W ^ n) (n • U) (n • V) := by
  induction n with
  | zero => simpa using lead2_one k
  | succ n ih =>
    rw [pow_succ, succ_nsmul, succ_nsmul]
    exact lead2_mul hk ih h

theorem lead2_of_lead_succ {k : ℕ} {W V : M3} (h : Lead (k + 1) W V) : Lead2 k W 0 V := by
  refine ⟨mlow_zero k, h.1, ?_⟩
  have := h.2
  simpa using this

/-- Entrywise homogeneous component. -/
def hcM (n : ℕ) (M : M3) : M3 := fun a b => homogeneousComponent n (M a b)

theorem low_of_ne {n : ℕ} {p : P3} (h : ∀ s ∈ p.support, s.degree ≠ n) (hp : low n p) :
    low (n + 1) p := fun s hs => lt_of_le_of_ne (hp s hs) (Ne.symm (h s hs))

theorem low_sub_hc {n : ℕ} {p : P3} (hp : low n p) : low (n + 1) (p - homogeneousComponent n p) := by
  intro s hs
  have hc : (p - homogeneousComponent n p).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [coeff_sub, coeff_homogeneousComponent] at hc
  have hsp : s ∈ p.support := by
    rw [MvPolynomial.mem_support_iff]
    intro h0; rw [h0] at hc; simp at hc
  have h1 := hp s hsp
  by_cases hd : s.degree = n
  · rw [if_pos hd, sub_self] at hc; exact absurd rfl hc
  · omega

theorem low_hc (n : ℕ) (p : P3) : low n (homogeneousComponent n p) := by
  intro s hs
  rw [support_homogeneousComponent, Finset.mem_filter] at hs
  omega

theorem hc_of_low {n j : ℕ} {p : P3} (hp : low n p) (hj : j < n) : homogeneousComponent j p = 0 := by
  apply homogeneousComponent_eq_zero'
  intro s hs
  have := hp s hs
  omega

theorem lead2_of_lead {k : ℕ} {W U : M3} (h : Lead k W U) :
    Lead2 k W U (hcM (k + 1) (W - 1 - U)) := by
  refine ⟨h.1, fun a b => low_hc _ _, ?_⟩
  intro a b
  have := low_sub_hc (h.2 a b)
  simpa [hcM, sub_sub] using this

/-- Read off the two homogeneous levels. -/
theorem lead2_hc_k {k : ℕ} (hk : 1 ≤ k) {W U V : M3} (h : Lead2 k W U V) (a b : Fin 3) :
    homogeneousComponent k (W a b) = homogeneousComponent k (U a b) := by
  have e : W a b = (1 : M3) a b + U a b + V a b + (W - 1 - U - V) a b := by
    simp only [Matrix.sub_apply]; ring
  rw [e, map_add, map_add, map_add, hc_of_low (h.2.1 a b) (by omega),
    hc_of_low (h.2.2 a b) (by omega)]
  have h1 : homogeneousComponent k ((1 : M3) a b) = 0 := by
    rw [Matrix.one_apply]
    split_ifs
    · rw [show (1 : P3) = C 1 by simp]
      exact homogeneousComponent_eq_zero _ _ (by simp; omega)
    · simp
  rw [h1]; ring

theorem lead2_hc_k1 {k : ℕ} {W U V : M3} (h : Lead2 k W U V) (a b : Fin 3) :
    homogeneousComponent (k + 1) (W a b) =
      homogeneousComponent (k + 1) (U a b) + homogeneousComponent (k + 1) (V a b) := by
  have e : W a b = (1 : M3) a b + U a b + V a b + (W - 1 - U - V) a b := by
    simp only [Matrix.sub_apply]; ring
  rw [e, map_add, map_add, map_add, hc_of_low (h.2.2 a b) (by omega)]
  have h1 : homogeneousComponent (k + 1) ((1 : M3) a b) = 0 := by
    rw [Matrix.one_apply]
    split_ifs
    · rw [show (1 : P3) = C 1 by simp]
      exact homogeneousComponent_eq_zero _ _ (by simp)
    · simp
  rw [h1]; ring

/-- `n`-fold concatenation. -/
def rep (w : List (Fin 3)) (n : ℕ) : List (Fin 3) := (List.replicate n w).flatten

theorem wmat_rep (w : List (Fin 3)) (n : ℕ) : wmat (rep w n) = wmat w ^ n := by
  induction n with
  | zero => simp [rep]
  | succ n ih =>
    rw [rep, List.replicate_succ', List.flatten_append, wmat_append, ← rep, ih, pow_succ]
    simp

/-- Integer power of a word. -/
def zword (w : List (Fin 3)) (n : ℤ) : List (Fin 3) :=
  if 0 ≤ n then rep w n.toNat else rep w.reverse (-n).toNat

theorem lead2_zword {k : ℕ} (hk : 2 ≤ k) {w : List (Fin 3)} {U V : M3} (h : Lead2 k (wmat w) U V)
    (n : ℤ) : Lead2 k (wmat (zword w n)) (n • U) (n • V) := by
  unfold zword
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [Int.toNat_natCast, wmat_rep]
    have := lead2_pow hk h m
    simpa using this
  · obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat (by omega : n ≤ 0)
    subst hm
    rw [neg_neg, Int.toNat_natCast, wmat_rep]
    have hi := lead2_inv hk (wmat_mul_reverse w) h
    have := lead2_pow hk hi m
    simpa using this

theorem axisA_rep {w : List (Fin 3)} (h : axisA (wmat w)) (n : ℕ) : axisA (wmat (rep w n)) := by
  unfold axisA at *
  rw [wmat_rep, map_pow, h, one_pow]

theorem axisA_reverse {w : List (Fin 3)} (h : axisA (wmat w)) : axisA (wmat w.reverse) := by
  unfold axisA at *
  have h1 := congrArg evA.mapMatrix (wmat_mul_reverse w)
  rw [map_mul, map_one, h, one_mul] at h1
  exact h1

theorem axisA_zword {w : List (Fin 3)} (h : axisA (wmat w)) (n : ℤ) : axisA (wmat (zword w n)) := by
  unfold zword
  split_ifs
  · exact axisA_rep h _
  · exact axisA_rep (axisA_reverse h) _

theorem axisA_append {u v : List (Fin 3)} (hu : axisA (wmat u)) (hv : axisA (wmat v)) :
    axisA (wmat (u ++ v)) := by
  unfold axisA at *
  rw [wmat_append, map_mul, hu, hv, one_mul]

/-- Products of a family of words over a list. -/
theorem lead2_flatten {k : ℕ} (hk : 2 ≤ k) {ι : Type*} (l : List ι) (w : ι → List (Fin 3))
    (U V : ι → M3) (h : ∀ i ∈ l, Lead2 k (wmat (w i)) (U i) (V i)) :
    Lead2 k (wmat (l.map w).flatten) (l.map U).sum (l.map V).sum := by
  induction l with
  | nil => simpa using lead2_one k
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, List.sum_cons]
    rw [wmat_append]
    exact lead2_mul hk (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem axisA_flatten {ι : Type*} (l : List ι) (w : ι → List (Fin 3))
    (h : ∀ i ∈ l, axisA (wmat (w i))) : axisA (wmat (l.map w).flatten) := by
  induction l with
  | nil => simp [axisA]
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons]
    exact axisA_append (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

end

end SurfaceCore
