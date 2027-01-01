import Mathlib
import Conjectures.EdgePublic.GeoCurvatureDefectTradeoff.Delaunay
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.LowGaussian
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.Perturb
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.EulerArea
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepTrace
import Conjectures.EdgePublic.GeoSmoothMellinStrainLowerBound.SteepUnfoldGeom

/-!
  Star-cycle and hexagonal lattice frame helper lemmas for radial-sweep unfolding (LB5).
  Uses GeoCD.net.star and GeoCD.VertexStar.single_cycle.
  Follows EDGE-Public D1/paper.md section LB5.
-/

noncomputable section
namespace GeoSmoothMellin

open GeoCD Real
open scoped BigOperators Classical Matrix
open GeoCD.VertexStar (D)

lemma mulZ_iter_injective (k : ℕ) (hk : k ≤ 6) : Function.Injective (mulZ^[k]) := by
  intro a b hab
  have hcomp := congrArg (mulZ^[6 - k]) hab
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    show 6 - k + k = 6 by omega, mulZ_six, mulZ_six] at hcomp
  exact hcomp

lemma mulZ_five_mulZ (u : ℤ × ℤ) : (mulZ^[5]) (mulZ u) = u := by
  have h := mulZ_six u
  rw [show (6 : ℕ) = 5 + 1 from rfl, Function.iterate_succ_apply] at h
  exact h

lemma mulZ_unit_iter_inj {u0 : ℤ × ℤ} (hu0 : u0 ∈ U6) {k1 k2 : ℕ}
    (hk1 : k1 < 6) (hk2 : k2 < 6) (h : (mulZ^[k1]) u0 = (mulZ^[k2]) u0) : k1 = k2 := by
  have h0 : ∀ m : ℕ, 0 < m → m < 6 → (mulZ^[m]) u0 ≠ u0 := fun m hm0 hm6 he => by
    have hl := congrArg latL he
    have hiter_L : ∀ j : ℕ, latL ((mulZ^[j]) u0) = ζ ^ j * latL u0 := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [Function.iterate_succ_apply', latL_mulZ, ih, pow_succ']; ring
    rw [hiter_L] at hl
    have hne0 : latL u0 ≠ 0 := by
      intro hz; have := (latL_norm_bounds u0).1
      rw [hz, norm_zero, mem_U6_iff_hexNorm_one.mp hu0] at this
      simp at this; linarith only [this, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
    have hζm : ζ ^ m = 1 := mul_right_cancel₀ hne0 (by rwa [one_mul])
    have hζ2 := GeoCD.ζ_sq
    have hζ3 : ζ ^ 3 = -1 := by rw [pow_succ, hζ2]; linear_combination hζ2
    have hζ4 : ζ ^ 4 = -ζ := by rw [pow_succ, hζ3]; ring
    have hζ5 : ζ ^ 5 = 1 - ζ := by rw [pow_succ, hζ4]; linear_combination -hζ2
    have him : 0 < ζ.im := by simp [GeoCD.ζ]
    interval_cases m
    · have := congrArg Complex.im hζm; simp at this; linarith only [this, him]
    · have := congrArg Complex.im hζm; rw [hζ2] at this; simp at this; linarith only [this, him]
    · rw [hζ3] at hζm; norm_num at hζm
    · have := congrArg Complex.im hζm; rw [hζ4] at this; simp at this; linarith only [this, him]
    · have := congrArg Complex.im hζm; rw [hζ5] at this; simp at this; linarith only [this, him]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · apply h0 (k2 - k1) (by omega) (by omega)
    apply mulZ_iter_injective k1 (by omega)
    rw [← Function.iterate_add_apply, show k1 + (k2 - k1) = k2 by omega, h]
  · apply h0 (k1 - k2) (by omega) (by omega)
    apply mulZ_iter_injective k2 (by omega)
    rw [← Function.iterate_add_apply, show k2 + (k1 - k2) = k1 by omega, h]

lemma star_cycle_of_deg6 {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x)
    (v : Fin n) (h6 : (Finset.univ.filter (edge x v)).card = 6) :
    ∃ w : ZMod 6 → Fin n,
      (∀ t, edge x v (w t)) ∧
      (∀ u, edge x v u → ∃ t, w t = u) ∧
      (∀ t, face x v (w t) (w (t + 1)) ∧ 0 < D (x v) (x (w t)) (x (w (t + 1)))) ∧
      Function.Injective w := by
  let S := Finset.univ.filter (edge x v)
  have hcard : S.card = 6 := h6
  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by rw [hcard]; decide : 0 < S.card)
  have hs : ∀ j : ↥S, ∃ k : ↥S, GeoCD.VertexStar.turn x v j k := fun j => by
    have he : edge x v j := (Finset.mem_filter.mp j.2).2
    obtain ⟨k, hf, hp⟩ := (he.opposite hx hQ).1
    exact ⟨⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.swap.edge hx hQ h4⟩⟩, hf, hp⟩
  choose f hf using hs
  have hfinj : Function.Injective f := fun a b h =>
    Subtype.ext (GeoCD.VertexStar.pred_unique hx hQ h4 (hf a) (by rw [h]; exact hf b))
  let σ : Equiv.Perm ↥S := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hturn : ∀ a : ↥S, GeoCD.VertexStar.turn x v a (σ a) := hf
  have h1 : ∀ a : ↥S, a ≠ σ a := fun a h => (hturn a).1.2.2.1 (congrArg Subtype.val h)
  have h2 : ∀ a : ↥S, a ≠ σ (σ a) := fun a h => by
    have ht := (hturn (σ a)).2
    rw [← h, GeoCD.VertexStar.flip] at ht
    exact (neg_neg_of_pos (hturn a).2).asymm ht
  have h3 : ∀ a : ↥S, a ≠ σ (σ (σ a)) := fun a h =>
    GeoCD.VertexStar.no_triangle hx hQ h4 h6 (hturn a) (hturn (σ a))
      (by have hlast := hturn (σ (σ a)); rw [← h] at hlast; exact hlast)
  have hc : Fintype.card ↥S = 6 := by rw [Fintype.card_coe]; exact h6
  have hcyc : σ.IsCycleOn (↑(Finset.univ : Finset ↥S) : Set ↥S) :=
    GeoCD.VertexStar.single_cycle σ hc h1 h2 h3
  have hreach : ∀ a b : ↥S, ∃ m : ℕ, (σ^[m]) a = b := fun a b => by
    obtain ⟨m, -, hm⟩ := hcyc.exists_pow_eq (Finset.mem_univ a) (Finset.mem_univ b)
    refine ⟨m, ?_⟩
    simpa [Equiv.Perm.coe_pow] using hm
  have hσ6 : ∀ a : ↥S, (σ^[6]) a = a := fun a => by
    have hnodup : Function.Injective (fun k : Fin 6 => (σ^[k.val]) a) := by
      intro p q hpq
      by_contra hne
      have hlt : ∃ m : ℕ, 0 < m ∧ m < 6 ∧ (σ^[m]) a = a := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · refine ⟨q.val - p.val, by omega, by omega, ?_⟩
          apply σ.injective.iterate p.val
          rw [← Function.iterate_add_apply, show p.val + (q.val - p.val) = q.val by omega]
          exact hpq.symm
        · refine ⟨p.val - q.val, by omega, by omega, ?_⟩
          apply σ.injective.iterate q.val
          rw [← Function.iterate_add_apply, show q.val + (p.val - q.val) = p.val by omega]
          exact hpq
      obtain ⟨m, hm0, hm6, hma⟩ := hlt
      have himg : (Finset.univ : Finset ↥S) ⊆ (Finset.range m).image (fun k => (σ^[k]) a) := by
        intro b _
        obtain ⟨j, hj⟩ := hreach a b
        have hjmod : (σ^[j]) a = (σ^[j % m]) a := by
          have hd : j = j % m + m * (j / m) := (Nat.mod_add_div j m).symm
          conv_lhs => rw [hd]
          generalize j / m = qn
          induction qn with
          | zero => simp
          | succ qn ih =>
            rw [show m * (qn + 1) = m * qn + m by ring, ← add_assoc, Function.iterate_add_apply, hma, ih]
        exact Finset.mem_image.mpr ⟨j % m, Finset.mem_range.mpr (Nat.mod_lt _ hm0), hjmod.symm.trans hj⟩
      have hcl := Finset.card_le_card himg
      rw [Finset.card_univ, hc] at hcl
      have hcr := Finset.card_image_le (s := Finset.range m) (f := fun k => (σ^[k]) a)
      rw [Finset.card_range] at hcr; omega
    have hsurj6 : Function.Surjective (fun k : Fin 6 => (σ^[k.val]) a) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hnodup, by rw [Fintype.card_fin, hc]⟩).2
    obtain ⟨k, hk⟩ := hsurj6 ((σ^[6]) a)
    have hk0 : k.val = 0 := by
      by_contra hne0
      have hsub : (σ^[6 - k.val]) a = a := by
        apply σ.injective.iterate k.val
        rw [← Function.iterate_add_apply, show k.val + (6 - k.val) = 6 by omega]
        exact hk.symm
      have heq := hnodup (a₁ := ⟨6 - k.val, by omega⟩) (a₂ := ⟨0, by decide⟩) (by simpa using hsub)
      have : 6 - k.val = 0 := congrArg Fin.val heq
      omega
    rw [← hk]; change (σ^[k.val]) a = a; rw [hk0]; rfl
  let w : ZMod 6 → Fin n := fun t => ((σ^[t.val]) ⟨u0, hu0⟩).1
  have hw_step : ∀ t : ZMod 6, (σ^[(t + 1 : ZMod 6).val]) ⟨u0, hu0⟩ = σ ((σ^[t.val]) ⟨u0, hu0⟩) := fun t => by
    have ht := t.val_lt
    by_cases h5 : t.val = 5
    · have hval0 : (t + 1).val = 0 := by
        rw [ZMod.val_add, h5, show (1 : ZMod 6).val = 1 by decide]
      rw [hval0, show (σ^[0]) ⟨u0, hu0⟩ = ⟨u0, hu0⟩ from rfl,
        ← Function.iterate_succ_apply' σ t.val ⟨u0, hu0⟩,
        show t.val.succ = 6 by omega, hσ6]
    · have hval1 : (t + 1).val = t.val + 1 := by
        rw [ZMod.val_add, show (1 : ZMod 6).val = 1 by decide, Nat.mod_eq_of_lt (by omega)]
      rw [hval1, Function.iterate_succ_apply' σ t.val ⟨u0, hu0⟩]
  have hmod6_iter : ∀ k : ℕ, (σ^[k % 6]) ⟨u0, hu0⟩ = (σ^[k]) ⟨u0, hu0⟩ := fun k => by
    have hd : k = k % 6 + 6 * (k / 6) := (Nat.mod_add_div k 6).symm
    conv_rhs => rw [hd]
    generalize k / 6 = qn
    induction qn with
    | zero => simp
    | succ qn ih =>
      rw [show 6 * (qn + 1) = 6 * qn + 6 by ring, ← add_assoc, Function.iterate_add_apply, hσ6, ih]
  have hsurj_sub : Function.Surjective (fun t : ZMod 6 => (σ^[t.val]) ⟨u0, hu0⟩) := by
    intro b
    obtain ⟨k, hk⟩ := hreach ⟨u0, hu0⟩ b
    refine ⟨(k : ZMod 6), ?_⟩
    dsimp only; rw [ZMod.val_natCast, hmod6_iter, hk]
  have hbij_sub : Function.Bijective (fun t : ZMod 6 => (σ^[t.val]) ⟨u0, hu0⟩) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj_sub, by rw [ZMod.card, hc]⟩
  refine ⟨w, fun t => (Finset.mem_filter.mp ((σ^[t.val]) ⟨u0, hu0⟩).2).2, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨t, ht⟩ := hsurj_sub ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  · intro t
    have ht := hturn ((σ^[t.val]) ⟨u0, hu0⟩)
    rw [← hw_step t] at ht
    exact ht
  · intro t1 t2 ht
    exact hbij_sub.1 (Subtype.ext ht)

lemma star_Z_of_deg6 {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x)
    (v : Fin n) (h6 : (Finset.univ.filter (edge x v)).card = 6) :
    ∃ r : Fin n → ℤ × ℤ,
      (∀ j, edge x v j → r j ∈ U6) ∧
      (∀ j k, face x v j k → 0 < D (x v) (x j) (x k) → r k = mulZ (r j)) := by
  obtain ⟨rc, hrc6, hrc_rot⟩ := GeoCD.net.star hx hQ h4 v h6
  have hζ2 : ζ ^ 2 = ζ - 1 := GeoCD.ζ_sq
  have hζ3 : ζ ^ 3 = -1 := by rw [pow_succ, hζ2]; linear_combination hζ2
  have hζ4 : ζ ^ 4 = -ζ := by rw [pow_succ, hζ3]; ring
  have hζ5 : ζ ^ 5 = 1 - ζ := by rw [pow_succ, hζ4]; linear_combination -hζ2
  have hl : ∀ p : ℤ × ℤ, latL p = (p.1 : ℂ) + (p.2 : ℂ) * ζ := fun p => by
    apply Complex.ext
    · simp [latL, GeoCD.ζ, b, Complex.add_re, Complex.mul_re]
    · simp [latL, GeoCD.ζ, b, Complex.add_im, Complex.mul_im]
  have h6root : ∀ z : ℂ, z ^ 6 = 1 → ∃ u ∈ U6, latL u = z := fun z hz => by
    have hfac : (z - 1) * (z - ζ) * (z - ζ ^ 2) * (z - ζ ^ 3) * (z - ζ ^ 4) * (z - ζ ^ 5) = 0 := by
      have hp1 : (z - 1) * (z + 1) = z ^ 2 - 1 := by ring
      have hp2 : (z - ζ) * (z - ζ ^ 5) = z ^ 2 - z + 1 := by rw [hζ5]; linear_combination -hζ2
      have hp3 : (z - ζ ^ 2) * (z - ζ ^ 4) = z ^ 2 + z + 1 := by
        rw [hζ2, hζ4]; linear_combination -hζ2
      calc (z - 1) * (z - ζ) * (z - ζ ^ 2) * (z - ζ ^ 3) * (z - ζ ^ 4) * (z - ζ ^ 5)
          = ((z - 1) * (z - ζ ^ 3)) * ((z - ζ) * (z - ζ ^ 5)) * ((z - ζ ^ 2) * (z - ζ ^ 4)) := by ring
        _ = (z ^ 2 - 1) * (z ^ 2 - z + 1) * (z ^ 2 + z + 1) := by rw [hζ3, sub_neg_eq_add, hp1, hp2, hp3]
        _ = z ^ 6 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hz
    rcases mul_eq_zero.mp hfac with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · rcases mul_eq_zero.mp h with h | h
          · rcases mul_eq_zero.mp h with h | h
            · exact ⟨(1, 0), by simp [U6], by rw [hl]; push_cast; linear_combination -h⟩
            · exact ⟨(0, 1), by simp [U6], by rw [hl]; push_cast; linear_combination -h⟩
          · exact ⟨(-1, 1), by simp [U6], by rw [hl]; push_cast; linear_combination -h - hζ2⟩
        · exact ⟨(-1, 0), by simp [U6], by rw [hl]; push_cast; linear_combination -h - hζ3⟩
      · exact ⟨(0, -1), by simp [U6], by rw [hl]; push_cast; linear_combination -h - hζ4⟩
    · exact ⟨(1, -1), by simp [U6], by rw [hl]; push_cast; linear_combination -h - hζ5⟩
  let rz : Fin n → ℤ × ℤ := fun j =>
    if h : edge x v j then Classical.choose (h6root (rc j) (hrc6 j h)) else (0, 0)
  have hrz_mem : ∀ j, edge x v j → rz j ∈ U6 := fun j hj => by
    dsimp only [rz]; rw [dite_eq_left hj]; exact (Classical.choose_spec (h6root (rc j) (hrc6 j hj))).1
  have hrz_eq : ∀ j, edge x v j → latL (rz j) = rc j := fun j hj => by
    dsimp only [rz]; rw [dite_eq_left hj]; exact (Classical.choose_spec (h6root (rc j) (hrc6 j hj))).2
  refine ⟨rz, hrz_mem, fun j k hf hp => ?_⟩
  have hj : edge x v j := hf.edge hx hQ h4
  have hk : edge x v k := hf.swap.edge hx hQ h4
  apply latL_injective
  rw [hrz_eq k hk, latL_mulZ, hrz_eq j hj]
  exact hrc_rot j k hf hp

lemma star_align_of_deg6 {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x)
    (v u0 : Fin n) (h6 : (Finset.univ.filter (edge x v)).card = 6)
    (heu0 : edge x v u0) {d0 : ℤ × ℤ} (hd0 : d0 ∈ U6) :
    ∃ r : Fin n → ℤ × ℤ, r u0 = d0 ∧
      (∀ j, edge x v j → r j ∈ U6) ∧
      (∀ j k, face x v j k → 0 < D (x v) (x j) (x k) → r k = mulZ (r j)) := by
  obtain ⟨r0, hm0, hrot0⟩ := star_Z_of_deg6 hx hQ h4 v h6
  obtain ⟨k, _, hk⟩ := mulZ_eq_of_unit (hm0 u0 heu0) hd0
  refine ⟨fun j => (mulZ^[k]) (r0 j), hk.symm, fun j hj => ?_, fun j1 j2 hf hp => ?_⟩
  · rw [mem_U6_iff_hexNorm_one, hexNorm_iterate_mulZ]
    exact mem_U6_iff_hexNorm_one.mp (hm0 j hj)
  · dsimp only
    rw [hrot0 j1 j2 hf hp, ← Function.iterate_succ_apply, Function.iterate_succ_apply']

lemma face_compat_Z {n : ℕ} {x : Fin n → X}
    {a b c : Fin n} {ua ub : ℤ × ℤ} {ra rb : Fin n → ℤ × ℤ}
    (hf : face x a b c) (hp : 0 < D (x a) (x b) (x c))
    (hrota : ∀ j k, face x a j k → 0 < D (x a) (x j) (x k) → ra k = mulZ (ra j))
    (hrotb : ∀ j k, face x b j k → 0 < D (x b) (x j) (x k) → rb k = mulZ (rb j))
    (hstep : ub = ua + ra b) (hrev : rb a = -ra b) :
    ua + ra c = ub + rb c := by
  have h1 : ra c = mulZ (ra b) := hrota b c hf hp
  have hpb : 0 < D (x b) (x c) (x a) := by rw [← GeoCD.VertexStar.cyclic]; exact hp
  have h2 : rb a = mulZ (rb c) := hrotb c a hf.cycle hpb
  have h3 : mulZ (rb c) = -ra b := h2.symm.trans hrev
  have h4 : rb c = mulZ (ra b) - ra b := by
    rw [← mulZ_five_mulZ (rb c), h3]
    apply Prod.ext
    · simp [Function.iterate_succ_apply, mulZ]; ring
    · simp [Function.iterate_succ_apply, mulZ]
  rw [h1, hstep, h4]; ext; all_goals simp

private lemma hexNorm_max (a b : ℤ) : hexNorm (a, b) = max a.natAbs (max b.natAbs (a + b).natAbs) := by
  unfold hexNorm; omega

private lemma hex_common_pred_10 {a b : ℤ} {k : ℕ}
    (hp : hexNorm (a, b) = k + 1) (hpu : hexNorm (a + 1, b) = k + 1) :
    ∃ q : ℤ × ℤ, hexNorm q = k ∧ (a, b) - q ∈ U6 ∧ (a + 1, b) - q ∈ U6 := by
  have hm : ∀ (x y w : ℤ × ℤ), x.1 - y.1 = w.1 → x.2 - y.2 = w.2 → w ∈ U6 → x - y ∈ U6 :=
    fun x y w h1 h2 hw => by rwa [show x - y = w from Prod.ext h1 h2]
  have hp_le : -(k + 1 : ℤ) ≤ a ∧ a ≤ k + 1 ∧ -(k + 1 : ℤ) ≤ b ∧ b ≤ k + 1 ∧
      -(k + 1 : ℤ) ≤ a + b ∧ a + b ≤ k + 1 := by
    rw [hexNorm_max] at hp; omega
  have hpu_le : -(k + 1 : ℤ) ≤ a + 1 ∧ a + 1 ≤ k + 1 ∧ -(k + 1 : ℤ) ≤ b ∧ b ≤ k + 1 ∧
      -(k + 1 : ℤ) ≤ a + b + 1 ∧ a + b + 1 ≤ k + 1 := by
    rw [hexNorm_max] at hpu
    have he : a + 1 + b = a + b + 1 := by ring
    rw [he] at hpu; omega
  by_cases h1 : hexNorm (a, b + 1) = k
  · exact ⟨(a, b + 1), h1, hm _ _ (0, -1) (by dsimp; omega) (by dsimp; omega) (by simp [U6]),
      hm _ _ (1, -1) (by dsimp; omega) (by dsimp; omega) (by simp [U6])⟩
  · refine ⟨(a + 1, b - 1), ?_,
      hm _ _ (-1, 1) (by dsimp; omega) (by dsimp; omega) (by simp [U6]),
      hm _ _ (0, 1) (by dsimp; omega) (by dsimp; omega) (by simp [U6])⟩
    rw [hexNorm_max] at hp hpu h1 ⊢
    have hsum1 : a + 1 + (b - 1) = a + b := by ring
    have hsum2 : a + (b + 1) = a + b + 1 := by ring
    have hsum3 : a + 1 + b = a + b + 1 := by ring
    rw [hsum2] at h1; rw [hsum3] at hpu; rw [hsum1]
    omega

lemma hex_common_pred {p u : ℤ × ℤ} {k : ℕ}
    (hp : hexNorm p = k + 1) (hpu : hexNorm (p + u) = k + 1) (hu : u ∈ U6) :
    ∃ q : ℤ × ℤ, hexNorm q = k ∧ p - q ∈ U6 ∧ (p + u) - q ∈ U6 := by
  obtain ⟨r, _, hr⟩ := mulZ_eq_of_unit hu (by simp [U6] : ((1, 0) : ℤ × ℤ) ∈ U6)
  have hiter_add : ∀ m : ℕ, ∀ x y : ℤ × ℤ, (mulZ^[m]) (x + y) = (mulZ^[m]) x + (mulZ^[m]) y := fun m x y => by
    induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih, mulZ_add]
  have hiter_sub : ∀ m : ℕ, ∀ x y : ℤ × ℤ, (mulZ^[m]) (x - y) = (mulZ^[m]) x - (mulZ^[m]) y := fun m x y => by
    induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', ih, mulZ_sub]
  have hr6 : r ≤ 6 := by omega
  have hp' : hexNorm ((mulZ^[r]) p) = k + 1 := by rw [hexNorm_iterate_mulZ]; exact hp
  have hpu' : hexNorm ((mulZ^[r]) p + (1, 0)) = k + 1 := by
    have : (mulZ^[r]) p + (1, 0) = (mulZ^[r]) (p + u) := by rw [hiter_add, hr]
    rw [this, hexNorm_iterate_mulZ]; exact hpu
  rcases hpr : (mulZ^[r]) p with ⟨a, b⟩
  rw [hpr] at hp' hpu'
  have hpu'' : hexNorm (a + 1, b) = k + 1 := by simpa [Prod.mk_add_mk] using hpu'
  obtain ⟨q', hq', h1', h2'⟩ := hex_common_pred_10 hp' hpu''
  have hinv_id : ∀ x : ℤ × ℤ, (mulZ^[6 - r]) ((mulZ^[r]) x) = x := fun x => by
    rw [← Function.iterate_add_apply, show 6 - r + r = 6 by omega, mulZ_six]
  refine ⟨(mulZ^[6 - r]) q', by rw [hexNorm_iterate_mulZ]; exact hq', ?_, ?_⟩
  · have : p - (mulZ^[6 - r]) q' = (mulZ^[6 - r]) ((a, b) - q') := by rw [hiter_sub, ← hpr, hinv_id]
    rw [this, mem_U6_iff_hexNorm_one, hexNorm_iterate_mulZ, ← mem_U6_iff_hexNorm_one]; exact h1'
  · have : (p + u) - (mulZ^[6 - r]) q' = (mulZ^[6 - r]) ((a + 1, b) - q') := by
      have : (a + 1, b) = (mulZ^[r]) (p + u) := by rw [hiter_add, ← hr, hpr]; simp [Prod.mk_add_mk]
      rw [hiter_sub, this, hinv_id]
    rw [this, mem_U6_iff_hexNorm_one, hexNorm_iterate_mulZ, ← mem_U6_iff_hexNorm_one]; exact h2'

lemma tri_unit_orient {a c : ℤ × ℤ} (ha : a ∈ U6) (hc : c ∈ U6) (hsub : c - a ∈ U6) :
    c = mulZ a ∨ a = mulZ c := by
  have hdec : ∀ (x y : ℤ × ℤ),
      x = (1, 0) ∨ x = (0, 1) ∨ x = (-1, 1) ∨ x = (-1, 0) ∨ x = (0, -1) ∨ x = (1, -1) →
      y = (1, 0) ∨ y = (0, 1) ∨ y = (-1, 1) ∨ y = (-1, 0) ∨ y = (0, -1) ∨ y = (1, -1) →
      (y - x = (1, 0) ∨ y - x = (0, 1) ∨ y - x = (-1, 1) ∨ y - x = (-1, 0) ∨ y - x = (0, -1) ∨ y - x = (1, -1)) →
      y = mulZ x ∨ x = mulZ y := by
    intro x y hx hy hxy
    have hnorm : (y.1 - x.1) ^ 2 + (y.1 - x.1) * (y.2 - x.2) + (y.2 - x.2) ^ 2 = 1 := by
      rcases hxy with h | h | h | h | h | h <;>
        (have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; simp at h1 h2; rw [h1, h2]; norm_num)
    have hdot : 2 * x.1 * y.1 + x.1 * y.2 + x.2 * y.1 + 2 * x.2 * y.2 = 1 := by
      have hx1 : x.1 ^ 2 + x.1 * x.2 + x.2 ^ 2 = 1 := by
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hy1 : y.1 ^ 2 + y.1 * y.2 + y.2 ^ 2 = 1 := by
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      linarith only [hnorm, hx1, hy1]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (left; rfl) | (right; rfl) | (exfalso; norm_num at hdot)
  exact hdec a c (by simpa [U6] using ha) (by simpa [U6] using hc) (by simpa [U6] using hsub)

lemma pred_unit_orient {u0 u : ℤ × ℤ} (hu0 : u0 ∈ U6) (hu : u ∈ U6) (hsub : u0 - u ∈ U6) :
    u0 - u = mulZ u0 ∨ u0 = mulZ (u0 - u) := by
  have hdiff : u0 - (u0 - u) ∈ U6 := by rwa [sub_sub_cancel]
  exact (tri_unit_orient hsub hu0 hdiff).symm

lemma hex_nbr_of_star {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x)
    {a : Fin n} {ra : Fin n → ℤ × ℤ}
    (h6 : (Finset.univ.filter (edge x a)).card = 6)
    (hmem : ∀ j, edge x a j → ra j ∈ U6)
    (hrot : ∀ j k, face x a j k → 0 < D (x a) (x j) (x k) → ra k = mulZ (ra j))
    {u : ℤ × ℤ} (hu : u ∈ U6) :
    ∃ b, edge x a b ∧ ra b = u := by
  obtain ⟨w, hew, _, hfw, _⟩ := star_cycle_of_deg6 hx hQ h4 a h6
  have hstep_w : ∀ t : ZMod 6, ra (w (t + 1)) = mulZ (ra (w t)) := fun t =>
    hrot _ _ (hfw t).1 (hfw t).2
  have hiter_w : ∀ k : ℕ, ra (w k) = (mulZ^[k]) (ra (w 0)) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ZMod 6) = (k : ZMod 6) + 1 by push_cast; ring, hstep_w, ih,
        Function.iterate_succ_apply']
  obtain ⟨k, _, hk⟩ := mulZ_eq_of_unit (hmem (w 0) (hew 0)) hu
  exact ⟨w k, hew k, (hiter_w k).trans hk.symm⟩

lemma uniq_nbr_of_star {n : ℕ} {x : Fin n → X} {q Q : ℝ}
    (hx : net q Q n x) (hQ : Q < H n) (h4 : noFour x)
    {a b1 b2 : Fin n} {ra : Fin n → ℤ × ℤ}
    (h6 : (Finset.univ.filter (edge x a)).card = 6)
    (hmem : ∀ j, edge x a j → ra j ∈ U6)
    (hrot : ∀ j k, face x a j k → 0 < D (x a) (x j) (x k) → ra k = mulZ (ra j))
    (hb1 : edge x a b1) (hb2 : edge x a b2) (heq : ra b1 = ra b2) : b1 = b2 := by
  obtain ⟨w, hew, hsurj, hfw, _⟩ := star_cycle_of_deg6 hx hQ h4 a h6
  obtain ⟨t1, ht1⟩ := hsurj b1 hb1
  obtain ⟨t2, ht2⟩ := hsurj b2 hb2
  rw [← ht1, ← ht2] at heq ⊢
  have hstep_w : ∀ t : ZMod 6, ra (w (t + 1)) = mulZ (ra (w t)) := fun t =>
    hrot _ _ (hfw t).1 (hfw t).2
  have hiter_w : ∀ t : ZMod 6, ra (w t) = (mulZ^[t.val]) (ra (w 0)) := fun t => by
    have h : ∀ k : ℕ, ra (w k) = (mulZ^[k]) (ra (w 0)) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show ((k + 1 : ℕ) : ZMod 6) = (k : ZMod 6) + 1 by push_cast; ring, hstep_w, ih,
          Function.iterate_succ_apply']
    simpa using h t.val
  rw [hiter_w t1, hiter_w t2] at heq
  have ht_eq : t1.val = t2.val := mulZ_unit_iter_inj (hmem (w 0) (hew 0)) t1.val_lt t2.val_lt heq
  rw [ZMod.val_injective 6 ht_eq]

end GeoSmoothMellin
