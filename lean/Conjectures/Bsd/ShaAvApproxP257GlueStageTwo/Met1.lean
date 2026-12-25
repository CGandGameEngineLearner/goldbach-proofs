import Mathlib
import Conjectures.Bsd.ShaAvCoarseShiftLaw.M03bMetricDistortion
import Conjectures.Bsd.ClosureShaAvApproxBaseV1.M01PadAndBase

/-!
Canonical metric API, group-operation chord lemmas, inertia on residue disks and
Galois transport of chords and weights, for the platform abelian-variety type
`Conjectures.Bsd.ShaAvCoarseV1.SAV.AV` (whose `slack`, `weight` and `laws` are the
platform `Classical.epsilon` choices).

Port of OAI `ShaAV/Metric/{API,Group,Inertia,Transport}`.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open PVX AVX

/-! ## Galois action helpers -/

theorem v_wact (w : World) (g : AutC) (z : ℂ) : (wact w g).v z = w.v (g z) := by
  cases w <;> rfl

theorem Rat.act {X : PV} {F : Amb} {g : AutC} {x : X.pts} (hx : X.Rat F x) (hg : Fixes g F) :
    X.act g x = x :=
  act_eq (funext fun i => (hg _ (hx i)).symm)

theorem Rat.mono {X : PV} {F K : Amb} {x : X.pts} (hx : X.Rat F x) (hFK : F ≤ K) :
    X.Rat K x :=
  fun i => hFK (hx i)

section AVGal

variable {X : AV} {F : Amb} {x y : X.pts}

theorem St.act_add {g : AutC} (hg : X.Stable g) (x y : X.pts) :
    X.toPV.act g (x + y) = X.toPV.act g x + X.toPV.act g y := hg.act_add x y

theorem St.act_zero {g : AutC} (hg : X.Stable g) : X.toPV.act g 0 = 0 := add_left_cancel (show X.toPV.act g 0 + X.toPV.act g 0 = X.toPV.act g 0 + 0 by
    rw [← hg.act_add, add_zero, add_zero])

theorem St.act_neg {g : AutC} (hg : X.Stable g) (x : X.pts) :
    X.toPV.act g (-x) = -X.toPV.act g x :=
  eq_neg_of_add_eq_zero_left (by rw [← hg.act_add, neg_add_cancel, St.act_zero hg])

theorem St.act_sub {g : AutC} (hg : X.Stable g) (x y : X.pts) :
    X.toPV.act g (x - y) = X.toPV.act g x - X.toPV.act g y := by
  rw [sub_eq_add_neg, hg.act_add, St.act_neg hg, ← sub_eq_add_neg]

theorem St.act_nsmul {g : AutC} (hg : X.Stable g) (n : ℕ) (x : X.pts) :
    X.toPV.act g (n • x) = n • X.toPV.act g x := by
  induction n with
  | zero => simpa using St.act_zero hg
  | succ n ih => rw [succ_nsmul, succ_nsmul, hg.act_add, ih]

theorem Defined.rat_iff (h : X.Defined F) :
    X.Rat F x ↔ ∀ g, Fixes g F → X.toPV.act g x = x := by
  refine ⟨fun hx _ hg => Rat.act hx hg, fun hx i => Gal.mem_iff_fixed.mpr fun g hg => ?_⟩
  rw [← (h hg).coord_act, hx g hg]

theorem Defined.rat_zero (h : X.Defined F) : X.Rat F 0 :=
  (Defined.rat_iff h).mpr fun _ hg => St.act_zero (h hg)

theorem Defined.rat_add (h : X.Defined F) (hx : X.Rat F x) (hy : X.Rat F y) :
    X.Rat F (x + y) :=
  (Defined.rat_iff h).mpr fun _ hg => by
    rw [St.act_add (h hg), Rat.act hx hg, Rat.act hy hg]

theorem Defined.rat_neg (h : X.Defined F) (hx : X.Rat F x) : X.Rat F (-x) :=
  (Defined.rat_iff h).mpr fun _ hg => by rw [St.act_neg (h hg), Rat.act hx hg]

theorem Defined.rat_sub (h : X.Defined F) (hx : X.Rat F x) (hy : X.Rat F y) :
    X.Rat F (x - y) :=
  (Defined.rat_iff h).mpr fun _ hg => by
    rw [St.act_sub (h hg), Rat.act hx hg, Rat.act hy hg]

theorem Defined.rat_nsmul (h : X.Defined F) (n : ℕ) (hx : X.Rat F x) :
    X.Rat F (n • x) :=
  (Defined.rat_iff h).mpr fun _ hg => by rw [St.act_nsmul (h hg), Rat.act hx hg]

theorem Stable.normer_act [X.Standard] {g : AutC} (hg : X.Stable g) (n : ℤ) (x : X.pts) :
    X.normer n (X.toPV.act g x) = g (X.normer n x) :=
  (law_spec X).normer_act g hg n x

theorem Defined.normer_mem [X.Standard] (h : X.Defined F) (n : ℤ) (hx : X.Rat F x) :
    X.normer n x ∈ F :=
  Gal.mem_iff_fixed.mpr fun _ hg => by rw [← Stable.normer_act (h hg), Rat.act hx hg]

theorem Defined.para_mem [X.Standard] (h : X.Defined F) (hx : X.Rat F x) (hy : X.Rat F y) :
    X.para x y ∈ F :=
  Gal.mem_iff_fixed.mpr fun _ hg => by
    rw [← para_act X (h hg), Rat.act hx hg, Rat.act hy hg]

end AVGal

/-! ## Metric API (OAI `Metric/API`) -/

section API

variable [MetricKit] (X : AV) [X.Standard] [X.Algebraic]

theorem weight_laws (w : World) : X.MetricLaws w (X.slack.toFun w) (X.weight w) :=
  Classical.epsilon_spec (Classical.epsilon_spec (MetricKit.exists_laws X) w)

theorem weight_pos (w : World) (x : X.pts) : 0 < X.weight w x :=
  (weight_laws X w).pos x

theorem weight_zero (w : World) : X.weight w 0 = 1 :=
  (weight_laws X w).zero

theorem weight_upper (w : World) (x : X.pts) :
    X.weight w x * X.toPV.size w x ≤ X.slack.toFun w :=
  (weight_laws X w).upper x

theorem weight_lower (w : World) (x : X.pts) :
    (X.slack.toFun w)⁻¹ ≤ X.weight w x * X.toPV.size w x :=
  (weight_laws X w).lower x

theorem weight_const (w : World) [Ultra w.v] {x y : X.pts}
    (h : X.toPV.chord w x y < (X.slack.toFun w)⁻¹) :
    X.weight w x * X.toPV.size w x = X.weight w y * X.toPV.size w y :=
  (weight_laws X w).const x y h

theorem weight_normer (w : World) (n : ℤ) (x : X.pts) :
    w.v (X.normer n x) * X.weight w x ^ (n.natAbs ^ 2) = X.weight w (n • x) :=
  (weight_laws X w).normer n x

theorem weight_para (w : World) (x y : X.pts) :
    w.v (X.para x y) * X.weight w x ^ 2 * X.weight w y ^ 2 =
      X.weight w (x + y) * X.weight w (x - y) :=
  (weight_laws X w).para x y

theorem weight_normer_nat (w : World) (n : ℕ) (x : X.pts) :
    w.v (X.normer n x) * X.weight w x ^ (n ^ 2) = X.weight w (n • x) := by
  have h := weight_normer X w n x
  rw [Int.natAbs_natCast, natCast_zsmul] at h
  exact h

theorem weight_le (w : World) (x : X.pts) : X.weight w x ≤ X.slack.toFun w :=
  (le_mul_of_one_le_right (weight_pos X w x).le (one_le_size X.toPV w x)).trans
    (weight_upper X w x)

theorem weight_eq {w : World} (hs : X.slack.toFun w = 1) (x : X.pts) :
    X.weight w x = (X.toPV.size w x)⁻¹ := by
  have h1 := weight_upper X w x
  have h2 := weight_lower X w x
  rw [hs] at h1 h2
  rw [inv_one] at h2
  exact eq_inv_of_mul_eq_one_left (le_antisymm h1 h2)

theorem dup_coeff_le (w : World) (i d) : w.v ((X.dup i).coeff d) ≤ X.slack.toFun w :=
  (weight_laws X w).dup i d

theorem addPoly_coeff_le (w : World) (i j d) :
    w.v ((X.addPoly i j).coeff d) ≤ X.slack.toFun w :=
  (weight_laws X w).addPoly i j d

theorem chord_add_le (w : World) (x y x' y' : X.pts) :
    X.toPV.chord w (x + y) (x' + y') ≤
      X.slack.toFun w * max (X.toPV.chord w x x') (X.toPV.chord w y y') :=
  (weight_laws X w).add x y x' y'

end API

/-! ## Group operations and chordal distance (OAI `Metric/Group`) -/

section Group

variable [MetricKit] (X : AV) [X.Standard] [X.Algebraic] (w : World)

theorem chord_add_right_le (x y z : X.pts) :
    X.toPV.chord w (x + z) (y + z) ≤ X.slack.toFun w * X.toPV.chord w x y := by
  simpa [max_eq_left (chord_nonneg X.toPV w x y)] using chord_add_le X w x z y z

theorem chord_add_left_le (x y z : X.pts) :
    X.toPV.chord w (x + y) (x + z) ≤ X.slack.toFun w * X.toPV.chord w y z := by
  rw [add_comm x, add_comm x]
  exact chord_add_right_le X w y z x

theorem gap_le_chord (x y : X.pts) : gap X w x y ≤ X.slack.toFun w * X.toPV.chord w x y :=
  gap_le X w (chord_add_right_le X w x y)

theorem chord_of_sub_eq {x y z t : X.pts} (h : x - y = z - t) :
    X.toPV.chord w x y ≤ X.slack.toFun w * X.toPV.chord w z t :=
  (chord_le_gap X w x y).trans ((gap_eq X w h).le.trans (gap_le_chord X w z t))

theorem chord_neg_le (x y : X.pts) :
    X.toPV.chord w (-x) (-y) ≤ X.slack.toFun w * X.toPV.chord w x y := by
  rw [chord_comm X.toPV w x y]
  exact chord_of_sub_eq X w (by abel)

theorem chord_sub_zero_le (x y : X.pts) :
    X.toPV.chord w (x - y) 0 ≤ X.slack.toFun w * X.toPV.chord w x y :=
  chord_of_sub_eq X w (sub_zero _)

theorem chord_le_sub_zero (x y : X.pts) :
    X.toPV.chord w x y ≤ X.slack.toFun w * X.toPV.chord w (x - y) 0 :=
  chord_of_sub_eq X w (sub_zero _).symm

theorem chord_nsmul_le [Ultra w.v] (n : ℕ) (x y : X.pts) :
    X.toPV.chord w (n • x) (n • y) ≤ X.slack.toFun w * X.toPV.chord w x y :=
  (chord_le_gap X w _ _).trans ((gap_nsmul X w n x y).trans (gap_le_chord X w x y))

theorem chord_zsmul_le [Ultra w.v] (n : ℤ) (x y : X.pts) :
    X.toPV.chord w (n • x) (n • y) ≤ X.slack.toFun w * X.toPV.chord w x y :=
  (chord_le_gap X w _ _).trans ((gap_zsmul X w n x y).trans (gap_le_chord X w x y))

section Good

variable {w} (hs : X.slack.toFun w = 1)
include hs

theorem gap_eq_chord (x y : X.pts) : gap X w x y = X.toPV.chord w x y := by
  refine le_antisymm ?_ (chord_le_gap X w x y)
  simpa [hs] using gap_le_chord X w x y

theorem chord_add_right (x y z : X.pts) :
    X.toPV.chord w (x + z) (y + z) = X.toPV.chord w x y := by
  rw [← gap_eq_chord X hs, ← gap_eq_chord X hs, gap_add_right]

theorem chord_add_left (x y z : X.pts) :
    X.toPV.chord w (x + y) (x + z) = X.toPV.chord w y z := by
  rw [add_comm x, add_comm x]
  exact chord_add_right X hs y z x

theorem chord_sub_zero (x y : X.pts) : X.toPV.chord w (x - y) 0 = X.toPV.chord w x y := by
  rw [← gap_eq_chord X hs, ← gap_eq_chord X hs, gap_sub_zero]

theorem chord_neg (x y : X.pts) : X.toPV.chord w (-x) (-y) = X.toPV.chord w x y := by
  rw [← gap_eq_chord X hs, ← gap_eq_chord X hs, gap_neg]

variable [Ultra w.v] {n : ℕ} (hn : w.v n = 1) {x y : X.pts}
include hn

theorem chord_nsmul_zero (hx : X.toPV.chord w x 0 < 1) :
    X.toPV.chord w (n • x) 0 = X.toPV.chord w x 0 :=
  (weight_laws X w).nsmul hs n hn x hx

theorem chord_nsmul (hx : X.toPV.chord w x y < 1) :
    X.toPV.chord w (n • x) (n • y) = X.toPV.chord w x y := by
  rw [← chord_sub_zero X hs, ← smul_sub,
    chord_nsmul_zero X hs hn (by rwa [chord_sub_zero X hs]), chord_sub_zero X hs]

theorem eq_of_nsmul_eq (h : n • x = n • y) (hx : X.toPV.chord w x y < 1) : x = y :=
  (chord_eq_zero X.toPV w).mp (by rw [← chord_nsmul X hs hn hx, h, chord_self])

/-- Prime-to-residue-characteristic torsion is separated. -/
theorem torsion_sep (hne : x ≠ y) (h : n • x = n • y) : X.toPV.chord w x y = 1 := by
  refine le_antisymm ?_ (not_lt.mp fun hx => hne (eq_of_nsmul_eq X hs hn h hx))
  have := chord_le X.toPV w x y
  rwa [W.loss_ultra] at this

theorem exists_nsmul_eq_of_chord (h : X.toPV.chord w x (n • y) < 1) :
    ∃ z, n • z = x ∧ X.toPV.chord w z y = X.toPV.chord w x (n • y) := by
  rw [← chord_sub_zero X hs] at h
  obtain ⟨u, hu, he⟩ := (weight_laws X w).surj hs n hn _ h
  refine ⟨u + y, by rw [smul_add, he, sub_add_cancel], ?_⟩
  rw [← chord_sub_zero X hs, add_sub_cancel_right,
    ← chord_nsmul_zero X hs hn hu, he, chord_sub_zero X hs]

theorem exists_nsmul_eq_near_zero (h : X.toPV.chord w x 0 < 1) :
    ∃ y, n • y = x ∧ X.toPV.chord w y 0 = X.toPV.chord w x 0 := by
  have h' : X.toPV.chord w x (n • (0 : X.pts)) < 1 := by rwa [smul_zero]
  obtain ⟨z, hz, he⟩ := exists_nsmul_eq_of_chord X hs hn h'
  exact ⟨z, hz, by rw [he, smul_zero]⟩

theorem exists_torsion_near (h : X.toPV.chord w (n • x) 0 < 1) :
    ∃ t, n • t = 0 ∧ X.toPV.chord w x t = X.toPV.chord w (n • x) 0 := by
  rw [chord_comm] at h
  obtain ⟨t, ht, hxt⟩ := exists_nsmul_eq_of_chord X hs hn h
  exact ⟨t, ht, by rw [chord_comm, hxt, chord_comm]⟩

end Good

end Group

/-! ## Inertia preserves residue disks (OAI `Metric/Inertia`) -/

theorem Rat.chord_inertia [ShaAvApproxBaseV1.Pads] {X : PV} {p : Nat.Primes} {e : Pad p}
    {x : X.pts} {g : AutC}
    (hx : X.Rat (ShaAvApproxBaseV1.padAlg e) x) (hg : X.Stable g)
    (hi : g ∈ ShaAvApproxBaseV1.inertia e) :
    X.chord (.fin e) (X.act g x) x < 1 := by
  obtain ⟨i, hp⟩ := exists_peak X (.fin e) x
  have hn : X.coord (X.act g x) i ≠ 0 := by
    rw [hg.coord_act]
    exact (map_ne_zero g).mpr (peak_ne hp)
  apply (chord_le_aff X (.fin e) hn x).trans_lt
  rw [W.loss_ultra, one_mul]
  apply W.sup_lt _ one_pos
  intro j
  rw [Pi.sub_apply, show aff X (X.act g x) i j = g (aff X x i j) by
    simp only [aff, hg.coord_act, map_div₀]]
  exact ShaAvApproxBaseV1.Pads.residue hi (div_mem (hx j) (hx i)) (peak_aff_le hp j)

/-! ## Invariances of metrics (OAI `Metric/Transport`) -/

section TransportPV

variable {g : AutC} {K : Amb} {w w' : World} {X : PV}

theorem Stable.size_act (hg : X.Stable g) (w : World) (x : X.pts) :
    X.size w (X.act g x) = X.size (wact w g) x :=
  W.sup_congr _ _ fun i => by rw [hg.coord_act, v_wact]

theorem Stable.chord_act (hg : X.Stable g) (w : World) (x y : X.pts) :
    X.chord w (X.act g x) (X.act g y) = X.chord (wact w g) x y := by
  unfold PV.chord
  rw [Stable.size_act hg, Stable.size_act hg]
  congr 1
  apply W.sup_congr
  intro p
  simp only [hg.coord_act, v_wact, map_sub, map_mul]

theorem Stable.peak_act (hg : X.Stable g) (w : World) (x : X.pts) (i : X.ι) :
    X.Peak w (X.act g x) i ↔ X.Peak (wact w g) x i := by
  simp only [PV.Peak, Stable.size_act hg, hg.coord_act, v_wact]

variable {x y : X.pts}

theorem Rat.size_eq (hx : X.Rat K x) (h : ∀ z ∈ K, w.v z = w'.v z) :
    X.size w x = X.size w' x :=
  W.sup_congr _ _ fun i => h _ (hx i)

theorem Rat.chord_eq (hx : X.Rat K x) (hy : X.Rat K y) (h : ∀ z ∈ K, w.v z = w'.v z) :
    X.chord w x y = X.chord w' x y := by
  unfold PV.chord
  rw [Rat.size_eq hx h, Rat.size_eq hy h]
  congr 1
  exact W.sup_congr _ _ fun _ => h _ (K.sub_mem (K.mul_mem (hx _) (hy _))
    (K.mul_mem (hx _) (hy _)))

end TransportPV

section TransportAV

variable {g : AutC} {K : Amb} {w w' : World}

theorem Stable.gap_act {X : AV} (hg : X.Stable g) (w : World) (x y : X.pts) :
    gap X w (X.toPV.act g x) (X.toPV.act g y) = gap X (wact w g) x y := by
  unfold gap
  rw [← (stable_surjective hg.toStable).iSup_comp]
  exact iSup_congr fun z => by
    rw [← St.act_add hg, ← St.act_add hg, Stable.chord_act hg.toStable]

variable [MetricKit] (X : AV) [X.Standard] [X.Algebraic]

theorem weight_le_of {x y : X.pts}
    (h : ∀ n : ℕ,
      w.v (X.normer n x) * X.toPV.size w (n • x) =
      w'.v (X.normer n y) * X.toPV.size w' (n • y)) :
    X.weight w x ≤ X.weight w' y := by
  by_contra! hlt
  have hy0 := weight_pos X w' y
  have hx0 := weight_pos X w x
  set r := X.weight w x / X.weight w' y with hr
  have hv : 1 < r := (one_lt_div hy0).mpr hlt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (X.slack.toFun w * X.slack.toFun w') hv
  have hn' := hn.trans_le (pow_le_pow_right₀ hv.le (Nat.le_self_pow (by decide : 2 ≠ 0) n))
  apply hn'.not_ge
  set A := w.v (X.normer n x) * X.toPV.size w (n • x) with hA
  have hA0 : 0 < A := mul_pos (w.v.pos (AVX.normer_ne_zero X _ _)) (size_pos X.toPV w _)
  have h1 : A * X.weight w x ^ (n ^ 2) ≤ X.slack.toFun w := by
    have := weight_upper X w (n • x)
    rw [← weight_normer_nat X w n x] at this
    calc A * X.weight w x ^ (n ^ 2)
        = w.v (X.normer n x) * X.weight w x ^ (n ^ 2) * X.toPV.size w (n • x) := by
          rw [hA]; ring
      _ ≤ _ := this
  have h2 : (X.slack.toFun w')⁻¹ ≤ A * X.weight w' y ^ (n ^ 2) := by
    have := weight_lower X w' (n • y)
    rw [← weight_normer_nat X w' n y] at this
    calc (X.slack.toFun w')⁻¹
        ≤ w'.v (X.normer n y) * X.weight w' y ^ (n ^ 2) * X.toPV.size w' (n • y) := this
      _ = A * X.weight w' y ^ (n ^ 2) := by rw [hA, h n]; ring
  have hxr : X.weight w x = r * X.weight w' y := by
    rw [hr]; field_simp
  set B := A * X.weight w' y ^ (n ^ 2) with hB
  have h1' : B * r ^ (n ^ 2) ≤ X.slack.toFun w := by
    calc B * r ^ (n ^ 2) = A * X.weight w x ^ (n ^ 2) := by rw [hB, hxr, mul_pow]; ring
      _ ≤ _ := h1
  have hR : 0 ≤ r ^ (n ^ 2) := by positivity
  have h3 : (X.slack.toFun w')⁻¹ * r ^ (n ^ 2) ≤ X.slack.toFun w :=
    (mul_le_mul_of_nonneg_right h2 hR).trans h1'
  have hs' : 0 < X.slack.toFun w' := Sl.pos _ w'
  have h4 := (inv_mul_le_iff₀ hs').mp h3
  linarith [mul_comm (X.slack.toFun w') (X.slack.toFun w)]

theorem weight_eq_of {x y : X.pts}
    (h : ∀ n : ℕ,
      w.v (X.normer n x) * X.toPV.size w (n • x) =
      w'.v (X.normer n y) * X.toPV.size w' (n • y)) :
    X.weight w x = X.weight w' y :=
  le_antisymm (weight_le_of X h) (weight_le_of X fun n => (h n).symm)

theorem weight_eq_of_v_eq (h : w.v = w'.v) (x : X.pts) :
    X.weight w x = X.weight w' x :=
  weight_eq_of X fun _ => by simp [PV.size, World.sup, h]

variable {X}

theorem Stable.weight_act (hg : X.Stable g) (w : World) (x : X.pts) :
    X.weight w (X.toPV.act g x) = X.weight (wact w g) x :=
  weight_eq_of X fun n => by
    rw [Stable.normer_act hg, ← St.act_nsmul hg, Stable.size_act hg.toStable, v_wact]

theorem Stable.weight_transport (hg : X.Stable g) (h : ∀ z, w.v (g z) = w'.v z) (x : X.pts) :
    X.weight w (X.toPV.act g x) = X.weight w' x := by
  rw [Stable.weight_act hg]
  exact weight_eq_of_v_eq X (by ext z; rw [v_wact, h]) x

variable {x : X.pts}

theorem Defined.weight_eq (hX : X.Defined K) (hx : X.Rat K x)
    (h : ∀ z ∈ K, w.v z = w'.v z) : X.weight w x = X.weight w' x :=
  weight_eq_of X fun n => by
    rw [h _ (Defined.normer_mem hX _ hx), Rat.size_eq (Defined.rat_nsmul hX n hx) h]

end TransportAV

end Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met
