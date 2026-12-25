import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvCoarseShiftLaw.M01WorldSlack
import Conjectures.Bsd.ShaAvCoarseShiftLaw.M02PvLine
import Conjectures.Bsd.ShaAvCoarseShiftLaw.M03aMetricChord
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Met1
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.SecN
import Conjectures.Bsd.ShaAvApproxP257GlueStageTwo.Tr1
import Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan.M04SecRam
import Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.M03TrapA

/-!
Middle layer of SAV.Trap.Theory port:
- Seed/Trap/{Transfer, Different, Segre, Sharp, Prepared}

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.TrapMod

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvApproxBaseV1
open Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvApproxP257GlueStageTwo
open Conjectures.Bsd.ShaAvApproxP257S3VolMajSpan
open Real

private lemma av_def_mono {X : AV} {F K : Amb} (h : X.Defined F) (hFK : F ≤ K) : X.Defined K :=
  fun _ hg => h (Tr.Fixes.mono hg hFK)

/-! ## Transfer under multiplication maps (Seed/Trap/Transfer) -/

section Transfer

variable (X : AV) (w : World) (K L : Amb) (φ : ℂ → ℂ)

/-- Approximate continuation compatible with multiplication and translation. -/
def Carries (δ : ℝ) : Prop :=
  letI := X.add
  ∀ x : X.pts, X.toPV.Rat L x → ∃ y : X.pts,
    w.sup (φ ∘ frame X.toPV w x - frame X.toPV w y) < δ ∧
    ∀ (m : ℕ) (b : X.pts), X.toPV.Rat K b →
      w.sup (φ ∘ frame X.toPV w (m • x + b) - frame X.toPV w (m • y + b)) < δ

variable {K L} {r δ : ℝ}

private def Close (r : ℝ) (x y : X.pts) : Prop :=
  w.sup (φ ∘ frame X.toPV w x - frame X.toPV w y) < r

private theorem carries [Ultra w.v] [MetricKit] [X.Standard] [X.Algebraic]
    (d : X.Defined K) (hL : K ≤ L) (fix : ∀ z ∈ K, φ z = z)
    (hr : 0 < r) (hδ : X.slack.toFun w * r ≤ δ)
    (add : letI := X.add; ∀ x y : X.pts, X.toPV.Rat L x → X.toPV.Rat L y → ∃ a b : X.pts,
      Close X w φ r x a ∧ Close X w φ r y b ∧ Close X w φ r (x + y) (a + b)) :
    Carries X w K L φ δ := by
  let _ := X.add
  let R := Close X w φ r
  have uniq {x a b : X.pts} (ha : R x a) (hb : R x b) : AVX.gap X w a b < δ := by
    have : X.toPV.chord w a b < r := by
      rw [← frame_dist]
      exact tri w (by rw [W.sup_sub_comm]; exact ha) hb
    exact (Met.gap_le_chord X w a b).trans_lt
      ((mul_lt_mul_of_pos_left this (Sl.pos X.slack w)).trans_le hδ)
  have total {x : X.pts} (hx : X.toPV.Rat L x) : ∃ y, R x y := by
    obtain ⟨a, _, ha, -⟩ := add x x hx hx
    exact ⟨a, ha⟩
  have le : r ≤ δ := (le_mul_of_one_le_left hr.le (Sl.one_le X.slack w)).trans hδ
  intro x hx
  obtain ⟨y, hy⟩ := total hx
  refine ⟨y, lt_of_lt_of_le hy le, fun m b hb => ?_⟩
  have rat (k : ℕ) : X.toPV.Rat L (k • x + b) :=
    Met.Defined.rat_add (av_def_mono d hL)
      (Met.Defined.rat_nsmul (av_def_mono d hL) _ hx) (Met.Rat.mono hb hL)
  suffices step : ∀ c : X.pts, R (m • x + b) c → AVX.gap X w c (m • y + b) < δ by
    obtain ⟨c, hc⟩ := total (rat m)
    exact tri w (lt_of_lt_of_le hc le) (by
      rw [frame_dist]
      exact (AVX.chord_le_gap X w ..).trans_lt (step c hc))
  induction m with
  | zero =>
    rw [zero_smul, zero_smul, zero_add]
    intro c hc
    refine uniq hc ?_
    have fixed : φ ∘ frame X.toPV w b = frame X.toPV w b :=
      funext fun i => fix _ (frame_mem X.toPV w b hb i)
    simpa [R, Close, fixed] using hr
  | succ m ih =>
    rw [succ_nsmul', succ_nsmul', add_assoc, add_assoc]
    obtain ⟨a, z, ha, hz, haz⟩ := add _ _ hx (rat m)
    intro c hc
    exact (AVX.gap_triangle X w ..).trans_lt (max_lt (uniq hc haz)
      ((AVX.gap_add X w ..).trans_lt (max_lt (uniq ha hy) (ih z hz))))

/-- Uniform transfer precision inducing `Carries` over all finite places and extensions. -/
theorem transfer [MetricKit] (X : AV) [X.Standard] [X.Algebraic]
    {F : Amb} [NumberField F] (d : X.Defined F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧
      ∀ (p : Nat.Primes) (e : Pad p) (K L : Amb), F ≤ K → K ≤ L →
        ∀ φ, Continuation K L e ε φ →
          Carries X (.fin e) (K ⊔ ur e) (L ⊔ ur e) φ δ := by
  let _ := X.add
  obtain ⟨B, hBpos, hB⟩ := SecRam.slack_exists_bound X.slack
  let r := min (δ / B) 1
  have hr : 0 < r := lt_min (div_pos hδ hBpos) one_pos
  have hr' : r ≤ 1 := min_le_right ..
  obtain ⟨η, hη, approx⟩ := continue_graph X d r hr hr'
  refine ⟨min η δ, lt_min hη hδ, min_le_right .., fun p e K L hK hL φ cont => ?_⟩
  let w := World.fin e
  have hF : F ≤ K ⊔ ur e := hK.trans le_sup_left
  have le : K ⊔ ur e ≤ L ⊔ ur e := sup_le_sup_right hL _
  have small : X.slack.toFun w * r ≤ δ :=
    (mul_le_mul (hB w) (min_le_left _ _) hr.le hBpos.le).trans_eq (mul_div_cancel₀ δ hBpos.ne')
  refine carries X w φ (av_def_mono d hF) le (fun _ => cont.fixes) hr small ?_
  intro x y hx hy
  let z : Fin 3 → X.pts := ![x, y, x + y]
  let u i := frame X.toPV w (z i)
  let v i := φ ∘ u i
  have hz i : X.toPV.Rat (L ⊔ ur e) (z i) := by
    fin_cases i
    · exact hx
    · exact hy
    · exact Met.Defined.rat_add (av_def_mono d (hF.trans le)) hx hy
  have rel : Respects F w η (Function.uncurry u) (Function.uncurry v) := by
    intro P hm hb he
    have hh := cont.eval_le (z := Function.uncurry u) (fun d => hF (hm d)) hb
      (fun i => frame_mem X.toPV w _ (hz i.1) i.2)
      (fun i => frame_le X.toPV w _ i.2)
    rw [he, map_zero] at hh
    exact hh.trans (max_le hη.le (min_le_left ..))
  have hu i : w.sup (u i) = 1 := frame_sup ..
  have hv i : w.sup (v i) = 1 := by
    rw [← hu i]
    exact W.sup_congr w w fun _ => cont.norm _
  obtain ⟨t, ht, -, a, b, ha, hb, hab⟩ := approx w u v rel hu hv
    ⟨x, y, frame_rep .., frame_rep .., frame_rep ..⟩
  have good i {c : X.pts} (hc : Represents X.toPV c (t i)) : Close X w φ r (z i) c :=
    frame_transfer X.toPV w _ hr' cont.one
      (W.sup_lt w one_pos fun j => cont.residue (frame_le X.toPV w _ j)) hc (ht i)
  exact ⟨a, b, good 0 ha, good 1 hb, good 2 hab⟩

end Transfer

/-! ## Criterion for bounded different (Seed/Trap/Different) -/

section Different

private def thick (w : World) [Ultra w.v] {δ : ℝ} (R : Subring (ℂ × ℂ)) (hδ : 0 ≤ δ) :
    Subring (ℂ × ℂ) :=
  { carrier := {v | w.v v.2 ≤ 1 ∧ ∃ z, (v.1, z) ∈ R ∧ w.v z ≤ 1 ∧ w.v (v.2 - z) ≤ δ},
    zero_mem' := ⟨by simp, 0, R.zero_mem, by simp, by simpa using hδ⟩,
    one_mem' := ⟨by simp, 1, R.one_mem, by simp, by simpa using hδ⟩, add_mem' := by
      rintro v u ⟨hv, z, hz, hz', h⟩ ⟨hu, t, ht, ht', k⟩
      refine ⟨?_, z + t, R.add_mem hz ht, (Ultra.na _ _).trans (max_le hz' ht'), ?_⟩
      · rw [Prod.snd_add]; exact (Ultra.na _ _).trans (max_le hv hu)
      · rw [Prod.snd_add, add_sub_add_comm]; exact (Ultra.na _ _).trans (max_le h k),
    mul_mem' := by
      rintro v u ⟨hv, z, hz, hz', h⟩ ⟨hu, t, ht, ht', k⟩
      refine ⟨?_, z * t, R.mul_mem hz ht, ?_, ?_⟩
      · rw [Prod.snd_mul, map_mul]
        exact (mul_le_of_le_one_left (w.v.nonneg _) hv).trans hu
      · rw [map_mul]
        exact (mul_le_of_le_one_left (w.v.nonneg _) hz').trans ht'
      · rw [Prod.snd_mul, show v.2 * u.2 - z * t = (v.2 - z) * u.2 + z * (u.2 - t) by ring]
        refine (Ultra.na _ _).trans (max_le ?_ ?_)
        · rw [map_mul]; exact (mul_le_of_le_one_right (w.v.nonneg _) hu).trans h
        · rw [map_mul]; exact (mul_le_of_le_one_left (w.v.nonneg _) hz').trans k,
    neg_mem' := by
      rintro v ⟨hv, z, hz, hz', h⟩
      refine ⟨?_, -z, R.neg_mem hz, by rwa [w.v.map_neg], ?_⟩
      · rw [Prod.snd_neg, w.v.map_neg]; exact hv
      · rw [Prod.snd_neg, ← neg_sub', w.v.map_neg]; exact h }

/-- Multilinear test on primitive representatives. -/
def probe (X : AV) {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : World) (m : ι → ℕ) (b : ι → X.pts) (a : (ι → X.ι) → ℂ) (x : X.pts) : ℝ :=
  letI := X.add
  w.v (∑ i, a i * ∏ j, frame X.toPV w (m j • x + b j) (i j))

/-- Probe separating two points at level δ. -/
def Distinguish (X : AV) (w : World) (K : Amb) (δ : ℝ) (x y : X.pts) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
    (m : I → ℕ) (b : I → X.pts) (a : (I → X.ι) → ℂ),
    (∀ j, X.toPV.Rat K (b j)) ∧ (∀ i, a i ∈ K) ∧ (∀ i, w.v (a i) ≤ 1) ∧
    probe X w m b a x ≤ δ ∧ δ < probe X w m b a y

private theorem compatible (X : AV) {p : Nat.Primes} {e : Pad p} {K L : Amb} {ε δ : ℝ}
    (hKL : K ≤ L) (d : X.Defined L) (hδ : 0 ≤ δ) (hε : ε ≤ δ)
    {φ : ℂ → ℂ} (c : Continuation K L e ε φ)
    {x y : X.pts} (hx : X.toPV.Rat (L ⊔ ur e) x) :
    let w := World.fin e
    letI := X.add
    (∀ (m : ℕ) (b : X.pts), X.toPV.Rat (K ⊔ ur e) b →
      w.sup (φ ∘ frame X.toPV w (m • x + b) - frame X.toPV w (m • y + b)) < δ) →
    ¬ Distinguish X w (K ⊔ ur e) δ x y := by
  let _ := X.add
  intro w h
  obtain ⟨R, ck, cl, ch⟩ := c.compatible
  let S := thick w R hδ
  rintro ⟨I, _, _, m, b, a, hb, ha, ha', small, big⟩
  let z (u : X.pts) j := frame X.toPV w (m j • u + b j)
  have hz (u : X.pts) j i : w.v (z u j i) ≤ 1 := frame_le ..
  let P (u : X.pts) := ∑ i, a i * ∏ j, z u j (i j)
  have hzS j i : (z x j i, z y j i) ∈ S := by
    have d' : X.Defined (L ⊔ ur e) := av_def_mono d le_sup_left
    have hr := Met.Defined.rat_add d' (Met.Defined.rat_nsmul d' (m j) hx)
      (Met.Rat.mono (hb j) (sup_le_sup_right hKL _))
    refine ⟨hz y j i, _, cl _ (frame_mem X.toPV w _ hr i) (hz x j i),
      (c.norm _).trans_le (hz x j i), ?_⟩
    have lt := h (m j) (b j) (hb j)
    rw [W.sup_sub_comm] at lt
    exact (W.le_sup w (z y j - φ ∘ z x j) i).trans lt.le
  have mem : (P x, P y) ∈ S := by
    have he : (P x, P y) = ∑ i, (a i, a i) * ∏ j, (z x j (i j), z y j (i j)) := by
      ext <;> simp [P, Prod.fst_sum, Prod.snd_sum, Prod.fst_prod, Prod.snd_prod]
    rw [he]
    exact sum_mem fun i _ => S.mul_mem
      ⟨ha' i, _, ck _ (ha i) (ha' i), ha' i, by simpa using hδ⟩ (prod_mem fun j _ => hzS j _)
  obtain ⟨-, t, ht, -, near⟩ := mem
  change w.v (P y - t) ≤ δ at near
  have h₁ : w.v (φ (P x)) ≤ δ := (c.norm _).trans_le small
  have h₂ : w.v (t - φ (P x)) ≤ δ := (ch ht).trans hε
  change δ < w.v (P y) at big
  have hpy : w.v (P y) ≤ δ := by
    rw [show P y = (P y - t) + ((t - φ (P x)) + φ (P x)) by ring]
    exact (Ultra.na _ _).trans (max_le near ((Ultra.na _ _).trans (max_le h₂ h₁)))
  exact big.not_ge hpy

/-- Uniform bound on local differents via separation. -/
theorem diff_bound [MetricKit] (X : AV) [X.Standard] [X.Algebraic]
    {F : Amb} [NumberField F] (d : X.Defined F) {δ r s : ℝ}
    (hδ : 0 < δ) (hδr : δ ≤ r) (hrs : r < s) (hs : s ≤ 1) :
    ∃ C : ℝ, ∀ (K L : Amb) [NumberField K] [NumberField L], F ≤ K → K ≤ L →
      ∀ (p : Nat.Primes) (e : Pad p),
      let w := World.fin e
      ∀ x : X.pts, X.toPV.Rat (L ⊔ ur e) x →
      (∀ g ∈ inertia e, Fixes g K → X.toPV.chord w x (X.toPV.act g x) ≤ s → Fixes g L) →
      (∀ y : X.pts, r < X.toPV.chord w x y → X.toPV.chord w x y ≤ s →
        Distinguish X w (K ⊔ ur e) δ x y) →
      localDiff L e ≤ localDiff K e + C := by
  obtain ⟨ε, hε, hεδ, carry⟩ := transfer X d hδ
  refine ⟨-Real.log ε, ?_⟩
  intro K L _ _ hK hL p e w x hx sep test
  rw [← sub_eq_add_neg]
  by_contra! hd
  have rpos := hδ.le.trans hδr
  have spos := rpos.trans hrs.le
  have hε1 : ε ≤ 1 := hεδ.trans (hδr.trans (hrs.le.trans hs))
  have cont := exists_continuation hL rpos hrs hε hε1 hd
    (frame_mem X.toPV w x hx) (frame_le X.toPV w x)
  obtain ⟨φ, c, hφ, i, hi⟩ := cont (fun g hg fix small =>
    sep g hg fix ((chord_le_frame X.toPV w x _
      (frame_conj X.toPV w x (av_def_mono d hK fix).toStable)).trans (W.sup_le w spos small)))
  obtain ⟨y, near, all⟩ := carry p e K L hK hL φ c x hx
  let z := frame X.toPV w x
  have hs' : w.sup (φ ∘ z - z) ≤ s := W.sup_le w spos hφ
  have hr' : r < w.sup (φ ∘ z - z) := hi.trans_le (W.le_sup w (φ ∘ z - z) i)
  have eq : X.toPV.chord w x y = w.sup (φ ∘ z - z) := by
    rw [← frame_dist, W.sup_sub_comm]
    apply W.sup_eq_of_sub_lt w
    rw [sub_sub_sub_cancel_right, W.sup_sub_comm]
    exact near.trans (hδr.trans_lt hr')
  exact compatible X hL (av_def_mono d (hK.trans hL)) hδ.le hεδ c hx all
    (test y (by rwa [eq]) (by rwa [eq]))

end Different

/-! ## Segre coordinate estimates (Seed/Trap/Segre) -/

section SegreSec

/-- Segre array of a tuple of points, up to scalar. -/
def Segre {σ : Type} [Fintype σ] (X : PV) (x : σ → X.pts) (f : (σ → X.ι) → ℂ) : Prop :=
  ∃ c : ℂ, ∀ i, f i = c * ∏ s, X.coord (x s) (i s)

namespace Segre

private theorem slice {σ : Type} [Fintype σ] [DecidableEq σ] {X : PV}
    {x : σ → X.pts} {f : (σ → X.ι) → ℂ} (hf : Segre X x f) (i : σ → X.ι) (s : σ) :
    ∃ c : ℂ, ∀ j, f (Function.update i s j) = X.coord (x s) j * c := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a * ∏ t ∈ Finset.univ.erase s, X.coord (x t) (i t), fun j => ?_⟩
  rw [ha, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s), Function.update_self,
    mul_left_comm]
  congr 2
  exact Finset.prod_congr rfl fun t ht => by
    rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]

/-- A minor witnessing projective separation in any factor. -/
theorem wedge {σ : Type} [Fintype σ] {X : PV} {x y : σ → X.pts} {f g : (σ → X.ι) → ℂ}
    (w : World) [Ultra w.v] (hf : Segre X x f) (hg : Segre X y g) (s : σ) :
    ∃ m n, X.chord w (x s) (y s) * w.sup f * w.sup g ≤
      w.v (f m * g n - f n * g m) := by
  classical
  have : Nonempty X.ι := ⟨X.lead (x s)⟩
  obtain ⟨i, hi⟩ := W.exists_eq_sup w f
  obtain ⟨k, hk⟩ := W.exists_eq_sup w g
  obtain ⟨⟨j, l⟩, hj⟩ := W.exists_eq_sup w (fun p : X.ι × X.ι =>
    X.coord (x s) p.1 * X.coord (y s) p.2 - X.coord (x s) p.2 * X.coord (y s) p.1)
  let D := X.coord (x s) j * X.coord (y s) l - X.coord (x s) l * X.coord (y s) j
  change w.v D = w.wedge (X.coord (x s)) (X.coord (y s)) at hj
  obtain ⟨a, ha⟩ := hf.slice k s
  obtain ⟨b, hb⟩ := hg.slice k s
  have peak := hb (k s)
  rw [Function.update_eq_self] at peak
  let minor p := f i * g (Function.update k s p) - f (Function.update k s p) * g i
  by_contra! bad
  have bad' p : w.v (minor p) < X.chord w (x s) (y s) * w.sup f * w.sup g := bad _ _
  have eq : D * f i * b =
      X.coord (x s) j * minor l - X.coord (x s) l * minor j := by
    unfold D minor
    rw [ha, ha, hb, hb]
    ring
  have hpos_rhs : 0 < X.chord w (x s) (y s) * w.sup f * w.sup g :=
    (w.v.nonneg _).trans_lt (bad' j)
  have hg_pos : 0 < w.sup g := by
    by_contra! h0
    have hge : w.sup g = 0 := le_antisymm h0 (W.sup_nonneg w g)
    rw [hge, mul_zero] at hpos_rhs
    exact lt_irrefl 0 hpos_rhs
  have hy_pos : 0 < w.v (X.coord (y s) (k s)) := by
    by_contra! h0
    have hz : w.v (X.coord (y s) (k s)) = 0 := le_antisymm h0 (w.v.nonneg _)
    have hgk := congrArg w.v peak
    rw [map_mul, hz, zero_mul, hk] at hgk
    exact hg_pos.ne' hgk
  have hlhs : w.v (D * f i * b) * w.v (X.coord (y s) (k s)) =
      X.chord w (x s) (y s) * X.size w (x s) * X.size w (y s) * w.sup f * w.sup g := by
    have hgk := congrArg w.v peak
    rw [map_mul, hk] at hgk
    calc w.v (D * f i * b) * w.v (X.coord (y s) (k s))
        = w.v D * w.v (f i) * (w.v (X.coord (y s) (k s)) * w.v b) := by
          rw [map_mul, map_mul]; ring
      _ = w.wedge (X.coord (x s)) (X.coord (y s)) * w.sup f * w.sup g := by
          rw [hj, hi, ← hgk]
      _ = X.chord w (x s) (y s) * X.size w (x s) * X.size w (y s) * w.sup f * w.sup g := by
          rw [PVX.wedge_coord]
  have hrhs_lt : w.v (X.coord (x s) j * minor l - X.coord (x s) l * minor j) <
      X.size w (x s) * (X.chord w (x s) (y s) * w.sup f * w.sup g) := by
    have hsub : w.v (X.coord (x s) j * minor l - X.coord (x s) l * minor j) ≤
        max (w.v (X.coord (x s) j) * w.v (minor l)) (w.v (X.coord (x s) l) * w.v (minor j)) := by
      rw [sub_eq_add_neg]
      refine (Ultra.na _ _).trans ?_
      rw [w.v.map_neg, map_mul, map_mul]
    refine hsub.trans_lt (max_lt ?_ ?_)
    · exact (mul_le_mul_of_nonneg_right (PVX.le_size X w (x s) j) (w.v.nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left (bad' l) (PVX.size_pos X w (x s)))
    · exact (mul_le_mul_of_nonneg_right (PVX.le_size X w (x s) l) (w.v.nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left (bad' j) (PVX.size_pos X w (x s)))
  have hlt : w.v (D * f i * b) * w.v (X.coord (y s) (k s)) <
      X.size w (x s) * (X.chord w (x s) (y s) * w.sup f * w.sup g) * X.size w (y s) := by
    rw [eq]
    exact (mul_lt_mul_of_pos_right hrhs_lt hy_pos).trans_le
      (mul_le_mul_of_nonneg_left (PVX.le_size X w (y s) (k s))
        (mul_nonneg (PVX.size_pos X w (x s)).le hpos_rhs.le))
  rw [hlhs] at hlt
  exact lt_irrefl _ (hlt.trans_eq (by ring))

/-- Norm of a linear combination via primitive representatives. -/
theorem value {σ : Type} [Fintype σ] [DecidableEq σ] {X : PV}
    {x : σ → X.pts} {f : (σ → X.ι) → ℂ} (w : World) (hf : Segre X x f)
    (u : σ → X.ι → ℂ) (hu : ∀ s, Represents X (x s) (u s)) (hn : ∀ s, w.sup (u s) = 1)
    (a : (σ → X.ι) → ℂ) :
    w.v (∑ i, a i * f i) = w.sup f * w.v (∑ i, a i * ∏ s, u s (i s)) := by
  obtain ⟨c, hc⟩ := hf
  choose b hb he using hu
  let d := c / ∏ s, b s
  have factor i : f i = d * ∏ s, u s (i s) := by
    simp only [hc, he, Pi.smul_apply, smul_eq_mul]
    rw [Finset.prod_mul_distrib, ← mul_assoc]
    exact congrArg (· * _) (div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.mpr
      (fun s _ => hb s))).symm
  have ev i : w.v (f i) = w.v d * ∏ s, w.v (u s (i s)) := by
    rw [factor, map_mul, map_prod]
  have sup : w.sup f = w.v d := by
    refine le_antisymm (W.sup_le w (w.v.nonneg d) ?_) ?_
    · intro i
      rw [ev]
      exact mul_le_of_le_one_right (w.v.nonneg _) (Finset.prod_le_one₀
        (fun _ _ => w.v.nonneg _) (fun s _ => (W.le_sup w (u s) _).trans (hn s).le))
    · have peak (s : σ) : ∃ j, w.v (u s j) = 1 := by
        have : Nonempty X.ι := ⟨X.lead (x s)⟩
        simpa only [hn] using W.exists_eq_sup w (u s)
      choose i hi using peak
      simpa only [ev, hi, Finset.prod_const_one, mul_one] using W.le_sup w f i
  rw [sup, ← map_mul, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [factor, mul_left_comm])

end Segre
end SegreSec

/-! ## Quantitative separation from robust Bertini (Seed/Trap/Sharp) -/

section Sharp

variable {X K I J : Type*} [Field K] (v : AbsoluteValue K ℝ)
variable (W : X → ℝ) (S : Submodule K (X → K)) (d : X → X → ℝ)
  (test : X → Set ((X → K) →ₗ[K] K)) (r : ℝ)

/-- Taylor step along a direction `L` at `x`. -/
structure Step (x : X) (L : (X → K) →ₗ[K] K) (y : X) (t c : K) : Prop where
  lower : v t * r ≤ d x y
  upper : d x y * r ≤ v t
  weight : v c * W x = W y
  error : ∀ f ∈ S, (∀ x, v (f x) * W x ≤ 1) →
    v (c * f y - f x - t * L f) * W x ≤ (v t / r) ^ 2

/-- Disk cover with uniformly good Taylor estimates. -/
structure TaylorCover : Prop where
  pos : 0 < r
  small : r < 1
  weight_pos : ∀ x, 0 < W x
  first : ∀ x, ∀ L ∈ test x, ∀ f ∈ S, ∀ B, 0 < B → (∀ x, v (f x) * W x ≤ B) →
    v (L f) * W x ≤ B / r
  trial : ∀ x, ∀ L ∈ test x,
    ∃ y t c, 0 < v t ∧ v t < r ^ 4 ∧ Step v W S d r x L y t c
  cover : ∀ x y, 0 < d x y → d x y < r ^ 2 →
    ∃ L ∈ test x, ∃ t c, Step v W S d r x L y t c

/-- No directional test simultaneously kills the tuple at a common zero. -/
def Clear (h : J → X → K) : Prop :=
  ∀ x, ∀ L ∈ test x, (∀ j, h j x = 0) → (∀ j, L (h j) = 0) → False

/-- Quantitative separation near any point. -/
def Separates (h : J → X → K) : Prop :=
  ∀ x y, 0 < d x y → d x y ≤ r →
    ∃ j, r * d x y ≤ max (v (h j x) * W x) (v (h j y) * W y)

/-- Family separating nearby points well projectively. -/
structure Wide (g : I → X → K) : Prop where
  mem : ∀ i, g i ∈ S
  bound : ∀ i x, v (g i x) * W x ≤ 1
  wedge : ∀ x y, 0 < d x y → d x y < r →
    ∃ i j, r * d x y ≤ v (g i x * g j y - g j x * g i y) * W x * W y

/-- Bertini property robust under perturbation by two members of the family. -/
def Robust (g : I → X → K) (h : J → X → K) : Prop :=
  ∀ i k (a b : J → K), (∀ j, v (a j) < 1) → (∀ j, v (b j) < 1) →
    Clear test (fun j => h j + a j • g i + b j • g k)

namespace TaylorCover

variable {v W S d test r} [Ultra v]
  (cov : TaylorCover v W S d test r)
  {g : I → X → K} (wide : Wide v W S d r g)
  {h : J → X → K} (robust : Robust v test g h)

include cov wide

private lemma minor (x : X) (L : (X → K) →ₗ[K] K) (hL : L ∈ test x) :
    ∃ i k, r ^ 2 ≤ v (g i x * L (g k) - g k x * L (g i)) * W x ^ 2 := by
  have hr := cov.pos
  have hs := cov.small
  have wx := cov.weight_pos x
  obtain ⟨y, t, c, ht, ht', step⟩ := cov.trial x L hL
  have hd_pos : 0 < d x y := (mul_pos ht hr).trans_le step.lower
  have hd_lt : d x y < r := by
    have h1 : d x y * r < r * r := by
      calc d x y * r ≤ v t := step.upper
        _ < r ^ 4 := ht'
        _ = r ^ 2 * (r * r) := by ring
        _ ≤ 1 * (r * r) := mul_le_mul_of_nonneg_right
            (pow_le_one₀ hr.le hs.le) (mul_pos hr hr).le
        _ = r * r := one_mul _
    exact lt_of_mul_lt_mul_right h1 hr.le
  obtain ⟨i, k, hik⟩ := wide.wedge x y hd_pos hd_lt
  let err u := c * g u y - g u x - t * L (g u)
  have err_bd (u m) : v (g m x * err u) * W x ^ 2 < v t * r ^ 2 := by
    have he : v (err u) * W x ≤ (v t / r) ^ 2 :=
      step.error _ (wide.mem u) (wide.bound u)
    have hprod : v (g m x * err u) * W x ^ 2 = (v (g m x) * W x) * (v (err u) * W x) := by
      rw [map_mul]; ring
    rw [hprod]
    calc (v (g m x) * W x) * (v (err u) * W x)
        ≤ 1 * (v t / r) ^ 2 :=
          mul_le_mul (wide.bound m x) he (mul_nonneg (v.nonneg _) wx.le) zero_le_one
      _ = v t * (v t / r ^ 2) := by field_simp
      _ < v t * (r ^ 4 / r ^ 2) :=
          mul_lt_mul_of_pos_left (div_lt_div_of_pos_right ht' (pow_pos hr 2)) ht
      _ = v t * r ^ 2 := by field_simp
  refine ⟨i, k, ?_⟩
  have big : v t * r ^ 2 ≤ v (c * (g i x * g k y - g k x * g i y)) * W x ^ 2 := by
    calc v t * r ^ 2 = r * (v t * r) := by ring
      _ ≤ r * d x y := mul_le_mul_of_nonneg_left step.lower hr.le
      _ ≤ v (g i x * g k y - g k x * g i y) * W x * W y := hik
      _ = v (g i x * g k y - g k x * g i y) * W x * (v c * W x) := by rw [← step.weight]
      _ = v (c * (g i x * g k y - g k x * g i y)) * W x ^ 2 := by rw [map_mul]; ring
  rw [show c * (g i x * g k y - g k x * g i y) =
    g i x * err k - g k x * err i + t * (g i x * L (g k) - g k x * L (g i)) by
      unfold err; ring] at big
  have hmax : v (g i x * err k - g k x * err i + t * (g i x * L (g k) - g k x * L (g i))) * W x ^ 2 ≤
      max (max (v (g i x * err k) * W x ^ 2) (v (g k x * err i) * W x ^ 2))
          (v (t * (g i x * L (g k) - g k x * L (g i))) * W x ^ 2) := by
    have h1 : v (g i x * err k - g k x * err i + t * (g i x * L (g k) - g k x * L (g i))) ≤
        max (max (v (g i x * err k)) (v (g k x * err i)))
            (v (t * (g i x * L (g k) - g k x * L (g i)))) := by
      refine (Ultra.na _ _).trans (max_le_max_right _ ?_)
      rw [sub_eq_add_neg]
      exact (Ultra.na _ _).trans (by rw [v.map_neg])
    have hw2 : 0 ≤ W x ^ 2 := sq_nonneg (W x)
    calc _ ≤ max (max (v (g i x * err k)) (v (g k x * err i)))
              (v (t * (g i x * L (g k) - g k x * L (g i)))) * W x ^ 2 :=
            mul_le_mul_of_nonneg_right h1 hw2
      _ = _ := by rw [max_mul_of_nonneg _ _ hw2, max_mul_of_nonneg _ _ hw2]
  have hle := big.trans hmax
  rcases le_max_iff.mp hle with hbad | hgood
  · exact ((max_lt (err_bd k i) (err_bd i k)).not_ge hbad).elim
  · rw [map_mul, mul_assoc] at hgood
    exact le_of_mul_le_mul_left hgood ht

include robust

/-- Quantitative transversality from robust Bertini. -/
lemma sharp (x : X) (L : (X → K) →ₗ[K] K) (hL : L ∈ test x) :
    ∃ j, r ^ 4 < max (v (h j x) * W x) (v (L (h j)) * W x) := by
  by_contra! he
  obtain ⟨i, k, hminor⟩ := cov.minor wide x L hL
  let D := g i x * L (g k) - g k x * L (g i)
  change r ^ 2 ≤ v D * W x ^ 2 at hminor
  have hr := cov.pos
  have hs := cov.small
  have wx := cov.weight_pos x
  have hD_pos : 0 < v D := pos_of_mul_pos_left ((pow_pos hr 2).trans_le hminor) (sq_nonneg (W x))
  have hD : D ≠ 0 := v.pos_iff.mp hD_pos
  let c u j := (g u x * L (h j) - h j x * L (g u)) / D
  have small (u j) : v (c u j) < 1 := by
    unfold c
    rw [map_div₀, div_lt_one hD_pos]
    refine lt_of_mul_lt_mul_right ?_ (sq_nonneg (W x))
    have hnum : v (g u x * L (h j) - h j x * L (g u)) * W x ^ 2 ≤
        max (v (g u x * L (h j)) * W x ^ 2) (v (h j x * L (g u)) * W x ^ 2) := by
      have hw2 := sq_nonneg (W x)
      rw [← max_mul_of_nonneg _ _ hw2]
      refine mul_le_mul_of_nonneg_right ?_ hw2
      rw [sub_eq_add_neg]
      exact (Ultra.na _ _).trans (by rw [v.map_neg])
    have h1 : v (g u x * L (h j)) * W x ^ 2 < r ^ 2 := by
      have heq : v (g u x * L (h j)) * W x ^ 2 = (v (g u x) * W x) * (v (L (h j)) * W x) := by
        rw [map_mul]; ring
      rw [heq]
      have hLhj : v (L (h j)) * W x ≤ r ^ 4 := (le_max_right _ _).trans (he j)
      calc (v (g u x) * W x) * (v (L (h j)) * W x)
          ≤ 1 * r ^ 4 := mul_le_mul (wide.bound u x) hLhj (mul_nonneg (v.nonneg _) wx.le) zero_le_one
        _ = r ^ 4 := one_mul _
        _ < r ^ 2 := by
            have : r ^ 2 < 1 := pow_lt_one₀ hr.le hs (by norm_num)
            nlinarith [pow_pos hr 2]
    have h2 : v (h j x * L (g u)) * W x ^ 2 < r ^ 2 := by
      have heq : v (h j x * L (g u)) * W x ^ 2 = (v (h j x) * W x) * (v (L (g u)) * W x) := by
        rw [map_mul]; ring
      rw [heq]
      have hhj : v (h j x) * W x ≤ r ^ 4 := (le_max_left _ _).trans (he j)
      have hLgu : v (L (g u)) * W x ≤ 1 / r :=
        cov.first x L hL _ (wide.mem u) 1 one_pos (wide.bound u)
      calc (v (h j x) * W x) * (v (L (g u)) * W x)
          ≤ r ^ 4 * (1 / r) :=
            mul_le_mul hhj hLgu (mul_nonneg (v.nonneg _) wx.le) (pow_nonneg hr.le 4)
        _ = r ^ 3 := by field_simp
        _ < r ^ 2 := by nlinarith [pow_pos hr 2]
    exact (hnum.trans_lt (max_lt h1 h2)).trans_le hminor
  apply robust i k (c k) (fun j => -c i j) (small k)
    (fun j => by rw [v.map_neg]; exact small i j) x L hL
  · intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c]
    field_simp
    dsimp [D]
    ring
  · intro j
    simp only [map_add, map_smul, smul_eq_mul, c]
    field_simp
    dsimp [D]
    ring

/-- For all small perturbations in unit sections, transversality and separation hold. -/
theorem perturb (hm : ∀ j, h j ∈ S) (hb : ∀ j x, v (h j x) * W x ≤ 1)
    (f : J → X → K) (fm : ∀ j, f j ∈ S)
    (near : ∀ j x, v (f j x - h j x) * W x ≤ r ^ 8) :
    Clear test f ∧ Separates v W d (r ^ 8) f := by
  have hr := cov.pos
  have hs := cov.small
  have hr8_le1 : r ^ 8 ≤ 1 := pow_le_one₀ hr.le hs.le
  have hr8_lt4 : r ^ 8 < r ^ 4 := by
    have : r ^ 4 < 1 := pow_lt_one₀ hr.le hs (by norm_num)
    nlinarith [pow_pos hr 4]
  have hr7_lt4 : r ^ 7 < r ^ 4 := by
    have : r ^ 3 < 1 := pow_lt_one₀ hr.le hs (by norm_num)
    nlinarith [pow_pos hr 4]
  have hr8_lt2 : r ^ 8 < r ^ 2 := by
    have : r ^ 6 < 1 := pow_lt_one₀ hr.le hs (by norm_num)
    nlinarith [pow_pos hr 2]
  have fb (j x) : v (f j x) * W x ≤ 1 := by
    have wx := cov.weight_pos x
    rw [show f j x = (f j x - h j x) + h j x by ring]
    calc v ((f j x - h j x) + h j x) * W x
        ≤ max (v (f j x - h j x)) (v (h j x)) * W x :=
          mul_le_mul_of_nonneg_right (Ultra.na _ _) wx.le
      _ = max (v (f j x - h j x) * W x) (v (h j x) * W x) := max_mul_of_nonneg _ _ wx.le
      _ ≤ 1 := max_le ((near j x).trans hr8_le1) (hb j x)
  have good (x) (L) (hL : L ∈ test x) :
      ∃ j, r ^ 4 < max (v (f j x) * W x) (v (L (f j)) * W x) := by
    have wx := cov.weight_pos x
    obtain ⟨j, hj⟩ := cov.sharp wide robust x L hL
    have hd := cov.first x L hL (f j - h j) (S.sub_mem (fm j) (hm j)) (r ^ 8)
      (pow_pos hr _) (near j)
    rw [map_sub] at hd
    have hd7 : v (L (f j) - L (h j)) * W x ≤ r ^ 7 := by
      refine hd.trans_eq ?_; field_simp
    refine ⟨j, ?_⟩
    rcases lt_max_iff.mp hj with h1 | h2
    · have htri : v (h j x) * W x ≤ max (v (f j x) * W x) (v (f j x - h j x) * W x) := by
        rw [← max_mul_of_nonneg _ _ wx.le]
        refine mul_le_mul_of_nonneg_right ?_ wx.le
        conv_lhs => rw [show h j x = f j x + -(f j x - h j x) by ring]
        exact (Ultra.na _ _).trans_eq (by rw [v.map_neg])
      rcases lt_max_iff.mp (h1.trans_le htri) with hf | hbad
      · exact lt_max_of_lt_left hf
      · exact ((hbad.trans_le (near j x)).trans hr8_lt4 |> lt_irrefl _).elim
    · have htri : v (L (h j)) * W x ≤ max (v (L (f j)) * W x) (v (L (f j) - L (h j)) * W x) := by
        rw [← max_mul_of_nonneg _ _ wx.le]
        refine mul_le_mul_of_nonneg_right ?_ wx.le
        conv_lhs => rw [show L (h j) = L (f j) + -(L (f j) - L (h j)) by ring]
        exact (Ultra.na _ _).trans_eq (by rw [v.map_neg])
      rcases lt_max_iff.mp (h2.trans_le htri) with hf | hbad
      · exact lt_max_of_lt_right hf
      · exact ((hbad.trans_le hd7).trans hr7_lt4 |> lt_irrefl _).elim
  refine ⟨?_, ?_⟩
  · intro x L hL h0 h1
    obtain ⟨j, hj⟩ := good x L hL
    rw [h0, h1, map_zero, zero_mul, max_self] at hj
    exact (pow_pos hr 4).not_ge hj.le
  · intro x y hxy hsmall
    have wx := cov.weight_pos x
    obtain ⟨L, hL, t, c, step⟩ := cov.cover x y hxy (hsmall.trans_lt hr8_lt2)
    obtain ⟨j, hj⟩ := good x L hL
    refine ⟨j, ?_⟩
    rcases lt_max_iff.mp hj with hfx | hLfj
    · refine le_max_of_le_left ?_
      have h1 : r ^ 8 * d x y ≤ r ^ 4 := by
        calc r ^ 8 * d x y ≤ r ^ 8 * 1 :=
              mul_le_mul_of_nonneg_left (hsmall.trans hr8_le1) (pow_nonneg hr.le 8)
          _ = r ^ 8 := mul_one _
          _ ≤ r ^ 4 := hr8_lt4.le
      exact h1.trans hfx.le
    · have ht_pos : 0 < v t := (mul_pos hxy hr).trans_le step.upper
      have ht_le : v t ≤ r ^ 7 := by
        have h1 : v t * r ≤ r ^ 7 * r :=
          step.lower.trans (hsmall.trans_eq (by ring))
        exact le_of_mul_le_mul_right h1 hr
      have he := step.error _ (fm j) (fb j)
      have herr_lt : v (c * f j y - f j x - t * L (f j)) * W x < v t * r ^ 4 := by
        calc v (c * f j y - f j x - t * L (f j)) * W x
            ≤ (v t / r) ^ 2 := he
          _ = v t * (v t / r ^ 2) := by field_simp
          _ ≤ v t * (r ^ 7 / r ^ 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht_le (sq_nonneg r)) ht_pos.le
          _ = v t * r ^ 5 := by field_simp
          _ < v t * r ^ 4 := by
              have : r ^ 5 < r ^ 4 := by nlinarith [pow_pos hr 4]
              exact mul_lt_mul_of_pos_left this ht_pos
      have hlin_gt : v t * r ^ 4 < v (t * L (f j)) * W x := by
        rw [map_mul, mul_assoc]
        exact mul_lt_mul_of_pos_left hLfj ht_pos
      have htri : v (t * L (f j)) * W x ≤
          max (max (v (f j y) * W y) (v (f j x) * W x))
              (v (c * f j y - f j x - t * L (f j)) * W x) := by
        have hcy : v (f j y) * W y = v (c * f j y) * W x := by
          rw [← step.weight, map_mul]; ring
        rw [hcy, ← max_mul_of_nonneg _ _ wx.le, ← max_mul_of_nonneg _ _ wx.le]
        refine mul_le_mul_of_nonneg_right ?_ wx.le
        conv_lhs => rw [show t * L (f j) = (c * f j y + -f j x) + -(c * f j y - f j x - t * L (f j)) by ring]
        refine (Ultra.na _ _).trans (max_le_max ?_ (le_of_eq (v.map_neg _)))
        exact (Ultra.na _ _).trans_eq (by rw [v.map_neg])
      rcases lt_max_iff.mp (hlin_gt.trans_le htri) with hgood | hbad
      · rw [max_comm] at hgood
        have hstep : r ^ 8 * d x y ≤ v t * r ^ 4 := by
          calc r ^ 8 * d x y = r ^ 3 * ((d x y * r) * r ^ 4) := by ring
            _ ≤ 1 * ((d x y * r) * r ^ 4) :=
                mul_le_mul_of_nonneg_right (pow_le_one₀ hr.le hs.le)
                  (mul_nonneg (mul_nonneg hxy.le hr.le) (pow_nonneg hr.le 4))
            _ = (d x y * r) * r ^ 4 := one_mul _
            _ ≤ v t * r ^ 4 := mul_le_mul_of_nonneg_right step.upper (pow_nonneg hr.le 4)
        exact hstep.trans hgood.le
      · exact ((hbad.trans herr_lt) |> lt_irrefl _).elim

end TaylorCover
end Sharp

/-! ## Reducing local trapping to prepared tuples (Seed/Trap/Prepared) -/

section Prepared

/-- Measure chord using differences to a center. -/
def centered (X : AV) (w : World) (c x y : X.pts) : ℝ :=
  letI := X.add
  X.toPV.chord w (c - x) (c - y)

/-- Section norm comparable to a multilinear probe on differences to a center. -/
def Comparable (X : AV) (n : ℕ) (w : World) (c : X.pts) (K : Amb) (s : ℝ)
    (g : X.pts → ℂ) : Prop :=
  letI := X.add
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (m : I → ℕ) (b : I → X.pts)
    (a : (I → X.ι) → ℂ),
    (∀ j, X.toPV.Rat K (b j)) ∧ (∀ i, a i ∈ K) ∧ (∀ i, w.v (a i) ≤ 1) ∧
    ∀ x : X.pts, s * probe X w m b a (c - x) ≤ fee X n 1 w g x ∧
      fee X n 1 w g x ≤ probe X w m b a (c - x)

/-- Separation estimate in our setting. -/
abbrev Sep (X : AV) (n : ℕ) (w : World) (c : X.pts) (s : ℝ)
    (f : Fin (SAV.AV.g X) → X.pts → ℂ) : Prop :=
  Separates w.v (meter X n 1 w) (centered X w c) s f

/-- Analytic conditions on the target tuple. -/
structure Prepared (X : AV) {F : Amb} {d : X.Defined F}
    (T : @Twist F X.pts X.add (X.auto d)) (n : ℕ) (V : Amb)
    {p : Nat.Primes} (e : Pad p) (s : ℝ) (h : Fin (SAV.AV.g X) → X.pts → ℂ) : Prop where
  sections : letI := X.add; ∀ j, h j ∈ sec X n 1 ∧
    Covariant (TwistH.actAll T) (V ⊔ padQ e) (h j) ∧
    ∀ x, fee X n 1 (.fin e) (h j) x ≤ 1
  probe : ∀ j, Comparable X n (.fin e) (T.ctr e) (V ⊔ ur e) s (h j)
  stable : ∀ f : Fin (SAV.AV.g X) → X.pts → ℂ, (∀ j, f j ∈ sec X n 1) →
    (∀ j x, fee X n 1 (.fin e) (f j - h j) x ≤ s) →
      Transverse X.toPV (n ^ 2 * 1) (fun j => geo X n 1 (f j)) ∧
      Sep X n (.fin e) (T.ctr e) s f

/-- Supply of prepared tuples with uniform constants. -/
def PreparedExists : Prop :=
  ∀ (X : AV) [X.Standard] [X.Algebraic] {F : Amb} [NumberField F] (d : X.Defined F),
    ∃ (C : ℕ) (s : ℝ), 0 < s ∧ s < 1 ∧ ∀ n : ℕ, 2 ≤ n →
      ∀ T : @Twist F X.pts X.add (X.auto d),
      @Twist.Killed F X.pts X.add (X.auto d) T n →
      ∀ V : Amb, F ≤ V →
      ∀ p, ResidueWide V p (n ^ C) →
      ∀ e : Pad p, ∃ h, Prepared X T n V e s h

private theorem sep_at {X : AV} {n : ℕ} {w : World} {c u v : X.pts} {s : ℝ}
    {f : Fin (SAV.AV.g X) → X.pts → ℂ}
    (sep : Sep X n w c s f) (hu : u ∈ zeros f) (hs : 0 < s)
    (hpos : 0 < centered X w c u v) (hnear : centered X w c u v ≤ s) :
    ∃ j, s * centered X w c u v ≤ fee X n 1 w (f j) v := by
  obtain ⟨j, hj⟩ := sep u v hpos hnear
  rw [hu j, map_zero, zero_mul] at hj
  exact ⟨j, (le_max_iff.mp hj).resolve_left (mul_pos hs hpos).not_ge⟩

private theorem unique {X : AV} {n : ℕ} {w : World} {c u v : X.pts} {s : ℝ}
    {f : Fin (SAV.AV.g X) → X.pts → ℂ}
    (sep : Sep X n w c s f) (hu : u ∈ zeros f) (hs : 0 < s)
    (hv : v ∈ zeros f) (hnear : centered X w c u v ≤ s) : v = u := by
  let _ := X.add
  by_contra hne
  have pos : 0 < centered X w c u v := by
    have hne' : c - u ≠ c - v := fun he => hne (by
      have := congrArg (c - ·) he; simpa using this.symm)
    exact (PVX.chord_nonneg X.toPV w _ _).lt_of_ne'
      (fun hz => hne' ((PVX.chord_eq_zero X.toPV w).mp hz))
  obtain ⟨j, hj⟩ := sep_at sep hu hs pos hnear
  rw [fee, hv j, map_zero, zero_mul] at hj
  exact (mul_pos hs pos).not_ge hj

private theorem fix {X : AV} {F V : Amb} [NumberField F] {d : X.Defined F}
    {T : @Twist F X.pts X.add (X.auto d)} {n : ℕ} {p : Nat.Primes} {e : Pad p}
    {u : X.pts} {s : ℝ} {f : Fin (SAV.AV.g X) → X.pts → ℂ}
    (sep : Sep X n (.fin e) (T.ctr e) s f)
    (hu : u ∈ zeros f) (hs : 0 < s) (sm : T.toAction.Smooth u) (hV : F ≤ V)
    (cov : ∀ j, Covariant (letI := X.add; TwistH.actAll T) V (f j))
    (g) (hi : g ∈ inertia e) (hg : Fixes g V)
    (hnear : letI := X.add; X.toPV.chord (.fin e) (T.ctr e - u) (X.toPV.act g (T.ctr e - u)) ≤ s) :
    Fixes g (letI := X.add; TwistH.field T V u) := by
  let _ := X.add
  let i : fixer F := ⟨g, Tr.Fixes.mono hg hV⟩
  refine (Tr.Action.Smooth.fixes_field_iff sm i).mpr ⟨hg, unique sep hu hs ?_ ?_⟩
  · intro j
    rw [← Tr.Twist.actAll_val T i, cov j i.val hg, hu j, map_zero]
  · have eq := Tr.Twist.sub_act T i (T.ctr e) u
    rw [T.defined_ctr e i (Tr.Fixes.mono hi le_sup_left)] at eq
    rw [centered, eq]
    exact hnear

private theorem distinguish [MetricKit] {X : AV} [X.Standard] [X.Algebraic]
    {n : ℕ} {w : World} [Ultra w.v] {V : Amb} {c u : X.pts} {s : ℝ}
    {f h : Fin (SAV.AV.g X) → X.pts → ℂ}
    (sep : Sep X n w c s f) (hu : u ∈ zeros f) (hs : 0 < s) (hs' : s < 1)
    (hprobe : ∀ j, Comparable X n w c V s (h j))
    (near : ∀ j x, fee X n 1 w (f j - h j) x ≤ s ^ 4)
    (y : X.pts) (h₁ : letI := X.add; s ^ 2 < X.toPV.chord w (c - u) y)
    (h₂ : letI := X.add; X.toPV.chord w (c - u) y ≤ s) :
    Distinguish X w V (s ^ 3) (letI := X.add; c - u) y := by
  let _ := X.add
  obtain ⟨v, rfl⟩ : ∃ v : X.pts, y = c - v := ⟨c - y, by simp⟩
  change s ^ 2 < centered X w c u v at h₁
  obtain ⟨j, hj⟩ := sep_at sep hu hs ((sq_nonneg s).trans_lt h₁) h₂
  obtain ⟨I, _, _, m, b, a, hb, ha, ha', cmp⟩ := hprobe j
  have near' x : w.v (f j x - h j x) * meter X n 1 w x ≤ s ^ 4 := near j x
  refine ⟨I, inferInstance, inferInstance, m, b, a, hb, ha, ha', ?_, ?_⟩
  · have small := near' u
    rw [hu j, zero_sub, w.v.map_neg] at small
    have hmul : s * probe X w m b a (c - u) ≤ s * s ^ 3 :=
      (cmp u).1.trans (small.trans_eq (by ring))
    exact le_of_mul_le_mul_left hmul hs
  · have hfv : s ^ 3 < fee X n 1 w (f j) v := by
      calc s ^ 3 = s * s ^ 2 := by ring
        _ < s * centered X w c u v := mul_lt_mul_of_pos_left h₁ hs
        _ ≤ fee X n 1 w (f j) v := hj
    have hmv := Adelic.AV.meter_pos X n 1 w v
    have htri : fee X n 1 w (f j) v ≤ max (s ^ 4) (probe X w m b a (c - v)) := by
      have h1 : fee X n 1 w (f j) v ≤
          max (w.v (f j v - h j v) * meter X n 1 w v) (fee X n 1 w (h j) v) := by
        rw [fee, fee, ← max_mul_of_nonneg _ _ hmv.le]
        refine mul_le_mul_of_nonneg_right ?_ hmv.le
        conv_lhs => rw [show f j v = (f j v - h j v) + h j v by ring]
        exact Ultra.na (v := w.v) _ _
      exact h1.trans (max_le_max (near' v) (cmp v).2)
    rcases lt_max_iff.mp (hfv.trans_le htri) with hbad | hgood
    · have : s ^ 4 < s ^ 3 := by nlinarith [pow_pos hs 3]
      exact (lt_asymm hbad this).elim
    · exact hgood

theorem of_prepared [MetricKit] (input : PreparedExists) : Trap.Theory where
  trap X _ F _ d := by
    let _ := X.add
    have : X.Algebraic := Tr.AV.algebraic' X d
    obtain ⟨B, s, hs, hs', prepare⟩ := input X d
    have hs32 : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
    have hs21 : s ^ 2 < s := by nlinarith [hs]
    obtain ⟨D, bound⟩ := diff_bound X d (pow_pos hs 3) hs32 hs21 hs'.le
    let C := max B ⌈D⌉₊
    obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (pow_pos hs 4)
      (show (2 : ℝ)⁻¹ < 1 by norm_num)
    refine ⟨C, r, fun n hn T ht V _ hV p hp e => ?_⟩
    have le : n ^ B ≤ n ^ C := Nat.pow_le_pow_right (by omega) (le_max_left ..)
    obtain ⟨h, prep⟩ := prepare n hn T ht V hV p (SecRam.residueWide_mono hp le_rfl le) e
    refine ⟨h, prep.sections, fun f mem cov near => ?_⟩
    have near' j x : fee X n 1 (.fin e) (f j - h j) x ≤ s ^ 4 := by
      refine (near j x).trans (le_trans ?_ hr.le)
      have : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
      gcongr
    have hs41 : s ^ 4 ≤ s := by
      calc s ^ 4 = s ^ 3 * s := by ring
        _ ≤ 1 * s := mul_le_mul_of_nonneg_right (pow_le_one₀ hs.le hs'.le) hs.le
        _ = s := one_mul s
    obtain ⟨trans, sep⟩ := prep.stable f mem (fun j x => (near' j x).trans hs41)
    refine ⟨trans, fun u hu sm _ => ?_⟩
    have dc : D ≤ C := (Nat.le_ceil D).trans (Nat.cast_le.mpr (le_max_right ..))
    refine (bound V (TwistH.field T V u) hV (Tr.Action.le_field T.toAction V u) p e
      (T.ctr e - u) ?_
      (fix sep hu hs sm hV cov)
      (distinguish sep hu hs hs' prep.probe near')).trans (by gcongr)
    exact (Tr.AV.auto_defined_of_le (X := X) (d := d)
      ((Tr.Action.base_le_field T.toAction V u).trans le_sup_left)).mp
      (Tr.Twist.Defined.sub_twist
        (Tr.Action.Defined.mono (T.defined_ctr e)
          ((show padQ e ≤ ur e from le_sup_left).trans le_sup_right))
        (Tr.Action.Defined.mono (Tr.Action.Smooth.defined_field sm V) le_sup_left))

end Prepared

end Conjectures.Bsd.ShaAvApproxP257S4SmallTrapAux.TrapMod
