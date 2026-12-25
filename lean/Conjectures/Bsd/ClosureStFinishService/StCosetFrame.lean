import Conjectures.Bsd.ClosureStFinishService.StDensity
import Conjectures.Bsd.ClosureStFinishService.StPnt
import Conjectures.Bsd.ClosureStFinishService.StHaar
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
Tape laws, triple/band killing, and excess propagation for
`Conjectures.Bsd.ClosureStFinishService`.

Ported from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0):
`OAI/NumberTheory/BSD/RADCOM/ST/Coset/{Tape,Exhaust,Approx,Frame}.lean`
and `OAI/NumberTheory/BSD/RADCOM/ST/Propagate.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.StFinishPropagate

open MeasureTheory Function Filter Topology Set
open scoped ENNReal Quaternion
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07 Conjectures.Bsd.SeedC08
open Conjectures.Bsd.RadcomSt
open Conjectures.Bsd.StFinishCore Conjectures.Bsd.StFinishDensity
open Conjectures.Bsd.StFinishPnt Conjectures.Bsd.StFinishHaar

/-! ### Tape laws and band killing -/

structure TapeLaws {G : QGroup} {L : Type*} [ValLat L] [OrderBot L]
    (w ρ : ℝ) (i : Intensity G) (K : Profile G → L) : Prop where
  width_pos : 0 < w
  ρ_pos : 0 < ρ
  bot : len (⊥ : L) = 0
  sup : ∀ P Q, K (P ⊔ Q) = K P ⊓ K Q
  lip : ∀ P Q, d1 (K P) (K Q) ≤ ρ * i.δ P Q
  frame : ∀ {B : Box} {P : Profile G}, B.mass = w → P ≤ B.profile →
    len (K P) = ρ * (w - i.m P)
  separate : ∀ {n : ℕ} (B : Fin n → Box),
    Pairwise (fun j k => (B j).band.Disj (B k).band) →
    (∑ j, (B j).mass = w) → ∀ x : L, (∀ j, x ≤ K (B j).profile) → x ≤ ⊥

namespace TapeLaws

variable {G : QGroup} {L : Type*} [ValLat L] [OrderBot L]
  {w ρ : ℝ} {i : Intensity G} {K : Profile G → L} (laws : TapeLaws w ρ i K)

include laws

lemma anti : Antitone K := by
  intro P Q h
  have e := laws.sup P Q
  rw [sup_eq_right.mpr h] at e
  exact e.trans_le inf_le_left

lemma total : len (K 0) = ρ * w := by
  let I : Band := default
  let B : Box := ⟨I, w / I.ell, (div_pos laws.width_pos I.ell_pos).le⟩
  have hw : B.mass = w := div_mul_cancel₀ _ I.ell_pos.ne'
  rw [laws.frame hw B.profile.nonneg, Intensity.m_zero, sub_zero]

lemma gap_div (P Q : Profile G) :
    gap (K P) (K Q) / ρ = len (K P) / ρ - len (K (P ⊔ Q)) / ρ := by
  rw [laws.sup, gap, sub_div]

lemma r_nonneg (P : Profile G) : 0 ≤ len (K P) / ρ :=
  div_nonneg (laws.bot.symm.trans_le (len_mono bot_le)) laws.ρ_pos.le

lemma r_zero : len (K 0) / ρ = w := by
  rw [laws.total, mul_div_cancel_left₀ _ laws.ρ_pos.ne']

lemma r_subadd (P Q S : Profile G) (hQ : P ≤ Q) (hS : P ≤ S) :
    len (K P) / ρ - len (K (Q ⊔ S)) / ρ ≤
      (len (K P) / ρ - len (K Q) / ρ) + (len (K P) / ρ - len (K S) / ρ) := by
  rw [laws.sup, ← sub_div, ← sub_div, ← sub_div, ← add_div]
  apply div_le_div_of_nonneg_right _ laws.ρ_pos.le
  linarith [len_val (K Q) (K S), len_mono (sup_le (laws.anti hQ) (laws.anti hS))]

lemma r_lip (P Q : Profile G) : |len (K P) / ρ - len (K Q) / ρ| ≤ i.δ P Q := by
  rw [← sub_div, abs_div, abs_of_pos laws.ρ_pos, div_le_iff₀' laws.ρ_pos]
  exact (abs_sub_le_d1 ..).trans (laws.lip ..)

end TapeLaws

private lemma many_inf {L : Type*} [ValLat L] (D : L) (c : ℝ) (n : ℕ) (X : Fin n → L)
    (h : ∀ i, gap D (X i) ≤ c) :
    ∃ Y, (∀ i, Y ≤ X i) ∧ gap D Y ≤ n * c := by
  induction n with
  | zero => exact ⟨D, fun i => Fin.elim0 i, by simp⟩
  | succ n ih =>
    obtain ⟨Y, hY, hgap⟩ := ih (fun i => X i.succ) (fun i => h i.succ)
    refine ⟨Y ⊓ X 0, Fin.cases inf_le_right (fun i => inf_le_of_left_le (hY i)), ?_⟩
    rw [Nat.cast_succ, add_mul, one_mul]
    exact le_trans (by simpa using gap_inf_le D D Y (X 0)) (add_le_add hgap (h 0))

private lemma triple_gap {L : Type*} [ValLat L] (A B C X Y : L) :
    gap ((A ⊔ B) ⊓ C) (X ⊓ Y) ≤ gap A X + gap B X + gap C Y :=
  (gap_inf_le ..).trans (add_le_add_left (by simpa using gap_sup_le A B X X) _)

private lemma thin_exhaust {L : Type*} [ValLat L] [OrderBot L] [Strict L]
    (D : L) (X : ℝ → ℝ → L)
    {ℓ W : ℝ} (hℓ : 0 < ℓ) (hW : 0 < W)
    (hsep : ∀ (n : ℕ) (r : ℝ), 0 < r → n * r = W →
      ∀ t : Fin n → ℝ, (∀ i j, i < j → t i + ℓ ≤ t j) →
      ∀ Y, (∀ i, Y ≤ X r (t i)) → Y ≤ ⊥)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ᶠ t in atTop, gap D (X r t) ≤ ε * r) :
    D = ⊥ := by
  refine le_bot_iff.mp <| le_of_gap (le_of_forall_pos_le_add fun δ hδ => ?_)
  have lim : Tendsto (fun n : ℕ => W / n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat W, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_pos hW (Nat.cast_pos.mpr hn)
  obtain ⟨n, hn, happ⟩ := ((eventually_gt_atTop 0).and
    (lim.eventually (h (δ / W) (div_pos hδ hW)))).exists
  let r := W / n
  have hr : 0 < r := by unfold r; positivity
  have hrw : (n : ℝ) * r = W := by unfold r; field_simp
  choose f hf hfℓ using fun s => (happ.and_eventually (eventually_ge_atTop (s + ℓ))).exists
  let t : ℕ → ℝ := Nat.rec (f 0) (fun _ x => f x)
  have hm : Monotone t := monotone_nat_of_le_succ fun i =>
    le_trans (le_add_of_nonneg_right hℓ.le) (hfℓ (t i))
  have ht (i : ℕ) : gap D (X r (t i)) ≤ δ / W * r := by
    cases i <;> exact hf _
  obtain ⟨Y, hY, hgap⟩ := many_inf D _ n (fun i => X r (t i)) (fun i => ht i)
  have ybot := le_bot_iff.mp (hsep n r hr hrw (fun i => t i)
    (fun i _ hij => (hfℓ (t i)).trans (hm (Nat.succ_le_of_lt hij))) Y hY)
  rw [← ybot, zero_add]
  refine hgap.trans_eq ?_
  rw [mul_left_comm, hrw, div_mul_cancel₀ _ hW.ne']

private lemma profile_taper {G : QGroup} {K S : Set (Z G)} (hK : IsCompact K) (hS : IsOpen S)
    (sub : K ⊆ S) {h : ℝ} (hh : 0 ≤ h) :
    ∃ P : Profile G, Continuous P ∧ (∀ z, P z ≤ h) ∧ tsupport P ⊆ S ∧ ∀ z ∈ K, P z = h := by
  let := isTopologicalGroup_Z G
  obtain ⟨b, h1, hc, hs, hr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hS sub
  let f : Z G → ℝ := fun z => h * b z
  have cont : Continuous f := continuous_const.mul b.continuous
  have bound (z) : f z ≤ h := mul_le_of_le_one_right hh (hr z).2
  have supp : support f ⊆ support b := fun z hz bz => hz (by simp [f, bz])
  let P : Profile G :=
    ⟨f, fun z => mul_nonneg hh (hr z).1, cont.measurable, Profile.bddAbove_of_le _ bound,
      HasCompactSupport.mono hc supp⟩
  exact ⟨P, cont, bound, (closure_mono supp).trans hs, fun z hz => by
    change h * b z = h
    rw [show b z = 1 from h1 hz, mul_one]⟩

private lemma box_le_cover {G : QGroup} (I : Band) (b d : Profile G)
    (cover : ∀ z ∈ I.strip, b z = 1 ∨ d z = 1) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    ((I.translate t).box r).profile ≤
      (b.rt (Z.tau t)).scale r ⊔ (d.rt (Z.tau t)).scale r := by
  intro z
  by_cases hz : z ∈ ((I.translate t).box r).strip
  · rw [Box.profile_of_mem _ hz, Band.h_box_of_nonneg _ hr.le, Profile.sup_apply,
      Profile.scale_apply_of_nonneg _ hr.le, Profile.scale_apply_of_nonneg _ hr.le,
      Profile.rt_apply, Profile.rt_apply]
    have h : z * (Z.tau t)⁻¹ ∈ I.strip := by
      change (z * (Z.tau t)⁻¹).t ∈ Ioo I.lo I.hi
      change z.t ∈ Ioo (I.lo + t) (I.hi + t) at hz
      rw [Z.t_mul, z_t_inv, z_tau_t]
      exact ⟨lt_sub_iff_add_lt.mpr hz.1, sub_lt_iff_lt_add.mpr hz.2⟩
    rcases cover _ h with e | e
    · rw [e, mul_one]; exact le_sup_left
    · rw [e, mul_one]; exact le_sup_right
  · exact (Box.profile_of_notMem _ hz).trans_le (Profile.nonneg _ _)

private lemma tape_exhaust {G : QGroup} {L : Type*} [ValLat L] [OrderBot L] [Strict L]
    {w ρ : ℝ} {i : Intensity G} {K : Profile G → L} (laws : TapeLaws w ρ i K)
    (D : L) (I : Band)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ᶠ t in atTop,
      gap D (K ((I.translate t).box r).profile) ≤ ε * r) :
    D = ⊥ := by
  refine thin_exhaust D (fun r t => K ((I.translate t).box r).profile)
    I.ell_pos (div_pos laws.width_pos I.ell_pos) ?_ h
  intro n r hr hnr t ht
  refine laws.separate (fun j => (I.translate (t j)).box r) ?_ ?_
  · intro a b hab
    rcases lt_or_gt_of_ne hab with hab | hba
    · left
      change I.hi + t a ≤ I.lo + t b
      linarith [show t a + (I.hi - I.lo) ≤ t b from ht a b hab]
    · right
      change I.hi + t b ≤ I.lo + t a
      linarith [show t b + (I.hi - I.lo) ≤ t a from ht b a hba]
  · simp [Box.mass, Band.ell, hr.le, ← mul_assoc, hnr]
    exact div_mul_cancel₀ w (sub_pos.mpr I.lo_lt_hi).ne'

lemma bandKill_of_cheap {B : EvalBase} {G : QGroup} {L : Type*} [ValLat L] [OrderBot L] [Strict L]
    {R : Rotation B G} {U : Ultrafilter ℝ} {w ρ : ℝ} {i : Intensity G} {K : Profile G → L}
    (laws : TapeLaws w ρ i K) (hU : U.toFilter ≤ atTop)
    (cheap : ∀ P : Profile G, Continuous P → ∀ b : Profile G, (∀ z, b z ≤ 1) →
      tsupport b ⊆ rotExcess R U w P → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ n in U.toFilter,
        len (K P) / ρ - len (K (P ⊔ (b.rt (Z.tau n)).scale h)) / ρ ≤ ε * h) :
    ∀ P : Profile G, Continuous P → (Z.t ⁻¹' Icc 0 1 ⊆ rotExcess R U w P) →
      len (K P) / ρ = 0 := by
  intro P hP cover
  have compact : IsCompact ((Z.t : Z G → ℝ) ⁻¹' Icc 0 1) := z_isCompact_t isCompact_Icc
  have ho := isOpen_rotExcess R U w hP
  obtain ⟨b, -, hb, sb, b1⟩ := profile_taper compact ho cover zero_le_one
  let I : Band := ⟨0, 0.5, by norm_num, by norm_num⟩
  have full : ∀ z ∈ I.strip, b z = 1 ∨ b z = 1 := fun z hz =>
    Or.inl (b1 z ⟨hz.1.le, hz.2.le.trans (by norm_num [I])⟩)
  have hbot : K P = ⊥ := by
    refine tape_exhaust laws (K P) I (fun ε hε => ?_)
    have hδ : 0 < ε / ρ / 3 := div_pos (div_pos hε laws.ρ_pos) (by norm_num)
    filter_upwards [self_mem_nhdsWithin, cheap P hP b hb sb _ hδ] with r hr gp
    refine Frequently.filter_mono ?_ hU
    apply Eventually.frequently
    filter_upwards [gp] with t hp
    have h1 := gap_anti_right (K P) (laws.anti (box_le_cover I b b full t hr))
    rw [laws.sup] at h1
    have h2 : gap (K P) (K ((b.rt (Z.tau t)).scale r) ⊓ K ((b.rt (Z.tau t)).scale r)) ≤
        gap (K P) (K ((b.rt (Z.tau t)).scale r)) +
        gap (K P) (K ((b.rt (Z.tau t)).scale r)) +
        gap (K P) (K ((b.rt (Z.tau t)).scale r)) := by
      have hg := triple_gap (K P) (K P) (K P) (K ((b.rt (Z.tau t)).scale r))
        (K ((b.rt (Z.tau t)).scale r))
      simpa only [sup_idem, inf_idem] using hg
    refine h1.trans (h2.trans ?_)
    rw [← div_le_div_iff_of_pos_right laws.ρ_pos, add_div, add_div, laws.gap_div]
    calc
      len (K P) / ρ - len (K (P ⊔ (b.rt (Z.tau t)).scale r)) / ρ +
          (len (K P) / ρ - len (K (P ⊔ (b.rt (Z.tau t)).scale r)) / ρ) +
          (len (K P) / ρ - len (K (P ⊔ (b.rt (Z.tau t)).scale r)) / ρ)
        ≤ ε / ρ / 3 * r + ε / ρ / 3 * r + ε / ρ / 3 * r := by linarith only [hp]
      _ = ε * r / ρ := by ring
  rw [hbot, laws.bot, zero_div]

/-! ### Propagation from one patch to the unit band -/

private def diff (U : Ultrafilter ℝ) : Ultrafilter ℝ := U.bind fun m => U.map (· - m)

private lemma diff_le {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop) : (diff U).toFilter ≤ atTop := by
  intro s hs
  change ∀ᶠ m in U.toFilter, ∀ᶠ n in U.toFilter, n - m ∈ s
  simp only [sub_eq_add_neg]
  exact .of_forall fun m => tendsto_atTop_add_const_right _ (-m) (show Tendsto id _ _ from hU) hs

private lemma vague_diff {B : EvalBase} {G : QGroup} (R : Rotation B G)
    {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop) :
    VagueTendsto (fun m => Measure.map (Z.tau m * ·) (rotSigma R U)) U (rotSigma R (diff U)) := by
  let := isTopologicalGroup_Z G
  have _ := rotSigma_isFiniteMeasureOnCompacts R U
  have _ := rotSigma_isFiniteMeasureOnCompacts R (diff U)
  intro f hc hk s hs
  obtain ⟨t, ht, htc, hts⟩ := exists_mem_nhds_isClosed_subset hs
  have hh : ∀ᶠ m in U.toFilter, ∀ᶠ n in U.toFilter, ∫ x, f x ∂(R.window (n - m)) ∈ t :=
    (rot_vague_sigma R logDensity_pWeight (diff_le hU) f hc hk) ht
  refine hh.mono fun m hm => hts (htc.mem_of_tendsto
    (vague_map (rot_vague_sigma R logDensity_pWeight hU)
      (Homeomorph.mulLeft (Z.tau m)).isProperMap f hc hk) ?_)
  refine hm.mono fun n hn => ?_
  dsimp only
  rwa [show Measure.map (Homeomorph.mulLeft (Z.tau m)) (R.window n) = R.window (n - m)
    from (rot_preserve_mul_window R m n).map_eq]

private lemma monoid_inv {G : QGroup} (M : Submonoid (Z G)) (hc : IsClosed (M : Set (Z G)))
    (ht : ∀ t, ∃ s ∈ M, Z.t s = t) {x : Z G} (hx : x ∈ M) : x⁻¹ ∈ M := by
  let := isTopologicalGroup_Z G
  obtain ⟨s, hs, hst⟩ := ht (-x.t)
  suffices (x * s)⁻¹ ∈ M by simpa using M.mul_mem hs this
  let e : G →* Z G :=
    { toFun := Z.mk 0
      map_one' := rfl
      map_mul' := fun _ _ => z_ext (zero_add _).symm rfl }
  have ce := hc.preimage (show Continuous e from continuous_z_mk continuous_const continuous_id)
  let g := (x * s).g
  have he : e g = x * s :=
    z_ext (by change (0 : ℝ) = (x * s).t; rw [Z.t_mul, hst, add_neg_cancel]) rfl
  rw [← he, ← map_inv]
  refine closure_minimal (s := range (g ^ · : ℕ → G)) ?_ ce ?_
  · rintro _ ⟨n, rfl⟩
    rw [mem_preimage, map_pow, he]
    exact M.pow_mem (M.mul_mem hx hs) n
  · rw [← closure_range_zpow_eq_pow]
    exact subset_closure ⟨-1, zpow_neg_one g⟩

private lemma saturated {B : EvalBase} {G : QGroup} (R : Rotation B G)
    (gen : ∀ U : Ultrafilter ℝ, U.toFilter ≤ atTop → ∀ H : Subgroup (Z G),
      IsClosed (H : Set (Z G)) → (rotSigma R U).support ⊆ H → H = ⊤)
    {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop)
    {O : Set (Z G)} (hop : IsOpen O) (hne : O.Nonempty)
    (step : ∀ s ∈ (rotSigma R U).support, ∀ x ∈ O, x * s ∈ O) (y : Z G) : y ∈ O := by
  let := isTopologicalGroup_Z G
  let M : Submonoid (Z G) :=
    { carrier := {s | ∀ x ∈ O, x * s ∈ O}
      one_mem' := fun _ hx => by rwa [mul_one]
      mul_mem' := fun ha hb x hx => by rw [← mul_assoc]; exact hb _ (ha x hx) }
  have hc : IsClosed (M : Set (Z G)) := by
    refine isClosed_iff_forall_filter.mpr ?_
    intro s f _ hfM hf x hx
    have hM : ∀ᶠ t in f, t ∈ M := le_principal_iff.mp hfM
    have ht : Tendsto (fun t => x * s / t) f (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x * s)).div' (show Tendsto id f (𝓝 s) from hf)
    obtain ⟨t, htM, hxt⟩ := (hM.and (ht.eventually (hop.mem_nhds hx))).exists
    simpa using htM _ hxt
  let H : Subgroup (Z G) :=
    { M with
      inv_mem' := monoid_inv M hc fun t => by
        obtain ⟨s, hs, rfl⟩ := support_time (rot_sigma_time R logDensity_pWeight hU) t
        exact ⟨s, step s hs, rfl⟩ }
  have eq := gen U hU H hc fun _ => step _
  obtain ⟨x, hx⟩ := hne
  have hm : x⁻¹ * y ∈ H := by rw [eq]; trivial
  simpa using (show x⁻¹ * y ∈ M from hm) x hx

private lemma gain {B : EvalBase} {G : QGroup} (R : Rotation B G)
    {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop) {x s : Z G}
    (hs : s ∈ (rotSigma R (diff U)).support) {b : Profile G}
    (hb : ∀ᶠ z in 𝓝 x, b z = 1) :
    ∃ W ∈ 𝓝 (x * s), ∃ c : ℝ, 0 < c ∧
      ∀ᶠ m in U.toFilter, ∀ z ∈ W, c ≤ ∫ y, (b.rt (Z.tau m)) (z / y) ∂(rotSigma R U) := by
  let := isTopologicalGroup_Z G
  have _ := rotSigma_isFiniteMeasureOnCompacts R U
  have _ := rotSigma_isFiniteMeasureOnCompacts R (diff U)
  have ht : Tendsto (fun p : Z G × Z G => p.1 / p.2) (𝓝 (x * s, s)) (𝓝 x) := by
    have hcont : Continuous (fun p : Z G × Z G => p.1 / p.2) := continuous_fst.div' continuous_snd
    simpa using hcont.tendsto (x * s, s)
  obtain ⟨W, hW, D, hD, he⟩ := mem_nhds_prod_iff.mp (ht.eventually hb)
  obtain ⟨K, hK, hKs, hKD⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hD)
  obtain ⟨c, hc, h⟩ := vague_near_support (vague_diff R hU) hs (mem_interior_iff_mem_nhds.mp hKs)
  refine ⟨W, hW, c, hc, h.mono fun m hm z hz => ?_⟩
  let e := Homeomorph.mulLeft (G := Z G) (Z.tau m)
  have hcpt := e.isCompact_preimage.mpr hK
  change _ ≤ Measure.map e (rotSigma R U) K at hm
  rw [Measure.map_apply e.continuous.measurable hK.measurableSet] at hm
  have ho : EqOn (fun y => (b.rt (Z.tau m)) (z / y)) (fun _ => 1) (e ⁻¹' K) := by
    intro y hy
    have hz' : b (z / (Z.tau m * y)) = 1 :=
      he (show (z, e y) ∈ W ×ˢ D from ⟨hz, interior_subset (hKD hy)⟩)
    simpa only [Profile.rt_apply, div_eq_mul_inv, mul_inv_rev, mul_assoc] using hz'
  refine le_trans ?_ (setIntegral_le_integral (s := e ⁻¹' K)
    (integrable_div_rotSigma R U ..) (.of_forall fun _ => b.nonneg _))
  rw [setIntegral_congr_fun hcpt.measurableSet ho, setIntegral_const, smul_eq_mul, mul_one]
  exact (ENNReal.ofReal_le_iff_le_toReal hcpt.measure_lt_top.ne).mp hm

private lemma sup_add {G : QGroup} (S b : Profile G) (h : ℝ) :
    ∀ᶠ m in atTop,
      S ⊔ (b.rt (Z.tau m)).scale h = S + (b.rt (Z.tau m)).scale h := by
  obtain ⟨L, hL⟩ := S.hasCompactSupport.bddAbove_image Z.continuous_t.continuousOn
  obtain ⟨l, hl⟩ := b.hasCompactSupport.bddBelow_image Z.continuous_t.continuousOn
  filter_upwards [eventually_gt_atTop (L - l)] with m hm
  apply Profile.ext
  intro z
  rw [Profile.sup_apply, Profile.add_apply]
  by_cases hz : S z = 0
  · rw [hz, zero_add, sup_of_le_right (Profile.nonneg ..)]
  have hb : b (z * (Z.tau m)⁻¹) = 0 := by
    by_contra h'
    have hzL : z.t ≤ L := hL ⟨_, subset_closure hz, rfl⟩
    have hz' : l ≤ (z * (Z.tau m)⁻¹).t := hl ⟨_, subset_closure h', rfl⟩
    simp only [Z.t_mul, z_t_inv, z_tau_t] at hz'
    exact hm.not_ge (by linarith)
  rw [Profile.scale_apply, Profile.rt_apply, hb, mul_zero, add_zero,
    sup_of_le_left (S.nonneg _)]

private def Subadd {G : QGroup} (r : Profile G → ℝ) : Prop :=
  ∀ P Q S, P ≤ Q → P ≤ S → r P - r (Q ⊔ S) ≤ (r P - r Q) + (r P - r S)

private def Reach {B : EvalBase} {G : QGroup} (R : Rotation B G)
    (U : Ultrafilter ℝ) (w : ℝ) (r : Profile G → ℝ) (P : Profile G) (W : Set (Z G)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Q, P ≤ Q ∧ Continuous Q.toFun ∧
    r P - r Q ≤ ε ∧ W ⊆ rotExcess R U w Q

private lemma reach_union {B : EvalBase} {G : QGroup} {R : Rotation B G}
    {U : Ultrafilter ℝ} {w : ℝ} {r : Profile G → ℝ} {P : Profile G} {W W' : Set (Z G)}
    (h : Reach R U w r P W) (h' : Reach R U w r P W') (subadd : Subadd r) :
    Reach R U w r P (W ∪ W') := by
  intro ε hε
  obtain ⟨Q, hQ, cQ, lQ, sQ⟩ := h _ (half_pos hε)
  obtain ⟨S, hS, cS, lS, sS⟩ := h' _ (half_pos hε)
  exact ⟨Q ⊔ S, le_sup_of_le_left hQ, cQ.sup cS,
    (subadd P Q S hQ hS).trans ((add_le_add lQ lS).trans_eq (add_halves ε)),
    union_subset (sQ.trans <| rotExcess_mono R le_sup_left)
      (sS.trans <| rotExcess_mono R le_sup_right)⟩

private lemma iter_step {B : EvalBase} {G : QGroup} (R : Rotation B G)
    {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop) {r : Profile G → ℝ}
    (subadd : Subadd r) (Q b : Profile G) (cQ : Continuous Q) (cb : Continuous b)
    {h d c : ℝ} (hh : 0 < h) (W : Set (Z G))
    (loss : ∀ᶠ m in U.toFilter, r Q - r (Q ⊔ (b.rt (Z.tau m)).scale h) ≤ d * h)
    (inc : ∀ᶠ m in U.toFilter, ∀ z ∈ W, c ≤ ∫ y, (b.rt (Z.tau m)) (z / y) ∂(rotSigma R U))
    (k : ℕ) :
    ∃ S, Q ≤ S ∧ Continuous S.toFun ∧ r Q - r S ≤ d * (k * h) ∧
      ∀ z ∈ W, k * h * c ≤ ∫ y, S (z / y) ∂(rotSigma R U) := by
  let := isTopologicalGroup_Z G
  induction k with
  | zero =>
    refine ⟨Q, le_rfl, cQ, by simp, fun z _ => ?_⟩
    rw [Nat.cast_zero, zero_mul, zero_mul]
    exact integral_nonneg fun _ => Q.nonneg _
  | succ k ih =>
    obtain ⟨S, hS, cS, lS, iS⟩ := ih
    obtain ⟨m, ⟨lm, im⟩, hm⟩ := ((loss.and inc).and ((sup_add S b h).filter_mono hU)).exists
    let t := (b.rt (Z.tau m)).scale h
    rw [Nat.cast_succ, add_mul, one_mul]
    refine ⟨S ⊔ t, le_sup_of_le_left hS,
      cS.sup (continuous_const.mul (cb.comp (continuous_id.mul continuous_const))), ?_, ?_⟩
    · have h' := subadd Q S (Q ⊔ t) hS le_sup_left
      rw [← sup_assoc, sup_of_le_left hS] at h'
      rw [mul_add]
      exact h'.trans (add_le_add lS lm)
    · intro z hz
      change S ⊔ t = S + t at hm
      simp only [hm, Profile.add_apply]
      rw [add_mul, integral_add (integrable_div_rotSigma R U ..) (integrable_div_rotSigma R U ..)]
      simp only [t, Profile.scale_apply_of_nonneg _ hh.le, integral_const_mul]
      exact add_le_add (iS z hz) (mul_le_mul_of_nonneg_left (im z hz) hh.le)

private lemma prop_step {B : EvalBase} {G : QGroup} (R : Rotation B G)
    {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop) {w : ℝ} (hw : 0 < w)
    {r : Profile G → ℝ} (subadd : Subadd r)
    (cheap : ∀ P : Profile G, Continuous P → ∀ b : Profile G, (∀ z, b z ≤ 1) →
      tsupport b ⊆ rotExcess R U w P → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ n in U.toFilter,
        r P - r (P ⊔ (b.rt (Z.tau n)).scale h) ≤ ε * h)
    {P : Profile G} {x s : Z G} (hs : s ∈ (rotSigma R (diff U)).support)
    {W : Set (Z G)} (hx : W ∈ 𝓝 x) (hr : Reach R U w r P W) :
    ∃ W' ∈ 𝓝 (x * s), Reach R U w r P W' := by
  let := isTopologicalGroup_Z G
  obtain ⟨K, hK, hxK, hKW⟩ := exists_compact_subset isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hx)
  obtain ⟨f, hf, hfc, hfw, hfr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    hK isOpen_interior hKW
  let b : Profile G := ⟨f, fun z => (hfr z).1, f.continuous.measurable,
    Profile.bddAbove_of_le 1 (fun z => (hfr z).2), hfc⟩
  have hb : ∀ᶠ z in 𝓝 x, b z = 1 :=
    mem_of_superset (mem_interior_iff_mem_nhds.mp hxK) fun _ hz => hf hz
  obtain ⟨W', hx', c, hc, inc⟩ := gain R hU hs hb
  refine ⟨W', hx', fun ε hε => ?_⟩
  obtain ⟨Q, hQ, cQ, lQ, sQ⟩ := hr _ (half_pos hε)
  obtain ⟨M, hM⟩ := exists_gt (w / c)
  have Mpos := lt_trans (div_pos hw hc) hM
  have loss := cheap Q cQ b (fun z => (hfr z).2)
    (hfw.trans (interior_subset.trans sQ)) _ (div_pos (half_pos hε) Mpos)
  have kpos : ∀ᶠ k : ℕ in atTop, (0 : ℝ) < k :=
    (eventually_gt_atTop 0).mono fun _ => Nat.cast_pos.mpr
  have ht : Tendsto (fun k : ℕ => M / k) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_const_div_atTop_nhds_zero_nat M, kpos.mono fun _ => div_pos Mpos⟩
  obtain ⟨k, hk, lossk⟩ := (kpos.and (ht.eventually loss)).exists
  obtain ⟨S, hS, cS, lS, iS⟩ := iter_step R hU subadd Q b cQ f.continuous (div_pos Mpos hk) W'
    lossk inc k
  rw [mul_div_cancel₀ _ hk.ne'] at lS iS
  rw [div_mul_cancel₀ _ Mpos.ne'] at lS
  exact ⟨S, hQ.trans hS, cS, by linarith only [lQ, lS],
    fun z hz => lt_of_lt_of_le ((div_lt_iff₀ hc).mp hM) (iS z hz)⟩

lemma generates {B : EvalBase} {G : QGroup} (R : Rotation B G)
    {a : Nat.Primes → ℤ} (tr : R.Trace a)
    (minimal : ∀ F : QGroup, (∀ p ω, (R.h p ω : ℍ) ∈ F) → G ≤ F)
    (coset : ∀ U : Ultrafilter ℝ, U.toFilter ≤ atTop → ∀ H : Subgroup (Z G),
      IsClosed (H : Set (Z G)) → (rotSigma R U).support ⊆ H → ∀ x, R.α x ∈ H) :
    ∀ U : Ultrafilter ℝ, U.toFilter ≤ atTop → ∀ H : Subgroup (Z G),
      IsClosed (H : Set (Z G)) → (rotSigma R U).support ⊆ H → H = ⊤ := by
  intro U hU H hH hsub
  have disp := coset U hU H hH hsub
  apply density hH
  · intro t
    obtain ⟨z, hz, rfl⟩ := support_time (rot_sigma_time R logDensity_pWeight hU) t
    exact ⟨z, hsub hz, rfl⟩
  · exact fun F hF => minimal F fun p ω => hF _ (disp ⟨p, ω⟩)
  · refine mem_of_superset (show B.good ∈ cofinite from B.cofinite) fun p hp => ?_
    let q : B.good := ⟨p, hp⟩
    obtain ⟨ω⟩ : Nonempty (B.Ω q) := (B.μ q).nonempty_of_neZero
    exact ⟨_, disp ⟨q, ω⟩, rfl, a p, tr q ω⟩

lemma propagate {B : EvalBase} {G : QGroup} (R : Rotation B G)
    (gen : ∀ U : Ultrafilter ℝ, U.toFilter ≤ atTop → ∀ H : Subgroup (Z G),
      IsClosed (H : Set (Z G)) → (rotSigma R U).support ⊆ H → H = ⊤)
    {U : Ultrafilter ℝ} (hU : U.toFilter ≤ atTop) {w : ℝ} (hw : 0 < w)
    {r : Profile G → ℝ} (nonneg : ∀ P, 0 ≤ r P)
    (subadd : ∀ P Q S, P ≤ Q → P ≤ S → r P - r (Q ⊔ S) ≤ (r P - r Q) + (r P - r S))
    (cheap : ∀ P : Profile G, Continuous P → ∀ b : Profile G, (∀ z, b z ≤ 1) →
      tsupport b ⊆ rotExcess R U w P → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ n in U.toFilter,
        r P - r (P ⊔ (b.rt (Z.tau n)).scale h) ≤ ε * h)
    (kill : ∀ P : Profile G, Continuous P →
      (Z.t ⁻¹' Icc 0 1 ⊆ rotExcess R U w P) → r P = 0) :
    ∀ P : Profile G, Continuous P → (rotExcess R U w P).Nonempty → r P = 0 := by
  intro P hc hne
  let O := {z : Z G | ∃ W ∈ 𝓝 z, Reach R U w r P W}
  have base (W) (hW : W ⊆ rotExcess R U w P) : Reach R U w r P W :=
    fun _ hε => ⟨P, le_rfl, hc, (sub_self _).trans_le hε.le, hW⟩
  have all (z : Z G) : z ∈ O := by
    refine saturated R gen (diff_le hU) ?_ ?_ ?_ z
    · refine isOpen_iff_mem_nhds.mpr ?_
      rintro x ⟨W, hx, hr⟩
      exact mem_of_superset (eventually_eventually_nhds.mpr hx) fun _ hy => ⟨W, hy, hr⟩
    · obtain ⟨x, hx⟩ := hne
      exact ⟨x, _, (isOpen_rotExcess R U w hc).mem_nhds hx, base _ Subset.rfl⟩
    · rintro s hs x ⟨W, hx, hr⟩
      exact prop_step R hU hw subadd cheap hs hx hr
  have band : Reach R U w r P (Z.t ⁻¹' Icc 0 1) := by
    have hband : IsCompact (Z.t ⁻¹' Icc 0 1 : Set (Z G)) := z_isCompact_t isCompact_Icc
    refine hband.induction_on ?_ ?_ ?_ ?_
    · exact base _ (empty_subset _)
    · intro W W' h hr ε hε
      obtain ⟨Q, hQ, cQ, lQ, sQ⟩ := hr ε hε
      exact ⟨Q, hQ, cQ, lQ, h.trans sQ⟩
    · exact fun _ _ h h' => reach_union h h' subadd
    · intro x _
      obtain ⟨W, hx, hr⟩ := all x
      exact ⟨W, mem_nhdsWithin_of_mem_nhds hx, hr⟩
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) (nonneg P)
  obtain ⟨Q, _, cQ, lQ, sQ⟩ := band ε hε
  rwa [kill Q cQ sQ, sub_zero] at lQ

end Conjectures.Bsd.StFinishPropagate
