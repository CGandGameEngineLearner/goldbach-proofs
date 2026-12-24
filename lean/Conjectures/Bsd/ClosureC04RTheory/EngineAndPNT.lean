import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC06Faithful

/-!
Self-contained maximal rank engine theorem (`EngineThm.{1, 0}`) and prime-window
lower bound (`windows_pWeight`, from Mathlib `Chebyshev.tendsto_theta_div_atTop`).

Adapted from `ClosureC04FirstEngineThm.lean` and `ClosureStPntLogdensityPweight.lean`,
originally from `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0):
`OAI/NumberTheory/BSD/RADCOM/C04/First/{Engine,EngineThm,EngineProof}.lean`,
`C04/Slot/BoxPartition.lean`, and `ST/{LogDensity,PNT}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.C04RTheoryEngine

open Filter Topology Real Set
open Conjectures.Bsd.SeedC04
open Conjectures.Bsd.SeedC07

/-! ## 1. Maximal rank engine (`C04/First/Engine`, `EngineProof`, `BoxPartition`) -/

universe u v

structure Places (V : Type v) (Color : Type) where
  P : V → ℝ
  price : V → ℝ
  step : V → Color → Color

section Defs

variable {V : Type v} {Color : Type} [Fintype Color]
variable (pl : Places V Color)

def Windows : Prop :=
  ∀ (a b : Color) (L U r : ℝ), L < U → r < (U - L) / Fintype.card Color →
    ∀ᶠ X : ℝ in atTop, ∃ s : Finset V,
      (∀ v ∈ s, pl.step v a = b ∧ pl.P v ∈ Set.Icc (X + L) (X + U)) ∧
      r ≤ ∑ v ∈ s, pl.price v

def Match (v : V) (T : Box) (a : Color) (B : Box) (b : Color) : Prop :=
  T.band.translate (-pl.P v) ≤ B.band ∧ T.h < B.h ∧ pl.step v a = b

variable {L : Type u} [SemilatticeSup L] [OrderBot L]
variable (ρ w : ℝ) (len : L → ℝ) (packet : Box → Color → L)

def Pays {ι : Type} [Fintype ι] (B : ι → Box) (b : ι → Color) : Prop :=
  ∃ h₀ : ℝ, 0 < h₀ ∧ ∃ C K : ℝ,
    ∀ (T : Box) (a : Color), T.h < h₀ →
      ∀ (s : Finset V) (H : V → ℝ),
        (∀ v ∈ s, ∃ i, Match pl v T a (B i) (b i) ∧ H v = (B i).h) →
        let X := Finset.univ.sup fun i => packet (B i) (b i)
        let R := len (packet T a ⊔ X) - len X
        R * T.band.nuLo * (∑ v ∈ s, (H v - T.h) * pl.price v) ≤
          K + T.band.nuLo * (w * R + C * T.mass * (T.band.ell + T.h * Real.log (2 / T.band.ell)))

def Period (P : ℝ) : Prop :=
  ∀ (x : ℝ) {κ : Type} [Fintype κ] (f : κ → Band),
    Band.Partition x (x + P) f →
    ρ * (Fintype.card Color * w) ≤
      len (Finset.univ.sup fun p : κ × Color => packet ((f p.1).box (w / P)) p.2)

structure Paid (pl : Places V Color) (ρ w : ℝ) (len : L → ℝ) (packet : Box → Color → L) : Prop where
  rho_nonneg : 0 ≤ ρ
  width_pos : 0 < w
  bot : len ⊥ = 0
  mono : Monotone len
  diminishing (x y z : L) : x ≤ y → len (z ⊔ y) - len y ≤ len (z ⊔ x) - len x
  bound (x : L) : len x ≤ ρ * (Fintype.card Color * w)
  packet_le (B : Box) (a : Color) : len (packet B a) ≤ ρ * B.mass
  periods (r : ℝ) : ∃ P, r ≤ P ∧ Period ρ w len packet P
  pays {ι : Type} [Fintype ι] (B : ι → Box) (b : ι → Color) : Pays pl w len packet B b

def Full (ρ w : ℝ) (len : L → ℝ) (packet : Box → Color → L) : Prop :=
  ∀ {ι : Type} [Fintype ι] (B : ι → Box) (b : ι → Color),
    Pairwise (fun i j => b i = b j → (B i).band.Disj (B j).band) →
    len (Finset.univ.sup fun i => packet (B i) (b i)) =
      ρ * min (Fintype.card Color * w) (∑ i, (B i).mass)

end Defs

private lemma band_lo_add_ell (I : Band) : I.lo + I.ell = I.hi := by simp [Band.ell]

private lemma band_ell_lt_one (I : Band) : I.ell < 1 := I.ell_le.trans_lt (by norm_num)

private lemma band_disj_mono {I J I' J' : Band} (h : I.Disj J) (g : I' ≤ I) (g' : J' ≤ J) :
    I'.Disj J' := by
  rcases h with h | h
  · exact Or.inl (by linarith [g.2, g'.1])
  · exact Or.inr (by linarith [g'.2, g.1])

private lemma ioc_subset_biUnion_ioc (n : ℕ) (x : ℕ → ℝ) :
    Set.Ioc (x 0) (x n) ⊆ ⋃ i ∈ Finset.range n, Set.Ioc (x i) (x (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro y hy
    rcases le_or_gt y (x n) with hyn | hyn
    · obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp (ih ⟨hy.1, hyn⟩)
      exact Set.mem_iUnion₂.mpr
        ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)), hyi⟩
    · exact Set.mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), ⟨hyn, hy.2⟩⟩

private lemma partition_chain {n : ℕ} (x : ℕ → ℝ) (hx : Monotone x) {f : Fin n → Band}
    (lo : ∀ i, (f i).lo = x i) (hi : ∀ i, (f i).hi = x (i.val + 1)) :
    Band.Partition (x 0) (x n) f := by
  constructor
  · intro i j h
    rw [Band.Disj, lo, lo, hi, hi]
    rcases lt_or_gt_of_ne h with h | h
    · exact Or.inl (hx h)
    · exact Or.inr (hx h)
  · refine Set.Subset.antisymm (Set.iUnion_subset fun i => ?_) ?_
    · rw [Band.oc, lo, hi]
      exact Set.Ioc_subset_Ioc (hx (Nat.zero_le _)) (hx i.isLt)
    · refine (ioc_subset_biUnion_ioc n x).trans (Set.iUnion₂_subset fun i hi' => ?_)
      let j : Fin n := ⟨i, Finset.mem_range.mp hi'⟩
      refine Set.Subset.trans ?_ (Set.subset_iUnion _ j)
      rw [Band.oc, lo, hi]

private lemma partition_uniform (a : ℝ) (n : ℕ) {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 0.54) :
    Band.Partition a (a + n * δ) (fun i : Fin n => Band.ofEll (a + i.val * δ) δ hd hs) := by
  have mono : Monotone (fun i : ℕ => a + i * δ) := by
    intro i j h; dsimp; gcongr
  simpa using partition_chain (fun i : ℕ => a + i * δ) mono
    (f := fun i : Fin n => Band.ofEll (a + i.val * δ) δ hd hs)
    (fun _ => rfl) (fun _ => by simp [add_mul, add_assoc])

private lemma exists_partition_uniform {a b δ : ℝ} (hab : δ ≤ b - a)
    (hd : 0 < δ) (hs : δ ≤ 0.54) :
    ∃ (n : ℕ) (f : Fin n → Band) (e : ℝ),
      Band.Partition a b f ∧ δ / 2 < e ∧ e ≤ δ ∧
      (∀ i, (f i).ell = e) ∧ (∀ i, a ≤ (f i).lo) ∧ (∑ i, (f i).ell = b - a) := by
  let n := ⌈(b - a) / δ⌉₊
  have hdiv : 0 < (b - a) / δ := div_pos (hd.trans_le hab) hd
  have hn : (0 : ℝ) < n := hdiv.trans_le (Nat.le_ceil _)
  let e := (b - a) / n
  have elo : δ / 2 < e := by
    have h : (n : ℝ) - 1 < (b - a) / δ := sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hdiv.le)
    rw [lt_div_iff₀ hd] at h
    exact (lt_div_iff₀ hn).mpr (by linarith only [hab, h])
  have ehi : e ≤ δ := (div_le_iff₀' hn).mpr ((div_le_iff₀ hd).mp (Nat.le_ceil _))
  have eq : a + n * e = b := by rw [← eq_sub_iff_add_eq']; exact mul_div_cancel₀ _ hn.ne'
  have he_pos : 0 < e := (half_pos hd).trans elo
  have he_le : e ≤ 0.54 := ehi.trans hs
  let f : Fin n → Band := fun i => Band.ofEll (a + i.val * e) e he_pos he_le
  have p : Band.Partition a b f := by rw [← eq]; exact partition_uniform a n he_pos he_le
  refine ⟨n, f, e, p, elo, ehi, fun _ => Band.ell_ofEll .., fun i => ?_, ?_⟩
  · change a ≤ a + (i.val : ℝ) * e
    have hmul : 0 ≤ (i.val : ℝ) * e := mul_nonneg (Nat.cast_nonneg _) he_pos.le
    linarith
  · simp only [f, Band.ell_ofEll, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    linarith

section EngineProof

variable {V : Type v} {Color : Type} [Fintype Color] [Nonempty Color]
  {pl : Places V Color} {ι : Type} [Fintype ι]

private def score (B : Box) (h : ℝ) : ℝ :=
  max (B.h - h) 0 * max (B.band.ell - 2 * h) 0

private lemma score_zero (B : Box) : score B 0 = B.mass := by
  simp [score, Box.mass, B.band.ell_pos.le]

private lemma continuous_score (B : Box) : Continuous (score B) := by
  unfold score; fun_prop

private lemma score_bound (hw : Windows pl) (B : Box) (a b : Color) {h : ℝ} (hh : 0 < h) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (T : Box), T.h = h → T.band.ell ≤ h → T.band.lo = x →
      ∃ s : Finset V, (∀ v ∈ s, Match pl v T a B b) ∧
        score B h / (Fintype.card Color : ℝ) ≤ ∑ v ∈ s, (B.h - T.h) * pl.price v := by
  rcases le_or_gt B.h h with bh | bh
  · exact Eventually.of_forall fun _ _ _ _ _ => ⟨∅, by simp, by simp [score, bh]⟩
  rcases le_or_gt B.band.ell (2 * h) with be | be
  · exact Eventually.of_forall fun _ _ _ _ _ => ⟨∅, by simp, by simp [score, be]⟩
  have hd : 0 < (Fintype.card Color : ℝ) := by positivity
  filter_upwards [hw a b (h - B.band.hi) (-B.band.lo)
    ((B.band.ell - 2 * h) / (Fintype.card Color : ℝ))
    (by linarith [band_lo_add_ell B.band])
    ((div_lt_div_iff_of_pos_right hd).mpr (by linarith [band_lo_add_ell B.band]))]
    with x hx T th te tx
  obtain ⟨s, hs, hs'⟩ := hx
  refine ⟨s, fun v hv => ?_, ?_⟩
  · obtain ⟨hst, vl, vr⟩ := hs v hv
    refine ⟨?_, th ▸ bh, hst⟩
    rw [Band.le_def, Band.lo_translate, Band.hi_translate]
    constructor <;> linarith [band_lo_add_ell T.band]
  · rw [score, max_eq_left (sub_nonneg.mpr bh.le), max_eq_left (sub_nonneg.mpr be.le),
      ← Finset.mul_sum, th, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hs' (sub_nonneg.mpr bh.le)

private lemma total_score_bound (hw : Windows pl) {B : ι → Box} {b : ι → Color}
    (hdis : Pairwise (fun i j => b i = b j → (B i).band.Disj (B j).band))
    {h : ℝ} (hh : 0 < h) :
    ∀ᶠ x : ℝ in atTop,
      ∀ (T : Box), T.h = h → T.band.ell ≤ h → T.band.lo = x → ∀ (a : Color),
      ∃ (s : Finset V) (H : V → ℝ),
        (∀ v ∈ s, ∃ i, Match pl v T a (B i) (b i) ∧ H v = (B i).h) ∧
        ∑ i, score (B i) h / (Fintype.card Color : ℝ) ≤
          ∑ v ∈ s, (H v - T.h) * pl.price v := by
  classical
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr fun i =>
    score_bound hw (B i) a (b i) hh] with x hx T th te tx a
  choose s hs hs' using fun i => hx a i T th te tx
  have uniq {v i j} (hi : v ∈ s i) (hj : v ∈ s j) : i = j := by
    by_contra hne
    have pi := hs _ _ hi; have pj := hs _ _ hj
    exact Band.not_disj_self _ (band_disj_mono (hdis hne (pi.2.2.symm.trans pj.2.2)) pi.1 pj.1)
  let H (v : V) := if h : ∃ i, v ∈ s i then (B h.choose).h else 0
  have hH {i v} (hi : v ∈ s i) : H v = (B i).h := by
    have h : ∃ i, v ∈ s i := ⟨_, hi⟩
    unfold H; rw [dite_eq_left h, uniq h.choose_spec hi]
  refine ⟨Finset.univ.biUnion s, H, ?_, ?_⟩
  · intro v hv
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hv
    exact ⟨i, hs _ _ hi, hH hi⟩
  · rw [Finset.sum_biUnion fun _ _ _ _ hne =>
      Finset.disjoint_left.mpr fun _ hi hj => hne (uniq hi hj)]
    exact Finset.sum_le_sum fun i _ => (hs' i).trans_eq
      (Finset.sum_congr rfl fun v hv => by rw [hH hv])

private def err (C h : ℝ) : ℝ := h + |C| * (h + h * log (4 / h))

private lemma err_zero (C : ℝ) : err C 0 = 0 := by simp [err]

private lemma continuous_err (C : ℝ) : Continuous (err C) := by
  have heq : err C = fun h => h + |C| * (h + (h * log 4 - h * log h)) := by
    ext h
    by_cases hh : h = 0
    · simp [hh, err]
    rw [err, log_div (by norm_num) hh, mul_sub]
  rw [heq]
  exact continuous_id.add (continuous_const.mul (continuous_id.add
    ((continuous_id.mul continuous_const).sub continuous_mul_log)))

private lemma err_bound (C : ℝ) (T : Box) (hh : 0 < T.h)
    (hle : T.band.ell ≤ T.h) (hge : T.h / 2 ≤ T.band.ell) :
    C * (T.band.ell + T.h * log (2 / T.band.ell)) ≤ err C T.h - T.h := by
  have el := T.band.ell_pos
  have log_nonneg : 0 ≤ log (2 / T.band.ell) :=
    Real.log_nonneg ((le_div_iff₀ el).mpr (by linarith [band_ell_lt_one T.band]))
  rw [err, add_sub_cancel_left]
  gcongr ?_ * (?_ + _ * log ?_)
  · exact le_abs_self _
  · exact (div_le_div_iff₀ el hh).mpr (by linarith)

variable {L : Type u} [SemilatticeSup L] [OrderBot L]
  {ρ w : ℝ} {len : L → ℝ} {packet : Box → Color → L}

private lemma gain_bound (hp : Paid pl ρ w len packet) (hw : Windows pl)
    {B : ι → Box} {b : ι → Color}
    (hdis : Pairwise (fun i j => b i = b j → (B i).band.Disj (B j).band)) :
    ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ h, 0 < h → h < h₀ →
      ∀ᶠ x : ℝ in atTop,
        ∀ (T : Box), T.h = h → T.band.ell ≤ h → h / 2 ≤ T.band.ell → T.band.lo = x → ∀ (a : Color),
        let X := Finset.univ.sup fun i => packet (B i) (b i)
        (len (packet T a ⊔ X) - len X) * ((∑ i, score (B i) h / (Fintype.card Color : ℝ)) - w)
          ≤ T.mass * err C h := by
  obtain ⟨h₀, hh₀, C, K, hpays⟩ := hp.pays B b
  refine ⟨C, h₀, hh₀, fun h hh hh' => ?_⟩
  filter_upwards [total_score_bound hw hdis hh,
    tendsto_exp_atTop.eventually (eventually_ge_atTop (K / (h * (h * (h / 2)))))]
    with x hx hx' T th hle hge tx a X
  obtain ⟨s, H, hm, hsum⟩ := hx T th hle tx a
  subst x h
  let R := len (packet T a ⊔ X) - len X
  have hR : 0 ≤ R := sub_nonneg.mpr (hp.mono le_sup_right)
  have hK : K ≤ T.band.nuLo * (T.h * T.mass) := by
    have h1 : K ≤ Real.exp T.band.lo * (T.h * (T.h * (T.h / 2))) :=
      (div_le_iff₀ (by positivity)).mp hx'
    have h2 : T.h * (T.h / 2) ≤ T.mass :=
      mul_le_mul_of_nonneg_left hge T.h_nonneg
    exact h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h2 T.h_nonneg) T.band.nuLo_pos.le)
  change R * _ ≤ _
  apply (mul_le_mul_iff_right₀ T.band.nuLo_pos).mp
  have H₁ := hpays T a hh' s H hm
  change R * _ * _ ≤ _ + T.band.nuLo * (w * R + _) at H₁
  have H₂ := mul_le_mul_of_nonneg_left hsum (mul_nonneg hR T.band.nuLo_pos.le)
  have H₃ := mul_le_mul_of_nonneg_left (err_bound C T hh hle hge)
    (mul_nonneg T.band.nuLo_pos.le T.mass_nonneg)
  linear_combination H₁ + H₂ + H₃ + hK

omit [Fintype ι] [Nonempty Color] in
private lemma gain_sup (hp : Paid pl ρ w len packet) (X : L) (z : ι → L) (s : Finset ι) :
    len (s.sup z ⊔ X) - len X ≤ ∑ i ∈ s, (len (z i ⊔ X) - len X) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, sup_assoc, Finset.sum_insert hi]
    linarith [hp.diminishing X (s.sup z ⊔ X) (z i) le_sup_right]

private lemma saturate (hp : Paid pl ρ w len packet) (hw : Windows pl)
    {B : ι → Box} {b : ι → Color}
    (hdis : Pairwise (fun i j => b i = b j → (B i).band.Disj (B j).band))
    (hmass : (Fintype.card Color : ℝ) * w < ∑ i, (B i).mass) :
    len (Finset.univ.sup fun i => packet (B i) (b i)) =
      ρ * ((Fintype.card Color : ℝ) * w) := by
  let X := Finset.univ.sup fun i => packet (B i) (b i)
  refine (hp.bound X).antisymm ?_
  by_contra! hx
  let R := ρ * ((Fintype.card Color : ℝ) * w) - len X
  have hR : 0 < R := sub_pos.mpr hx
  obtain ⟨C, h₀, hh₀, hg⟩ := gain_bound hp hw hdis
  let rate := fun h => (∑ i, score (B i) h / (Fintype.card Color : ℝ)) - w
  have hr : 0 < rate 0 := by
    simpa [rate, score_zero, div_eq_mul_inv, ← Finset.sum_mul] using
      (lt_div_iff₀' (by positivity : 0 < (Fintype.card Color : ℝ))).mpr hmass
  have cr : Continuous rate :=
    (continuous_finsetSum _ fun _ _ => (continuous_score _).div_const _).sub continuous_const
  have hf : ∀ᶠ h in 𝓝 (0 : ℝ), h < h₀ ∧ h ≤ 0.54 ∧ 0 < rate h ∧
      (Fintype.card Color : ℝ) * w * err C h < R * rate h :=
    (gt_mem_nhds hh₀).and ((ge_mem_nhds (by norm_num)).and
      ((cr.continuousAt.eventually (lt_mem_nhds hr)).and (Tendsto.eventually_lt
        (continuous_const.mul (continuous_err C)).continuousAt
        (continuous_const.mul cr).continuousAt
        (by simpa [err_zero] using mul_pos hR hr))))
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (1 : ℝ)).and
      ((tendsto_const_nhds (x := w)).div_atTop tendsto_id |>.eventually hf))
  obtain ⟨P, hP, per⟩ := hp.periods P₀
  let h := w / P
  obtain ⟨P1, hh', hh'', hr', hr''⟩ := hP₀ P hP
  have P0 := zero_lt_one.trans_le P1
  have hh : 0 < h := div_pos hp.width_pos P0
  obtain ⟨x, hg'⟩ := eventually_atTop.1 (hg h hh hh')
  have hd : h ≤ x + P - x := hh''.trans (by linarith)
  obtain ⟨n, f, e, part, e₁, e₂, fe, hlo, hsum_ell⟩ := exists_partition_uniform hd hh hh''
  let z : Fin n × Color → L := fun p => packet ((f p.1).box h) p.2
  apply hr''.not_ge
  have hR' : R ≤ ∑ p, (len (z p ⊔ X) - len X) :=
    le_trans (sub_le_sub ((per x f part).ge.trans (hp.mono le_sup_left)) le_rfl)
      (gain_sup hp X z _)
  calc
    R * rate h ≤ (∑ p, (len (z p ⊔ X) - len X)) * rate h :=
      mul_le_mul_of_nonneg_right hR' hr'.le
    _ ≤ (∑ p : Fin n × Color, ((f p.1).box h).mass) * err C h := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_le_sum
      rintro ⟨i, a⟩ -
      exact hg' _ (hlo i) _ (Band.h_box_of_nonneg _ hh.le) ((fe i).trans_le e₂)
        (e₁.le.trans_eq (fe i).symm) rfl a
    _ = (Fintype.card Color : ℝ) * w * err C h := by
      simp only [Fintype.sum_prod_type, Box.mass, Band.h_box_of_nonneg _ hh.le,
        Band.band_box, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [hsum_ell, add_sub_cancel_left,
        mul_left_comm h, show h * P = w from div_mul_cancel₀ w P0.ne']

private lemma filler (B : ι → Box) {m : ℝ} (hm : 0 ≤ m) :
    ∃ T : Box, (∀ i, (B i).band.Disj T.band) ∧ T.mass = m := by
  obtain ⟨x, hx⟩ := (Set.finite_range (fun i => (B i).band.hi)).bddAbove
  let I := Band.ofEll x 0.54 (by norm_num) le_rfl
  exact ⟨⟨I, m / I.ell, div_nonneg hm I.ell_pos.le⟩,
    fun i => Or.inl (hx ⟨i, rfl⟩), div_mul_cancel₀ _ I.ell_pos.ne'⟩

theorem paid_full (hw : Windows pl) (hp : Paid pl ρ w len packet) :
    Full ρ w len packet := by
  intro ι _ B b hdis
  let m := ∑ i, (B i).mass
  rcases lt_or_ge ((Fintype.card Color : ℝ) * w) m with hm | hm
  · rw [min_eq_left hm.le]
    exact saturate hp hw hdis hm
  rw [min_eq_right hm]
  let z := fun i => packet (B i) (b i)
  let X := Finset.univ.sup z
  apply le_antisymm
  · have hgs := gain_sup hp ⊥ z Finset.univ
    simp only [hp.bot, sup_bot_eq, sub_zero] at hgs
    rw [Finset.mul_sum]
    exact hgs.trans (Finset.sum_le_sum fun _ _ => hp.packet_le ..)
  apply le_of_tendsto (show Tendsto (fun e => ρ * (m - e)) (𝓝[>] 0) (𝓝 (ρ * m)) from by
    have he : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((tendsto_const_nhds (x := m)).sub he).const_mul ρ)
  filter_upwards [self_mem_nhdsWithin] with e (he : 0 < e)
  obtain ⟨T, disT, massT⟩ := filler B (show 0 ≤ (Fintype.card Color : ℝ) * w - m + e by linarith)
  obtain ⟨a⟩ := ‹Nonempty Color›
  let B' := fun i : Option ι => i.elim T B
  let b' := fun i : Option ι => i.elim a b
  have hdis' : Pairwise (fun i j => b' i = b' j → (B' i).band.Disj (B' j).band) := by
    rintro (_ | i) (_ | j) hne hg
    · contradiction
    · exact (disT j).symm
    · exact disT i
    · exact hdis (fun heq => hne (congrArg some heq)) hg
  have hm' : (Fintype.card Color : ℝ) * w < ∑ i, (B' i).mass := by
    rw [Fintype.sum_option]; change _ < T.mass + m; linarith
  have fill : ρ * ((Fintype.card Color : ℝ) * w) ≤ len (packet T a ⊔ X) := by
    rw [← saturate hp hw hdis' hm']
    apply hp.mono; apply Finset.sup_le
    rintro (_ | i) -
    · exact le_sup_left
    · exact (Finset.le_sup (f := z) (Finset.mem_univ i)).trans le_sup_right
  have last := hp.diminishing ⊥ X (packet T a) bot_le
  rw [sup_bot_eq, hp.bot, sub_zero] at last
  have gain := last.trans (hp.packet_le ..)
  rw [massT] at gain
  change ρ * (m - e) ≤ len X
  linear_combination gain + fill

end EngineProof

/-! ## 2. Elementary prime-window lower bound from `Chebyshev.tendsto_theta_div_atTop` -/

open Classical in
def logWindow (n : ℝ) (s : Set ℝ) : Finset Nat.Primes :=
  if hs : ∃ b : ℝ, ∀ x ∈ s, x ≤ b then
    (Finset.Ioc 0 ⌊Real.exp (n + Classical.choose hs)⌋₊).filterMap
      (fun m => if hm : ∃ hmp : Nat.Prime m, logPrime ⟨m, hmp⟩ - n ∈ s
        then some (⟨m, hm.choose⟩ : Nat.Primes) else none)
      (by
        intro a b c ha hb
        by_cases h1 : ∃ hmp : Nat.Prime a, logPrime ⟨a, hmp⟩ - n ∈ s
        · rw [dite_eq_left h1] at ha
          by_cases h2 : ∃ hmp : Nat.Prime b, logPrime ⟨b, hmp⟩ - n ∈ s
          · rw [dite_eq_left h2] at hb
            have ea : (⟨a, h1.choose⟩ : Nat.Primes) = c := Option.some.inj (Option.mem_def.mp ha)
            have eb : (⟨b, h2.choose⟩ : Nat.Primes) = c := Option.some.inj (Option.mem_def.mp hb)
            exact congrArg Subtype.val (ea.trans eb.symm)
          · rw [dite_eq_right h2] at hb; simp at hb
        · rw [dite_eq_right h1] at ha; simp at ha)
  else ∅

open Classical in
theorem mem_logWindow {n : ℝ} {s : Set ℝ} {p : Nat.Primes} (hs : BddAbove s) :
    p ∈ logWindow n s ↔ logPrime p - n ∈ s := by
  have hs' : ∃ b : ℝ, ∀ x ∈ s, x ≤ b := by
    obtain ⟨b, hb⟩ := hs; exact ⟨b, fun x hx => hb hx⟩
  rw [logWindow, dite_eq_left hs', Finset.mem_filterMap]
  constructor
  · rintro ⟨m, _, hm⟩
    by_cases h : ∃ hmp : Nat.Prime m, logPrime ⟨m, hmp⟩ - n ∈ s
    · rw [dite_eq_left h] at hm
      have hp : (⟨m, h.choose⟩ : Nat.Primes) = p := Option.some.inj (Option.mem_def.mp hm)
      exact hp ▸ h.choose_spec
    · rw [dite_eq_right h] at hm; simp at hm
  · intro hmem
    have hle : Real.log p.val ≤ n + Classical.choose hs' := by
      have : Real.log p.val - n ≤ Classical.choose hs' := (Classical.choose_spec hs') _ hmem
      linarith
    refine ⟨p.val, Finset.mem_Ioc.mpr ⟨p.property.pos,
      (Nat.le_floor_iff (Real.exp_pos _).le).mpr
        ((Real.log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp hle)⟩, ?_⟩
    rw [dite_eq_left ⟨p.property, hmem⟩]
    exact Option.mem_def.mpr (congrArg some (Subtype.ext rfl))

private lemma mem_logWindow_Ioc_iff {n a b : ℝ} {p : Nat.Primes} :
    p ∈ logWindow n (Ioc a b) ↔ a < Real.log p.val - n ∧ Real.log p.val - n ≤ b := by
  rw [mem_logWindow bddAbove_Ioc, mem_Ioc, logPrime]

private lemma theta_sub_eq_sum_logWindow (n a b : ℝ) (hab : a ≤ b) :
    Chebyshev.theta (Real.exp (n + b)) - Chebyshev.theta (Real.exp (n + a)) =
      ∑ p ∈ logWindow n (Ioc a b), Real.log p.val := by
  have hxy : Real.exp (n + a) ≤ Real.exp (n + b) := Real.exp_le_exp.mpr (by linarith)
  have hfl : ⌊Real.exp (n + a)⌋₊ ≤ ⌊Real.exp (n + b)⌋₊ := Nat.floor_mono hxy
  have hsub :
      (Finset.Ioc 0 ⌊Real.exp (n + a)⌋₊).filter Nat.Prime ⊆
        (Finset.Ioc 0 ⌊Real.exp (n + b)⌋₊).filter Nat.Prime :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hfl)
  rw [Chebyshev.theta, Chebyshev.theta, ← Finset.sum_sdiff_eq_sub hsub]
  refine (Finset.sum_bij (fun (p : Nat.Primes) _ ↦ (p.val : ℕ)) ?_ ?_ ?_ ?_).symm
  · intro p hp
    rw [mem_logWindow_Ioc_iff] at hp
    have hpos : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    have h1 : Real.exp (n + a) < (p.val : ℝ) :=
      (Real.lt_log_iff_exp_lt hpos).mp (by linarith [hp.1])
    have h2 : (p.val : ℝ) ≤ Real.exp (n + b) :=
      (Real.log_le_iff_le_exp hpos).mp (by linarith [hp.2])
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨p.property.pos, (Nat.le_floor_iff (Real.exp_pos _).le).mpr h2⟩,
       p.property⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc, not_and]
    intro hle _
    exact not_lt_of_ge hle.2 ((Nat.floor_lt (Real.exp_pos _).le).mpr h1)
  · intro _ _ _ _ heq; exact Subtype.ext heq
  · intro q hq
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_filter,
      Finset.mem_Ioc] at hq
    let p : Nat.Primes := ⟨q, hq.1.2⟩
    refine ⟨p, ?_, rfl⟩
    rw [mem_logWindow_Ioc_iff]
    have hgt : ⌊Real.exp (n + a)⌋₊ < q := by
      by_contra hle; exact hq.2 ⟨⟨hq.1.1.1, not_lt.mp hle⟩, hq.1.2⟩
    have hpos : (0 : ℝ) < q := by exact_mod_cast hq.1.2.pos
    exact ⟨by linarith [(Real.lt_log_iff_exp_lt hpos).mpr ((Nat.floor_lt (Real.exp_pos _).le).mp hgt)],
           by linarith [(Real.log_le_iff_le_exp hpos).mpr ((Nat.le_floor_iff (Real.exp_pos _).le).mp hq.1.1.2)]⟩
  · intro _ _; rfl

private lemma tendsto_theta_window (a b : ℝ) :
    Tendsto (fun n : ℝ ↦ (Chebyshev.theta (Real.exp (n + b)) - Chebyshev.theta (Real.exp (n + a))) / Real.exp n)
      atTop (𝓝 (Real.exp b - Real.exp a)) := by
  have hlim (c : ℝ) :
      Tendsto (fun n : ℝ ↦ (Chebyshev.theta (Real.exp (n + c)) / Real.exp (n + c)) * Real.exp c)
        atTop (𝓝 (Real.exp c)) := by
    have hshift : Tendsto (fun n : ℝ ↦ Real.exp (n + c)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
    simpa only [one_mul, Function.comp_def] using
      (Chebyshev.tendsto_theta_div_atTop.comp hshift).mul_const (Real.exp c)
  refine ((hlim b).sub (hlim a)).congr fun n ↦ ?_
  rw [Real.exp_add n b, Real.exp_add n a]
  have hn : Real.exp n ≠ 0 := Real.exp_ne_zero n
  have ha : Real.exp a ≠ 0 := Real.exp_ne_zero a
  have hb : Real.exp b ≠ 0 := Real.exp_ne_zero b
  field_simp

private lemma eventually_sum_pWeight_Icc_ge {L U r : ℝ} (hLU : L < U) (hr : r < U - L) :
    ∀ᶠ X : ℝ in atTop, r ≤ ∑ p ∈ logWindow X (Icc L U), pWeight p := by
  have hdiff : 0 < U - L := sub_pos.mpr hLU
  have hgap : 0 < U - L - r := sub_pos.mpr hr
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((U - L) * r / (U - L - r)))
  have hN1 : (1 : ℝ) < N := lt_of_le_of_lt (le_max_left ..) hN
  have hNr : (U - L) * r / (U - L - r) < N := lt_of_le_of_lt (le_max_right ..) hN
  have hNpos : 0 < N := Nat.pos_of_ne_zero fun h0 => by subst h0; norm_num at hN1
  have hNposR : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  let δ : ℝ := (U - L) / N
  have hδpos : 0 < δ := div_pos hdiff hNposR
  let a (k : ℕ) : ℝ := L + k * δ
  have ha_lt (k : ℕ) : a k < a (k + 1) := by
    dsimp [a]; push_cast; linarith
  have ha_end : a N = U := by
    dsimp [a, δ]; rw [mul_div_cancel₀ _ hNposR.ne']; ring
  have hstep_lim (k : ℕ) :
      Tendsto (fun X : ℝ ↦ Real.exp (-(a (k + 1))) *
        ((Chebyshev.theta (Real.exp (X + a (k + 1))) - Chebyshev.theta (Real.exp (X + a k))) / Real.exp X))
        atTop (𝓝 (1 - Real.exp (-δ))) := by
    have := (tendsto_theta_window (a k) (a (k + 1))).const_mul (Real.exp (-(a (k + 1))))
    convert this using 1
    have : a (k + 1) = a k + δ := by dsimp [a]; push_cast; ring
    rw [mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ← Real.exp_add, this]
    congr 2; ring
  have hsum_lim :
      Tendsto (fun X : ℝ ↦ ∑ k ∈ Finset.range N, Real.exp (-(a (k + 1))) *
        ((Chebyshev.theta (Real.exp (X + a (k + 1))) - Chebyshev.theta (Real.exp (X + a k))) / Real.exp X))
        atTop (𝓝 ((N : ℝ) * (1 - Real.exp (-δ)))) := by
    simpa [Finset.sum_const, nsmul_eq_mul, mul_sub] using
      tendsto_finsetSum (Finset.range N) fun k _ => hstep_lim k
  have hbound_r : r < (N : ℝ) * (1 - Real.exp (-δ)) := by
    have hexp : Real.exp (-δ) ≤ 1 / (1 + δ) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp δ])
    have h1 : δ / (1 + δ) ≤ 1 - Real.exp (-δ) := by
      have : 1 - 1 / (1 + δ) = δ / (1 + δ) := by field_simp; ring
      linarith
    have h2 : (U - L) / (1 + δ) ≤ (N : ℝ) * (1 - Real.exp (-δ)) := by
      calc (U - L) / (1 + δ) = (N : ℝ) * (δ / (1 + δ)) := by
            dsimp [δ]; field_simp
        _ ≤ (N : ℝ) * (1 - Real.exp (-δ)) := mul_le_mul_of_nonneg_left h1 hNposR.le
    have h3 : r < (U - L) / (1 + δ) := by
      rw [lt_div_iff₀ (by linarith)]
      have hmul : (U - L) * r < (N : ℝ) * (U - L - r) := (div_lt_iff₀ hgap).mp hNr
      have : r * δ = (U - L) * r / N := by dsimp [δ]; ring
      have : r * δ < U - L - r := by
        rw [this, div_lt_iff₀ hNposR]; linarith
      linarith
    exact h3.trans_le h2
  filter_upwards [hsum_lim.eventually (le_mem_nhds hbound_r)] with X hX
  refine hX.trans ?_
  have hsub_disj : Pairwise fun (i : ℕ) (j : ℕ) =>
      Disjoint (logWindow X (Ioc (a i) (a (i + 1)))) (logWindow X (Ioc (a j) (a (j + 1)))) := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun p hi hj => ?_
    rw [mem_logWindow bddAbove_Ioc] at hi hj
    rcases lt_or_gt_of_ne hij with h | h
    · have : a (i + 1) ≤ a j := by
        dsimp [a]; push_cast; have : (i + 1 : ℝ) ≤ j := by exact_mod_cast h
        nlinarith
      linarith [hi.2, hj.1]
    · have : a (j + 1) ≤ a i := by
        dsimp [a]; push_cast; have : (j + 1 : ℝ) ≤ i := by exact_mod_cast h
        nlinarith
      linarith [hj.2, hi.1]
  have hsub_in : (Finset.range N).biUnion (fun k => logWindow X (Ioc (a k) (a (k + 1)))) ⊆
      logWindow X (Icc L U) := by
    intro p hp
    obtain ⟨k, hk, hpk⟩ := Finset.mem_biUnion.mp hp
    rw [mem_logWindow bddAbove_Ioc] at hpk
    rw [mem_logWindow bddAbove_Icc]
    have hkl : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hku : (k + 1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    constructor
    · have : L ≤ a k := by dsimp [a]; nlinarith
      linarith [hpk.1]
    · have : a (k + 1) ≤ U := by rw [← ha_end]; dsimp [a]; push_cast; nlinarith
      linarith [hpk.2]
  calc ∑ k ∈ Finset.range N, Real.exp (-(a (k + 1))) *
        ((Chebyshev.theta (Real.exp (X + a (k + 1))) - Chebyshev.theta (Real.exp (X + a k))) / Real.exp X)
      ≤ ∑ k ∈ Finset.range N, ∑ p ∈ logWindow X (Ioc (a k) (a (k + 1))), pWeight p := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [theta_sub_eq_sum_logWindow X (a k) (a (k + 1)) (ha_lt k).le,
          Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_le_sum fun p hp => ?_
        rw [mem_logWindow bddAbove_Ioc] at hp
        have hpos : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
        have hlogp_pos : 0 ≤ Real.log p.val := Real.log_nonneg (by exact_mod_cast p.property.one_le)
        have hle : Real.log p.val ≤ X + a (k + 1) := by unfold logPrime at hp; linarith [hp.2]
        have hple : (p.val : ℝ) ≤ Real.exp (X + a (k + 1)) := (Real.log_le_iff_le_exp hpos).mp hle
        rw [pWeight, show Real.exp (-(a (k + 1))) * (Real.log p.val / Real.exp X) =
          Real.log p.val / Real.exp (X + a (k + 1)) by
            rw [Real.exp_add, Real.exp_neg]; field_simp]
        exact div_le_div_of_nonneg_left hlogp_pos hpos hple
    _ = ∑ p ∈ (Finset.range N).biUnion (fun k => logWindow X (Ioc (a k) (a (k + 1)))), pWeight p := by
        rw [Finset.sum_biUnion fun i _ j _ hij => hsub_disj hij]
    _ ≤ ∑ p ∈ logWindow X (Icc L U), pWeight p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_in fun p _ _ => (pWeight_pos p).le

open Classical in
def pPlaces (P : GoodSet) : Places Nat.Primes Unit where
  P := logPrime
  price p := if p ∈ P then pWeight p else 0
  step _ := id

theorem windows_pPlaces (P : GoodSet) : Windows (pPlaces P) := by
  intro _ _ L U r hLU hr
  have hr' : r < U - L := by simpa using hr
  have hbad : {p : Nat.Primes | p ∉ P}.Finite := P.eventually_mem
  have hev_good : ∀ᶠ X : ℝ in atTop, ∀ p ∈ logWindow X (Icc L U), p ∈ P := by
    have hM' : ∀ᶠ X : ℝ in atTop, ∀ p ∈ hbad.toFinset, X + L > logPrime p := by
      refine Filter.eventually_all_finset hbad.toFinset |>.mpr fun p _ => ?_
      filter_upwards [eventually_ge_atTop (logPrime p - L + 1)] with X hX
      linarith
    filter_upwards [hM'] with X hX p hp
    by_contra hn
    have hmem : p ∈ hbad.toFinset := hbad.mem_toFinset.mpr hn
    rw [mem_logWindow bddAbove_Icc] at hp
    linarith [hX p hmem, hp.1]
  filter_upwards [eventually_sum_pWeight_Icc_ge hLU hr', hev_good] with X hsum hgood
  refine ⟨logWindow X (Icc L U), fun p hp => ⟨rfl, ?_⟩, ?_⟩
  · rw [mem_logWindow bddAbove_Icc] at hp
    change X + L ≤ logPrime p ∧ logPrime p ≤ X + U
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  · refine hsum.trans_eq (Finset.sum_congr rfl fun p hp => ?_)
    simp [pPlaces, hgood p hp]

end Conjectures.Bsd.C04RTheoryEngine
