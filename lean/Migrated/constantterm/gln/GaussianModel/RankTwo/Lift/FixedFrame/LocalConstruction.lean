import GaussianModel.RankTwo.Lift.FixedFrame.SolutionMultiplicities
import GaussianModel.RankTwo.Heights.Frames.BalancedSystems

set_option maxHeartbeats 2000000
noncomputable section
namespace RankTwoForms.Lift.Fixed
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass ValuedField Heights
open Set (subset_union_left subset_union_right union_subset union_subset_union)
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

private theorem relaxRelation {K : Lin} [Tensor K] [ValuedField K] {P : Type}
    {v : Weight P} {θ ξ ε μ : ℝ} {R : K.Sub Unit} {N : Space K P}
    (t : N.Tight v R θ ξ μ) (h : ξ ≤ ε) : N.IsRel v R ε μ := by
  have hr := t.valid.rank_pos.le
  exact ⟨t.valid, t.on_sites,
    t.exc_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl h) t.pos.2.2) hr),
    t.share_le.trans (mul_le_mul_of_nonneg_right h hr)⟩

theorem Based.more {F G : Form 𝓛} {O k l D s} (h : Based F O (k * l)) (g : G.Is D s) (d : Disjoint F.sites G.sites := by sites) :
    Based (F * G) O (k * (l * ⟨D, s⟩)) := mul_assoc k l _ ▸ h.mul g d

variable (𝓛) in
structure Early (p : MultiplicityParameters) (n : ℕ) where
  a : Fin n → Fin 2 → ℝ
  s : Fin n → Multiset Member
  b : Option (Fin n) → Fin 2 → ℝ
  Z : Option (Fin n) → Form 𝓛
  z : Option (Fin n) → Kind E
  half : Bool → Form 𝓛
  t : Bool → Kind E
  C : Form 𝓛
  c : Kind E
  (K κ : ℝ)
  R : Option (Fin n) → E.Sub Unit
  U : Set Site
  countable : U.Countable
  numbers : 0 < κ ∧ 0 < K ∧ 2 * (p.B + 2) ≤ p.τ ^ 2 * K
  a_mem (k i) : a k i ∈ Set.Icc 0 p.B
  b_mem (k i) : b k i ∈ Set.Icc 0 p.B
  trivial : Z none = 1 ∧ b none = 0
  is_Z (k) : (Z k).Is (z k).D (z k).s ∧ (Z k).sites ⊆ U
  is_half (i) : (half i).Is (t i).D (t i).s
  is_C : C.Is c.D c.s
  disjoint : Disjoint (half true).sites (half false).sites ∧ Disjoint U (half true * half false).sites ∧ Disjoint (U ∪ (half true * half false).sites) C.sites
  rel (k) : (half true * half false * Z k).HasRel (R k) (p.τ ^ 2) ((b k 0 + 2) * (b k 1 + 2) * κ)
  fits (k) : Heights.Fits S j (p.τ ^ 2 / 2) ((b k 0 + (2 + K)) * (b k 1 + (2 + K)) * κ) (half true * half false * Z k * C).whole

namespace Early
variable {p : MultiplicityParameters} {n : ℕ} (𝓔 : Early 𝓛 p n) {Θ L : ℝ} {U : Set Site}

abbrev T : Form 𝓛 := 𝓔.half true * 𝓔.half false

abbrev kind : Kind E := 𝓔.t true * 𝓔.t false

abbrev sites : Set Site := 𝓔.U ∪ 𝓔.T.sites ∪ 𝓔.C.sites

theorem is_T : 𝓔.T.Is 𝓔.kind.D 𝓔.kind.s := (𝓔.is_half true).mul (𝓔.is_half false) 𝓔.disjoint.1
private theorem sites_countable : 𝓔.sites.Countable := (𝓔.countable.union 𝓔.is_T.1.countable).union 𝓔.is_C.1.countable
def FramesBalancedAt (u : MainLog) : Prop := ∀ k, ((𝓔.T * 𝓔.Z k).space u).toSample₂.BalancedAt 𝓛.Q.w (p.ε * p.θ) (p.τ ^ 2) ((𝓔.b k 0 + 2) * (𝓔.b k 1 + 2) * 𝓔.κ) ∧
  ((𝓔.T * 𝓔.Z k * 𝓔.C).space u).toSample₂.BalancedAt 𝓛.Q.w (p.ε * p.θ) (p.τ ^ 2) ((𝓔.b k 0 + (2 + 𝓔.K)) * (𝓔.b k 1 + (2 + 𝓔.K)) * 𝓔.κ)
private theorem tz_subset (k) : (𝓔.T * 𝓔.Z k).sites ⊆ 𝓔.U ∪ 𝓔.T.sites := union_subset subset_union_right ((𝓔.is_Z k).2.trans subset_union_left)
theorem exists_faithful (𝒲 : Window 𝓛 p.Λ Θ (p.ε * p.θ) (p.τ ^ 2)) {O : Form 𝓛} (o : O.Valid) (d : Disjoint 𝓔.sites O.sites) (v : U.Countable)
    (h : ∀ k, 𝒲.Tamed 3 (degree 2 (𝓔.b k)) (𝓔.T * 𝓔.Z k * O)) (h' : 𝒲.Tamed 3 (fun _ => 𝓔.K) (O * 𝓔.C)) :
    ∃ (W : _) (Q : Set Site), Q.Countable ∧ Disjoint (𝓔.sites ∪ U) Q ∧ 𝓛.neutral W ∧ On (O.sites ∪ Q) W ∧ W ≤ O.N ∧ ∀ u 𝒦, 𝒲.At u 𝒦 → 𝓔.FramesBalancedAt u →
      rk W = (1 - p.τ) * (𝒲.κ 3 / 𝓔.κ) * O.rank ∧ ∀ k, ∀ θ ≥ p.θ, ∀ G : Space _ _, G.IsConst → Disjoint (𝓔.sites ∪ O.sites ∪ Q) G.sites →
        Faithful ((𝓔.T * 𝓔.Z k).space u) (O.space u * G) 𝓛.Q.w (𝓛.emb u (𝓔.R k)) (𝓛.emb u W ⊓ G.source) θ (p.Λ₁ * 𝒲.κ 3) (10 * p.τ * θ * (p.Λ₁ * 𝒲.κ 3)) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩, _, _, lK⟩ := And.intro p.outer (And.intro p.inner 𝓔.numbers)
  have t := 𝓔.is_T.1; have c := 𝓔.is_C.1; have tz (k) := 𝓔.disjoint.2.1.symm.mono_right (𝓔.is_Z k).2; have tzo (k) := d.mono_left ((𝓔.tz_subset k).trans subset_union_left); have tzc (k) := 𝓔.disjoint.2.2.mono_left (𝓔.tz_subset k)
  have ⟨_, _, _, _⟩ : 0 < 𝒲.κ 3 ∧ 0 < O.rank ∧ p.τ ≤ 1 / 9 ∧ 0 < 1 - p.τ := ⟨𝒲.κ_pos (by simp), o.rank_pos, by linarith, by linarith⟩
  choose R r tight _ using fun k => (h k).exists_rel 0
  have f (k) : (𝓔.T * 𝓔.Z k).Valid ∧ 0 < (𝓔.b k 0 + 2) * (𝓔.b k 1 + 2) :=
    ⟨t.mul (𝓔.is_Z k).1.1 (tz k), by have := (𝓔.b_mem k 0).1; have := (𝓔.b_mem k 1).1; positivity⟩
  obtain ⟨δ, small, δ₀⟩ := ((Filter.eventually_all.2 fun k => eventually_small ((1 - p.τ) * (𝒲.κ 3 / 𝓔.κ) * O.rank *
    ((𝓔.b k 0 + 2) * (𝓔.b k 1 + 2) * 𝓔.κ * (𝓔.T * 𝓔.Z k).rank * p.τ)) (by have := (f k).2; have := (f k).1.rank_pos; positivity)).and self_mem_nhdsWithin).exists
  obtain ⟨W, Q, q, dQ, w, oW, l, e, hall⟩ := exists_spectator (U := 𝓔.sites ∪ U) o R (𝓔.sites_countable.union v) (le_min (by positivity) (rk_nonneg _))
    (min_le_right ((1 - p.τ) * (𝒲.κ 3 / 𝓔.κ) * O.rank) _) δ₀
  refine ⟨W, Q, q, dQ.mono_left subset_union_right, w, oW, l, fun u 𝒦 at₁ at₂ => ?_⟩
  have le (k) : 𝓛.emb u (R k) ≤ ((𝓔.T * 𝓔.Z k).space u * O.space u).source := Form.space_mul (𝓔.T * 𝓔.Z k) O u ▸ (𝓛.emb u).mono (r k).le
  replace tight (k) := Form.space_mul (𝓔.T * 𝓔.Z k) O u ▸ tight k at₁
  have key (k) := by
    obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨f, _⟩, -, _⟩ := And.intro (𝓔.b_mem k 0) (And.intro (𝓔.b_mem k 1) (And.intro (f k) (𝓔.is_Z k)))
    have g := f.mul c (tzc k)
    have r' := (g.exists_rel (𝓔.fits k) (by positivity) (by linarith) (by positivity) 0).choose_spec.1
    exact le_hallLen (ρ := 𝒲.κ 3 / 𝓔.κ) (at₂ k).1 (Form.space_mul _ 𝓔.C u ▸ Space.Tight.mk (r'.space g u) (at₂ k).2 ⟨by positivity, by positivity, by positivity⟩)
      (by
        rw [two_mul, ← Form.space_mul]
        refine (h'.balanced at₁).raise ?_
        have : (1 - p.τ ^ 2) * ((𝓔.b k 0 + (2 + 𝓔.K)) * (𝓔.b k 1 + (2 + 𝓔.K))) ≤ 𝓔.K * 𝓔.K := by
          have : 0 ≤ 1 - p.τ ^ 2 := by linarith
          grw [show 𝓔.b k 0 + (2 + 𝓔.K) ≤ (1 + p.τ ^ 2 / 2) * 𝓔.K by linarith, show 𝓔.b k 1 + (2 + 𝓔.K) ≤ (1 + p.τ ^ 2 / 2) * 𝓔.K by linarith]
          linarith [show 0 ≤ (3 * p.τ ^ 4 + p.τ ^ 6) * 𝓔.K ^ 2 by positivity]
        grw [← this]
        exact le_of_eq (by field_simp))
      (tight k).1 (le k) (f.space u) (o.space u) (c.space u) (tzo k) ((tzc k).union_left (d.symm.mono_right subset_union_right)) ⟨by positivity, ‹_›, ‹_›, by positivity, by positivity, by positivity⟩
  rw [min_eq_left (by simpa using (key none).1)] at e hall
  refine ⟨e, fun k θ m G γ dG => ?_⟩
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨f, _⟩, -, _⟩ := And.intro (𝓔.b_mem k 0) (And.intro (𝓔.b_mem k 1) (And.intro (f k) (𝓔.is_Z k))); have fo : Disjoint (𝓔.T * 𝓔.Z k).sites (O.sites ∪ Q) := (tzo k).union_right (dQ.mono_left ((((𝓔.tz_subset k).trans subset_union_left).trans subset_union_left).trans subset_union_right)); have dgo : Disjoint G.sites (O.sites ∪ Q) := dG.symm.mono_right (union_subset_union subset_union_right (Set.Subset.refl _))
  refine faithful ((𝓔.rel k).space f u) (tight k) (le k) (o.space u) γ ((𝓛.emb u).mono l) ⟨tzo k, dG.mono_left ((union_subset_union ((𝓔.tz_subset k).trans subset_union_left) (Set.Subset.refl _)).trans subset_union_left), On.compl ((𝓛.emb u).on oW) (fo.union_left dgo)⟩ ((Emb.rk_eq ..).trans e) ?_
    ⟨by nlinarith, ‹_›, ‹_›, by positivity, ?_, ?_⟩
  · have := (key k).2.trans (hall u k ((𝓔.T * 𝓔.Z k).space u).source _ (On.compl (f.space u).source_on fo.symm) (by positivity))
    grw [(small k).2] at this
    simp only [Form.space_rank] at this ⊢
    linarith
  · grw [degree_mul, show 1 - p.τ ≤ 1 by linarith]
    exact le_of_eq (by field_simp)
  · rw [degree_mul]; gcongr; nlinarith

theorem exists_complement (v : U.Countable) : ∃ (X : _) (Q : Set Site), Q.Countable ∧ Disjoint (𝓔.T.sites ∪ U) Q ∧ 𝓛.neutral X ∧ On (𝓔.T.sites ∪ Q) X ∧ X ≤ 𝓔.T.N ∧
    ∀ u, 𝓔.FramesBalancedAt u → (4 - 8 * p.τ ^ 2) * (𝓔.κ * 𝓔.T.rank) ≤ rk X ∧
      len (lat (𝓛.emb u X) ⊓ (sub (𝓛.emb u (𝓔.R none)) ⊔ ball p.θ)) (ball p.θ) ≤ p.ε / 4 * p.θ * (𝓔.κ * 𝓔.T.rank) := by
  obtain ⟨⟨-, _, -, -, -, -, -, _, -⟩, _, -⟩ := And.intro p.outer 𝓔.numbers
  have t := 𝓔.is_T.1
  have _ := t.rank_pos
  have r := 𝓔.rel none
  rw [𝓔.trivial.1, mul_one] at r
  obtain ⟨X, Q, q, d, x, o, l, e, h⟩ := exists_generic t.neutral (Class.bot _) t.countable v ⟨t.source_on, Class.bot _, r.2⟩
    (by positivity : 0 < p.ε / 4 * (𝓔.κ * 𝓔.T.rank)) (sub_nonneg.2 (rk_mono r.le)) (sub_le_self _ (rk_nonneg _)) bot_le r.le
  refine ⟨X, Q, q, d, x, o, l, fun u a => ⟨?_, ?_⟩⟩
  · replace a := (a none).1
    simp only [𝓔.trivial, mul_one, Pi.zero_apply, zero_add] at a
    have θ : 0 < p.ε * p.θ := by positivity
    have := (t.space u).le_len (m := fun _ => p.ε * p.θ) a (fun _ => ⟨θ.le, le_rfl⟩) ((𝓔.T.space u).zero_le (p.ε * p.θ) (𝓛.emb u (𝓔.R none)))
    grw [(r.space t u).share_zero fun _ => le_refl (p.ε * p.θ), Space.len_zero_eq le_rfl ((𝓛.emb u).mono r.le) θ.le,
      len_le_of_sub_le θ.le (le_sup_of_le_right (by simp [twist_lat])) le_sup_left (by within), Weight.const, Weight.IsMean.mass_eq, span_lat, Form.space_source,
      Emb.excess_hom_eq, excess_of_ge₂ r.le, ← e, Form.space_rank] at this
    · exact le_of_mul_le_mul_left (by linarith) θ
    · rw [Form.space_rank]; positivity
  · replace h := h u p.θ (p.θ + 1) (by positivity) (by simp) (by simp [lat, bot_inf_eq])
    rw [← e, show lat (𝓛.emb u (⊥ : E.Sub Unit)) = ⊥ by simp [lat], bot_sup_eq] at h
    have := len_eq_of_le_right (lat (𝓛.emb u X)) (le_sup_right (a := sub (𝓛.emb u (𝓔.R none))) (b := ball p.θ))
    rw [len_lat_ball _ (by positivity), Emb.rk_eq] at this
    linarith

open Classical in
def Serves (V : Set Lattices.Lat) (t : Finset (Sys (Fun E))) (Θ : ℝ) (Q : Set Site) (W Y : E.Sub Unit) (u : MainLog) : Prop :=
  ∃ O : Space 𝓛.K 𝓛.Q.P, O.Valid ∧ O.sites = Q ∧ 𝓛.emb u W ≤ O.source ∧ (𝓔.T.space u).toSample₂.BalancedAt 𝓛.Q.w p.θ p.ε (4 * 𝓔.κ) ∧
    (2 - p.ε) * p.θ * (𝓔.κ * 𝓔.T.rank * rk W) ≤ 𝓛.Q.w.lenHull (2 * (𝓔.κ * rk W / O.rank)) (lat (𝓛.emb u Y)) ((𝓔.T.space u * O).vanish fun _ => p.θ) ∧
    (∀ k, ∃ X κ M R, Disjoint 𝓔.U M.sites ∧ IsEventualBaseForProducts S j t (𝓔.s k) p.ε X κ ∧ IsEventualBaseForProducts S j (t.image (𝓔.T.whole * ·)) (𝓔.s k) p.ε X κ ∧
      IsBaseProductFrame V p.ε p.θ u (𝓔.T.space u) O (lat (𝓛.emb u Y)) (𝓔.a k) (𝓔.s k) X κ M R) ∧
    ∀ k : Fin n, excMod Θ (𝓛.emb u (Y ⊓ (𝓔.Z k).N)) (𝓛.emb u (𝓔.R k)) ≤ 𝓔.κ * 𝓔.T.rank * rk W * (𝓔.Z k).rank * (∑ i, mult (𝓔.b k) i * (page 𝓛 V i).mass + p.ε)

structure Needs (P : ℕ → (Bool → ℝ) → Kind E → Prop) (o o' both : Kind E) : Prop where
  halves (i) : P 1 (halfFrameDegree p.σ i) (𝓔.t i)
  roof : P 3 (fun _ => 4) (o * 𝓔.kind * both)
  pads (k) : P 3 (degree 2 (𝓔.b k)) (o * (𝓔.kind * 𝓔.z k))
  huge : P 3 (fun _ => 𝓔.K) (o * 𝓔.c)
  later (k) : P 4 (degree 0 (𝓔.a k)) ⟨1, 𝓔.s k⟩ ∧ P 4 (degree 2 (𝓔.a k)) (⟨1, 𝓔.s k⟩ * 𝓔.kind) ∧ P 4 (degree 2 (𝓔.a k)) (⟨1, 𝓔.s k⟩ * (𝓔.kind * o'))

open Classical in
theorem exists_lift (𝒲 : Stage 𝓛 p.Λ Θ (p.ε * p.θ) (p.τ ^ 2) L) {V t seed Λ' Θ' o} (eo : o = ⟨𝒲.O ^ 4 * (𝒲.base 1 * (𝒲.base 1 * Heights.prod S j seed)), 𝒲.pair 0⟩)
    (needs : 𝓔.Needs (fun g a k => ∀ F, Based F (𝒲.base g) (⟨1, seed⟩ * k) → 𝒲.Tamed g a F) o ⟨𝒲.base 3 * o.D * Heights.prod S j (seed + o.s), 0⟩ (𝒲.both p.σ))
    (d : Disjoint 𝓔.sites (𝒲.B.sites ∪ 𝒲.P)) (eΘ : p.ε * Θ = 99 * Θ') (lΘ : p.θ ≤ Θ') (lL : 2 * (𝓔.κ * 𝓔.T.rank) ≤ L) (price : Λ' ∈ Set.Ioc 0 (𝒲.H ^ 9))
    (roof : letI k := o * 𝓔.kind * 𝒲.both p.σ; letI X := 𝒲.base 3 * k.D * Heights.prod S j (seed + k.s)
      (∀ i, 𝓛.HasSize i (L ^ 36) X) ∧ (X * 𝒲.B.sys).hull (surface S j).const (Λ' * 𝒲.κ 3) ≤ 14 * p.τ ^ 2 * (Λ' * 𝒲.κ 3))
    (late : ∀ k, ∀ t' ∈ [t, t.image (𝓔.T.whole * ·)], IsEventualBaseForProducts S j t' (𝓔.s k) p.ε (𝒲.base 4 * Heights.prod S j seed) (𝒲.κ 4))
    (side : ∀ u 𝒦, 𝒲.At u 𝒦 → 𝓛.Q.w.prob {z | decide (𝓛.Q.plane z ∉ V) ≠ 𝒦.side z} ≤ p.e₁) :
    ∃ Q W Y, Disjoint 𝓔.U Q ∧ 𝓛.Likely (3 / 𝒲.M + 3 / 𝒲.M) fun u => ∀ 𝒦, 𝒲.At u 𝒦 → 𝓔.FramesBalancedAt u → IsLift p.ε (L ^ 48) 𝓔.κ 𝓔.T Q W Y ∧ 𝓔.Serves V t Θ' Q W Y u := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _⟩, ⟨_, -⟩, _, -⟩ := And.intro p.outer (And.intro p.inner (And.intro 𝓔.numbers p.slack))
  have iT := 𝓔.is_T; have vT := iT.1; have sT : 𝓔.T.sites ⊆ 𝓔.sites := subset_union_right.trans subset_union_left; have sU : 𝓔.U ⊆ 𝓔.sites := subset_union_left.trans subset_union_left
  have ⟨_, _⟩ := And.intro iT.1.rank_pos (𝒲.κ_pos (g := 3) (by simp)); have cb := 𝓔.sites_countable.union (𝒲.valid.countable.union 𝒲.fits.1)
  obtain ⟨A, a, va, da⟩ := 𝒲.exists_based 1 seed (U := 𝓔.sites ∪ (𝒲.B.sites ∪ 𝒲.P)) (by simp) cb
  obtain ⟨A', a', va', da'⟩ := 𝒲.exists_based 1 seed (U := 𝓔.sites ∪ (𝒲.B.sites ∪ 𝒲.P) ∪ A.sites) (by simp) (cb.union va.countable); have daa := da'.mono_left subset_union_right; have dea := da.union_right (da'.mono_left subset_union_left); have dta := (dea.mono_left subset_union_left).mono_left sT
  obtain ⟨M, m, dm⟩ := 𝒲.exists_isModel (g := 3) (a := 0) (c := 0) (U := 𝓔.sites ∪ (𝒲.B.sites ∪ 𝒲.P) ∪ A.sites ∪ A'.sites) (by simp) (by simp; linarith) ((cb.union va.countable).union va'.countable); have dma : Disjoint M.sites (A * A').sites := dm.symm.mono_right (union_subset_union subset_union_right (Set.Subset.refl _)); have deb : Disjoint (𝓔.sites ∪ (𝒲.B.sites ∪ 𝒲.P)) (M * (A * A')).sites := (dm.mono_left (subset_union_left.trans subset_union_left)).union_right dea; have dO := deb.mono_left subset_union_left; have dto := dO.mono_left sT
  have bO : Based (M * (A * A')) (𝒲.base 3) (⟨1, seed⟩ * o) := by convert m.based.mul (a.is.mul a'.is.absorb daa) dma using 1; ext1 <;> simp [eo, add_comm]
  have e₀ : A * 𝓔.half true * (A' * 𝓔.half false) = A * A' * 𝓔.T := (by rw [T]; ac_rfl); have e₁ : M * (A * 𝓔.half true * (A' * 𝓔.half false)) = M * (A * A') * 𝓔.T := (by rw [e₀, mul_assoc M]); have at₀ := dta.symm.mono_left subset_union_left; have at₁' := dta.symm.mono_left subset_union_right
  obtain ⟨Q, R, J, ρ, _, cQ, dQ, dQR, nQ, oQ, oJ, likely⟩ := 𝒲.exists_block (F := fun i => cond i A A' * 𝓔.half i) p.slack
    (𝓔.sites_countable.union bO.is.1.countable) m
    (Bool.rec (needs.halves _ _ (a'.mul (𝓔.is_half _) (at₁'.mono_right subset_union_right))) (needs.halves _ _ (a.mul (𝓔.is_half _) (at₀.mono_right subset_union_left)))) (by dsimp only [cond]; exact (daa.union_right (at₀.mono_right subset_union_right)).union_left ((at₁'.symm.mono_left subset_union_left).union_right 𝓔.disjoint.1)) (by dsimp only [cond]; rw [e₀]; exact dma.union_right (dto.symm.mono_left subset_union_left))
    (by dsimp only [cond]; rw [e₁]; exact union_subset subset_union_right (sT.trans subset_union_left)) (d.union_left (deb.symm.mono_right subset_union_right)) price fun P i dp => by
      have b : Based (M * (A * A') * 𝓔.T * P) (𝒲.base 3) (⟨1, seed⟩ * (o * 𝓔.kind * 𝒲.both p.σ)) := (bO.more iT dto.symm).more i (dp.mono_left (union_subset subset_union_right (sT.trans subset_union_left)))
      rw [Bool.cond_true, Bool.cond_false, ← mul_assoc M, e₁, Form.whole, b.is.eq]
      exact ⟨needs.roof _ b, by simpa using roof⟩
  simp only [Bool.cond_true, Bool.cond_false, e₁] at likely oJ
  have tz (k) := 𝓔.disjoint.2.1.symm.mono_right (𝓔.is_Z k).2; have sz (k) := (𝓔.tz_subset k).trans (show 𝓔.U ∪ 𝓔.T.sites ⊆ 𝓔.sites from subset_union_left)
  generalize M * (A * A') = O at *
  have vO := bO.is.1
  have pads (k) : 𝒲.Tamed 3 (degree 2 (𝓔.b k)) (𝓔.T * 𝓔.Z k * O) :=
    mul_comm O _ ▸ needs.pads k _ (bO.more (iT.mul (𝓔.is_Z k).1 (tz k)) (dO.symm.mono_right (sz k)))
  obtain ⟨W, Q₁, c1, d1, nW, oW, lW, hW⟩ := 𝓔.exists_faithful 𝒲.1 vO dO cQ pads (needs.huge _ (bO.more 𝓔.is_C (dO.symm.mono_right subset_union_right)))
  obtain ⟨X, Q₂, c2, d2, nX, oX, lX, hX⟩ := 𝓔.exists_complement (U := 𝓔.U ∪ O.sites ∪ (Q.sites ∪ R) ∪ Q₁) (((𝓔.countable.union vO.countable).union cQ).union c1); have dQ0 := dQ.mono_left (union_subset_union subset_union_left (Set.Subset.refl _)); have doq := (dQ.mono_left subset_union_right).mono_right subset_union_left; have dq1 := (d1.symm.mono_right subset_union_right).mono_right subset_union_left
  obtain ⟨δ, ⟨⟨δ₀, δ₁⟩, δ₂⟩⟩ := ((eventually_small (p.σ * ρ)).and (Filter.eventually_imp_distrib_left.2
    (eventually_small (p.ε / 99 * (𝓔.κ * 𝓔.T.rank * rk (W ⊓ Q.N))) ·))).exists
  have ⟨cq, cr⟩ := Set.countable_union.1 cQ; have owq : On (O.sites ∪ Q.sites ∪ Q₁) (W ⊓ Q.N) := Class.inf _ (On.mono oW (union_subset_union subset_union_left (Set.Subset.refl _))) (On.inl (On.inr oQ)); have ct := (((vO.countable.union vT.countable).union cq).union c1).union c2
  obtain ⟨Y, Q₃, c3, d3, oY0, lY, cost, hY⟩ := exists_solutions (N := ⊤) (X := X ⊓ (W ⊓ Q.N)) (J := J) (T := (O * 𝓔.T * Q).sites ∪ Q₁ ∪ Q₂) (U := 𝓔.U ∪ R)
    (c := (2 + p.ε / 3) * (𝓔.κ * 𝓔.T.rank * rk (W ⊓ Q.N))) (Class.top _) (Class.inf _ nX (Class.inf _ nW nQ)) ct (𝓔.countable.union cr)
    ⟨Class.top _, Class.inf _ (On.mono oX (union_subset_union ((subset_union_right.trans subset_union_left).trans subset_union_left) (Set.Subset.refl _))) (On.inl (On.mono owq (union_subset_union (union_subset_union subset_union_left (Set.Subset.refl _)) (Set.Subset.refl _)))), On.inl (On.inl oJ)⟩ δ₀ (mul_nonneg (by positivity) (mul_nonneg (by positivity) (rk_nonneg _))) le_top le_top
  have dw : Disjoint (𝓔.U ∪ 𝓔.T.sites ∪ R) (O.sites ∪ Q.sites ∪ Q₁) := (((dO.mono_left subset_union_left).union_left ((dQ0.symm.mono_left subset_union_right).mono_right subset_union_right)).union_right (((dQ0.mono_left subset_union_left).mono_right subset_union_left).union_left dQR.symm)).union_right (d1.mono_left (union_subset_union subset_union_left subset_union_right))
  have d2u := d2.mono_left (((subset_union_left.trans subset_union_left).trans subset_union_left).trans subset_union_right); have d2t := d2.mono_left subset_union_left; have d2r := d2.mono_left (((subset_union_right.trans subset_union_right).trans subset_union_left).trans subset_union_right); have d2w := d2.symm.mono_right ((union_subset_union (union_subset_union subset_union_right subset_union_left) (Set.Subset.refl _)).trans subset_union_right)
  have d3u := d3.mono_left (subset_union_left.trans subset_union_right); have d3r := d3.mono_left (subset_union_right.trans subset_union_right); have d3t := d3.mono_left ((((subset_union_right.trans subset_union_left).trans subset_union_left).trans subset_union_left).trans subset_union_left); have ds := (dw.union_right ((d2u.union_left d2t).union_left d2r)).union_right ((d3u.union_left d3t).union_left d3r); have di := ds.mono_left subset_union_left; have dt := di.mono_left subset_union_right; have dr := ds.mono_left subset_union_right
  refine ⟨O.sites ∪ Q.sites ∪ Q₁ ∪ Q₂ ∪ Q₃, W ⊓ Q.N, Y, di.mono_left subset_union_left, likely.mono fun u h 𝒦 at₁ at₂ => ?_⟩; obtain ⟨⟨cJ, block⟩, ⟨eW, faithful⟩, rX, free⟩ := And.intro (h 𝒦 at₁) (And.intro (hW u 𝒦 at₁ at₂) (hX u at₂)); clear h hW hX likely roof; rw [mul_comm O, Form.space_mul] at block
  have q := block.const; have vto := (vT.space u).mul (vO.space u) dto; have voq := (vO.space u).mul q.1 doq; have iwq := On.indep oW oQ (doq.union_left dq1); have dx := (dw.mono_left (subset_union_right.trans subset_union_left)).union_left d2w; have ixw := On.indep oX owq dx
  have eQ : rk Q.N = Q.rank := by simpa using q.rk_source
  have ⟨_, _, _, _, _, _⟩ : 0 < Q.rank ∧ 0 < O.rank ∧ 0 < 1 - p.τ ∧ 0 < Θ' ∧ 0 < Θ ∧ 0 < L :=
    ⟨q.1.rank_pos, vO.rank_pos, by linarith, by linarith, by linarith [𝒲.numbers], lt_of_lt_of_le (by positivity) lL⟩
  have pW : 0 < rk (W ⊓ Q.N) := by rw [rk_times W Q.N iwq, eW, eQ]; positivity
  have unit : 𝓔.κ * rk (W ⊓ Q.N) = (1 - p.τ) * 𝒲.κ 3 * (O.rank * Q.rank) := by rw [rk_times W Q.N iwq, eW, eQ]; field_simp
  have unit' : (1 - p.τ) * 𝒲.κ 3 * (𝓔.T.rank * (O.rank * Q.rank)) = 𝓔.κ * 𝓔.T.rank * rk (W ⊓ Q.N) := by linear_combination -𝓔.T.rank * unit
  have iW : 𝓛.emb u W ⊓ 𝓛.emb u Q.N ≤ (O.space u * Q.space u).source := inf_le_inf_right _ ((𝓛.emb u).mono lW)
  have iX : 𝓛.emb u (X ⊓ (W ⊓ Q.N)) ≤ (𝓔.T.space u).source ⊓ (𝓛.emb u W ⊓ 𝓛.emb u Q.N) := by
    rw [Hom.map_inf, Hom.map_inf]; exact inf_le_inf_right _ ((𝓛.emb u).mono lX)
  have iX' := lat_mono (iX.trans ((inf_le_inf_left _ iW).trans (inf_assoc ..).ge)); have oY : On (𝓔.T.sites ∪ (O.sites ∪ Q.sites ∪ Q₁ ∪ Q₂ ∪ Q₃)) Y := (by simpa only [Form.mul_sites, Set.union_assoc, Set.union_left_comm, Set.union_comm] using oY0); have y := lies_lat.2 ((𝓛.emb u).on oY)
  replace lY := (𝓛.emb u).mono lY; have dtr := ((dQ.mono_left (sT.trans subset_union_left)).mono_right subset_union_right).union_left dr.symm; have dbr := dQ.mono_left (union_subset_union sT (Set.Subset.refl _)); have dfs := (dQ.mono_right subset_union_left).union_left dq1; have vtzo (k) := ((vT.mul (𝓔.is_Z k).1.1 (tz k)).space u).mul voq ((dO.mono_left (sz k)).union_right ((dQ.mono_left ((sz k).trans subset_union_left)).mono_right subset_union_left))
  obtain ⟨rY, solves⟩ := hY u Θ' Θ ‹_› (by nlinarith) <| (len_mono_left iX' _).trans <| block.len_le.trans <| by
    have : 2 + 100 * p.σ ≤ (1 - p.ε / 99) * (2 + p.ε / 3) * (1 - p.τ) := by
      grw [← show 2 + p.ε / 4 ≤ (1 - p.ε / 99) * (2 + p.ε / 3) by nlinarith only [‹0 < p.ε›, ‹p.ε ≤ 1›]]
      nlinarith
    rw [← unit', show Θ' = p.ε / 99 * Θ by linarith]
    simp only [Space.mul_rank, Form.space_rank]
    linarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ Θ * 𝒲.κ 3 * 𝓔.T.rank * O.rank * Q.rank)]
  have meagre {Z g a θ} (z : Space.Valid Z) (l : g ∈ Set.Icc 3 4) k m t d := block.meagre (g := g) (a := a) (θ := θ) (𝒲.fine at₁) (side u 𝒦 at₁) ((lat_mono lY).trans iX')
    (by grw [solves, δ₁, div_le_iff₀ ‹_›, show Θ' ≤ Θ by nlinarith]; linarith) eΘ cr vto z k l (𝒲.unit_mem at₁ (l.2.trans (by simp))).1.2 m t d
  have bound (k θ) (t : θ ∈ Set.Icc p.θ Θ') (I) (i : I ≤ lat (𝓛.emb u Y) ⊓ sub (𝓛.emb u (𝓔.Z k).N)) (o : Lies Rᶜ I) := by
    have ⟨z, zu⟩ := 𝓔.is_Z k; have dz := (tz k).union_left (dO.symm.mono_right (zu.trans sU)); have zr := dQ.mono_left ((zu.trans sU).trans subset_union_left); have dyz := ((𝓔.disjoint.2.1.mono_left zu).union_right (di.mono_left (zu.trans subset_union_left)))
    have h := meagre (Z := (𝓔.Z k).space u) (g := 3) (z.1.space u) (by simp) (by simpa only [Form.space_mul _ O, Form.space_mul _ (𝓔.Z k), mul_right_comm _ (O.space u)] using (pads k).linked at₁ (p.degree_le (𝓔.b_mem k)))
      (𝓔.b_mem k) t ⟨dz, dbr.union_left zr, dQR, Lies.compl y dyz⟩
    rw [mul_right_comm _ (O.space u), mul_assoc, ← Form.space_mul 𝓔.T] at h
    exact h.len_le (faithful k θ t.1 _ q dfs) (vtzo k) (by
      grw [lY, iX, Form.space_mul _ (𝓔.Z k), lat, lat, Space.mul_source, inf_right_comm, ← Hom.map_inf, inf_right_comm (𝓔.T.space u).source]; rfl) iW (𝓔.b_mem k) ‹_›
      (by linarith [t.1]) i o
  let 𝒪 : Space _ _ := { O.space u * Q.space u with sites := O.sites ∪ Q.sites ∪ Q₁ ∪ Q₂ ∪ Q₃ }
  have so : O.sites ∪ Q.sites ⊆ 𝒪.sites := (subset_union_left.trans subset_union_left).trans subset_union_left; have so1 := subset_union_left.trans so; have sq1 := subset_union_right.trans so
  have v : 𝒪.Valid := ⟨((voq.1.union c1).union c2).union c3, On.mono voq.2 so, fun z => On.mono (voq.3 z) so, voq.4, voq.5⟩
  have vt := (vT.space u).mul v dt
  replace unit' : (1 - p.τ) * 𝒲.κ 3 * (𝓔.T.space u * 𝒪).rank = _ := unit'
  have iY : 𝓛.emb u Y ≤ (𝓔.T.space u * 𝒪).source := lY.trans (iX.trans (inf_le_inf_left _ iW))
  have core := balanced_of_len (V := V) (κ := (1 - p.τ) * 𝒲.κ 3) (ε := p.ε) (J := 𝓛.emb u (𝓔.R none)) vt iY ((𝓛.emb u).on oY) (by positivity) ‹0 < p.θ› (by positivity)
    (by
      grw [rk_times X _ ixw, ← rX, (δ₂ (by positivity)).2] at rY
      rw [unit', Emb.rk_eq]
      linarith [mul_le_mul_of_nonneg_right (show 8 * p.τ ^ 2 + p.ε / 99 ≤ p.ε / 6 by linarith) (by positivity : 0 ≤ 𝓔.κ * 𝓔.T.rank * rk (W ⊓ Q.N))])
    (by
      have or0 := (𝓔.rel none).2; rw [𝓔.trivial.1, mul_one] at or0; have ow := lies_sub.2 ((𝓛.emb u).on owq)
      have la : Lies (𝓔.T.sites ∪ Q₂) (lat (𝓛.emb u X) ⊓ (sub (𝓛.emb u (𝓔.R none)) ⊔ ball p.θ)) := Class.inf _ (lies_lat.2 ((𝓛.emb u).on oX)) (Class.sup _ (lies_sub.2 ((𝓛.emb u).on (On.inl or0))) (lies_ball _ _))
      grw [unit', ← mul_assoc, ← free, mul_comm, ← (𝓛.emb u).rk_eq (W ⊓ Q.N), ← len_inf_sub _ (ball p.θ) _ (by within) (Lies.apart ow la dx.symm) (Lies.apart ow (lies_ball _ _) dx.symm)]
      exact len_mono_left (by grw [lY, Hom.map_inf (X := X), lat, lat, Hom.map_inf (X := 𝓛.emb u X)]; exact le_of_eq (by ac_rfl)) _)
    fun I i oi => by
      have := bound none p.θ ⟨le_rfl, lΘ⟩ I (by simpa [𝓔.trivial, Form.one_def, inf_top_eq] using i) (Lies.compl oi dtr.symm)
      rwa [𝓔.trivial.1, 𝓔.trivial.2, mul_one] at this
  rw [unit', Emb.rk_eq] at core
  have small : p.τ ^ 2 ≤ p.ε := by linarith
  refine ⟨⟨v.1, dt, Class.inf _ nW nQ, On.inl (On.inl owq), pW, le_trans (by simpa [-Hom.map_inf] using lY) (inf_le_inf_right _ lX), oY, (cost cJ).mono ?_, core.1⟩,
    𝒪, v, rfl, (Hom.map_inf ..).trans_le iW, ?_, ?_, fun k => ?_, fun k => ?_⟩
  · grw [pow_succ L 47, mul_assoc (L ^ 47)]
    gcongr _ * ?_
    grw [← lL, mul_assoc 2, ← unit', eQ, Form.mul_rank O]
    change _ ≤ 2 * (_ * (𝓔.T.rank * (O.rank * Q.rank)))
    linarith [mul_le_mul_of_nonneg_right (show 2 * p.τ ≤ 1 by linarith) (by positivity : 0 ≤ 𝒲.κ 3 * 𝓔.T.rank * O.rank * Q.rank)]
  · have := (at₂ none).1
    norm_num only [𝓔.trivial, mul_one, Pi.zero_apply] at this
    exact this.mono (by nlinarith) small
  · rw [unit, show 𝒪.rank = O.rank * Q.rank from rfl, mul_div_cancel_right₀ _ (by positivity)]
    exact core.2
  · obtain ⟨C, c, vC, dc⟩ := Window.exists_based 𝒲.1 4 (seed + 𝓔.s k) (U := 𝓔.U ∪ 𝓔.T.sites ∪ 𝒪.sites ∪ R) (by simp) (((𝓔.countable.union vT.countable).union v.1).union cr); have dut := dc.mono_left (subset_union_left.trans subset_union_left); have dtc := dut.mono_left subset_union_right; have dpc := dc.mono_left (subset_union_right.trans subset_union_left); have drc := dc.mono_left subset_union_right; have dmc := dtc.union_left (dpc.mono_left so1); have dcz := (dpc.symm.mono_right sq1).union_right drc.symm; have dtpc := dtc.union_left dpc
    have b : Based C (𝒲.base 4) (⟨1, seed⟩ * ⟨1, 𝓔.s k⟩) := by convert c using 1; ext1 <;> simp
    have t₁ := (needs.later k).1 _ b
    have t₂ := (needs.later k).2.1 _ (b.more iT dtc.symm)
    have t₃ := (needs.later k).2.2 (C * (𝓔.T * O)) (b.more (iT.mul (by simpa using bO.is.absorb : O.Is (𝒲.base 3 * o.D * Heights.prod S j (seed + o.s)) 0) dto) dmc.symm)
    rw [mul_comm C] at t₂ t₃
    obtain ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ := And.intro (𝓔.a_mem k 0) (And.intro (𝓔.a_mem k 1) (𝒲.κ_pos (g := 4) (by simp)))
    obtain ⟨G, -, r, -⟩ := t₃.exists_rel 0
    replace r := r at₁
    replace t₃ := t₃.linked at₁ (p.degree_le (𝓔.a_mem k))
    rw [Form.space_mul _ C, Form.space_mul _ O] at r t₃
    rw [degree_mul] at r
    have h := meagre (vC.space u) (g := 4) (by simp) t₃ (𝓔.a_mem k) ⟨le_rfl, lΘ⟩ ⟨dmc, dbr.union_left dcz, dQR, Lies.compl y dtpc.symm⟩
    replace r := r.times q ((dbr.union_left dcz).mono_right subset_union_left)
    rw [mul_right_comm _ (C.space u), mul_assoc (𝓔.T.space u)] at h r
    replace r : (𝓔.T.space u * 𝒪 * C.space u).Tight _ _ _ _ _ := ⟨⟨vt.mul (vC.space u) dtpc, On.mono r.on_sites (union_subset_union (union_subset_union (Set.Subset.refl _) so) (Set.Subset.refl _)), r.exc_le, r.share_le⟩, r.2, r.3⟩
    obtain ⟨h₁, h₂⟩ := Meagre.len_le_rank_mul_mult_add (N := 𝓔.T.space u * 𝒪 * C.space u) h r (by nlinarith) ‹_› (Space.inf_le_lat (lat_mono iY) _)
    have _ := r.valid.rank_pos
    have e {I} (i : I ≤ lat (𝓛.emb u Y)) (oi : Lies (𝓔.T.space u * 𝒪).sites I) (v) := Space.part_inf (𝓔.T.space u * 𝒪) (C.space u) v p.θ (i.trans (lat_mono iY)) vt (vC.space u) dtpc (Lies.compl oi dtpc.symm)
    refine ⟨_, _, C.space u, _, dut.mono_left subset_union_left, late k _ (by simp), late k _ (by simp), vC.space u, dtpc, by simpa [mul_assoc] using c.is.reduces u,
      by simpa [degree_mul] using (t₁.balanced at₁).mono le_rfl small (by positivity) t₁.pos.le,
      by simpa only [degree_mul, Form.space_mul _ C] using (t₂.balanced at₁).mono le_rfl small (by positivity) t₂.pos.le,
      relaxRelation r small, fun {I} i o => ?_, fun i => (h₂ i).imp fun Z ⟨a, b, c, d, h⟩ => ⟨a, b, c, d, fun I i o => ?_⟩⟩
    · rw [mul_lat (Lies.apart o (lies_sub.2 (vC.space u).source_on) dtpc)]; simpa only [e i o] using h₁ _ (inf_le_inf_right _ i) (Class.inf _ (Lies.compl o dtr.symm) (lies_sub.2 (On.compl (vC.space u).source_on drc)))
    · rw [mul_lat (Lies.apart o (lies_sub.2 (vC.space u).source_on) dtpc)]; simpa only [e i o] using h _ (inf_le_inf_right _ i) (Class.inf _ (Lies.compl o dtr.symm) (lies_sub.2 (On.compl (vC.space u).source_on drc)))
  · obtain ⟨⟨_, _⟩, ⟨_, _⟩, z, zu⟩ := And.intro (𝓔.b_mem k 0) (And.intro (𝓔.b_mem k 1) (𝓔.is_Z k))
    have w : ((𝓔.T * 𝓔.Z k).space u * (O.space u * Q.space u)).Valid := vtzo k
    have _ := w.rank_pos; have dzr := (dQ.mono_left ((zu.trans sU).trans subset_union_left)).mono_right subset_union_right
    have i := Space.inf_le_lat (N := 𝓔.T.space u * (O.space u * Q.space u)) (lat_mono iY) ((𝓔.Z k).space u)
    rw [mul_right_comm, ← Form.space_mul 𝓔.T] at i
    have s (i') := mul_le_mul_of_nonneg_left (w.share_le (page 𝓛 V i') i fun _ => ‹0 < Θ'›.le) (show 0 ≤ mult (𝓔.b k) i' by cases i' <;> simp only [mult, cond] <;> positivity)
    grw [excMod, div_le_iff₀ ‹_›, Hom.map_inf, lat, Hom.map_inf, inf_right_comm, ← lat, bound k Θ' ⟨lΘ, le_rfl⟩ _ le_rfl (Class.inf _ (Lies.compl y dtr.symm) (lies_sub.2 (On.compl ((z.1.space u).source_on) dzr.symm)))]
    refine (mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun i _ => s i) (show p.ε / 4 * Θ' ≤ p.ε * Θ' from mul_le_mul_of_nonneg_right (div_le_self (by positivity) (by norm_num)) ‹0 < Θ'›.le)) (by positivity)).trans_eq ?_
    simp only [Weight.const, Fintype.sum_bool, Space.mul_rank, Form.space_rank, Form.mul_rank _ (𝓔.Z k), ← unit', 𝒪]
    ring

end Early
end RankTwoForms.Lift.Fixed

-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
