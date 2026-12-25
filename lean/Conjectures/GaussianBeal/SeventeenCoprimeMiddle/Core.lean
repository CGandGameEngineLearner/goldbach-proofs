import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Realize
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Columns
import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Ordinary
import Conjectures.Goldbach.FctBalanced.Separate

noncomputable section

namespace SeventeenCoprimeMiddleMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical

/-! ### Section 1: Spectral comparison on Refute0a4b PN profile with general splitting -/

def CanSplit (i w t : Qbar) : Prop :=
  (∀ σ τ : Qbar →+* ℂ, σ t = τ t → σ i = τ i) ∨
  Neighbours.Identifies w t ∨
  OrderTriple.Quadratic.Found t

def LocalPN (p : Nat.Primes) (w a b : PadicAlgCl p.val) (g : ℝ) : Prop :=
  ∀ u : PadicAlgCl p.val, u ^ 3 = a / b →
    Neighbours.Net (Neighbours.Bid p) w u (g - min (padVal a) (padVal b) / 3)

lemma LocalPN.mono {p : Nat.Primes} {w a b : PadicAlgCl p.val} {g g' : ℝ}
    (h : LocalPN p w a b g) (hle : g' ≤ g) : LocalPN p w a b g' := by
  intro u hu
  obtain ⟨s, c, d, r, q, hch, hc, hd, hb, hg⟩ := h u hu
  exact ⟨s, c, d, r, q, hch, hc, hd, hb, by linarith⟩

lemma localPN_given {p : Nat.Primes} {w a b : PadicAlgCl p.val} {va vb r g : ℝ}
    (ha : VExact p.val a va) (hb : VExact p.val b vb)
    (h : ∀ u : PadicAlgCl p.val, u ^ 3 = a / b → Neighbours.Net (Neighbours.Bid p) w u r)
    (hg : g ≤ r + min va vb / 3) : LocalPN p w a b g := by
  intro u hu
  obtain ⟨s, c, d, cr, q, hch, hc, hd, hbid, hle⟩ := h u hu
  refine ⟨s, c, d, cr, q, hch, hc, hd, hbid, ?_⟩
  rw [ha.padVal, hb.padVal]
  linarith

lemma localPN_zeros {p : Nat.Primes} {w a b : PadicAlgCl p.val} {g : ℝ}
    (ha : VExact p.val a 0) (hb : VExact p.val b 0)
    (h : ∀ u : PadicAlgCl p.val, u ^ 3 = a / b → Neighbours.Net (Neighbours.Bid p) w u g) :
    LocalPN p w a b g :=
  localPN_given ha hb h (by simp)

lemma localPN_lift {p : Nat.Primes} {w i x y : PadicAlgCl p.val} {g : ℝ}
    (hx : VExact p.val x 0)
    (h : LocalPN p w (i * (1 + y / x)) (1 - y / x) g) :
    LocalPN p w (i * (x + y)) (x - y) g := by
  have hn : ‖x‖ = 1 := by simpa [VExact] using hx
  have hp (q : PadicAlgCl p.val) : padVal (x * q) = padVal q := by
    simp [padVal, norm_mul, hn]
  rw [show i * (x + y) = x * (i * (1 + y / x)) by field_simp [hx.ne],
      show x - y = x * (1 - y / x) by field_simp [hx.ne]]
  intro u hu
  rw [hp, hp]
  apply h u
  rwa [mul_div_mul_left _ _ hx.ne] at hu

lemma quote_adjPS {K : Type} [Field K] [NumberField K] {w z a b : K} (v : FinPlace K)
    (hz : z ^ 3 = a / b) {d : ℝ}
    (hl : LocalPN v.resPrime (v.embedding w) (v.embedding a) (v.embedding b) d) :
    QuotePS .D (Shape.hex.row w z) v (d * lp v - Height.adj w z a b v) := by
  obtain ⟨s, c, d', r, q, ⟨A, hA, hp, hj, hcorr⟩, hc, hd, hbid, hle⟩ :=
    hl (v.embedding z) (by rw [← map_pow, hz, map_div₀])
  obtain ⟨y, hy, hY⟩ := hbid _ hj hc hd
  have hadj : Height.adj w z a b v =
      (min (padVal (v.embedding a)) (padVal (v.embedding b)) / 3 + r) * OrderTriple.lp v := by
    rw [Height.adj, Height.corr, hcorr, OrderTriple.lp]
    ring
  have hm : (fun j => v.embedding (Shape.hex.row w z j)) =
      Shape.hex.row (v.embedding w) (v.embedding z) :=
    funext (Shape.hex.map_row _ _ _)
  refine ⟨y / 35, A, by positivity, ?_, ?_, fun F => ?_⟩
  · rw [← hm, ← Spectral.Flag.map_pivot] at hp
    exact (map_ne_zero _).mp hp
  · rw [Spectral.Flag.map_slope, hm]
    exact hj.val.mono hc
  rw [Spectral.Flag.map_slope, hm, sub_add_cancel, hadj, ← sub_mul, ← mul_assoc,
    mul_div_cancel_right₀ _ (lp_pos v).ne', OrderTriple.Column.PayPS,
    OrderTriple.Energy.R_valPS, hA, mul_div_cancel₀ _ (by norm_num)]
  exact (hY F).mono (by linarith)

local instance : Algebra.IsAlgebraic ℚ Qbar := Cyclic.Bridge.qbar_alg
local instance : IsAlgClosure ℚ Qbar := Cyclic.Bridge.qbar_algClosure

private lemma sq_sep {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
    (f : K →+* Qbar) {i t : K}
    (h : ∀ σ τ : Qbar →+* ℂ, σ (f t) = τ (f t) → σ (f i) = τ (f i)) :
    SquareProfile.Separated i t := by
  intro σ τ he
  let η : K →+* ℂ := Classical.ofNonempty
  obtain ⟨σ', hσ⟩ := Emb.exists_comp_eq f (η.comp σ.toRingEquiv.toRingHom)
  obtain ⟨τ', hτ⟩ := Emb.exists_comp_eq f (η.comp τ.toRingEquiv.toRingHom)
  have hh (x : K) : σ' (f x) = η (σ x) := DFunLike.congr_fun hσ x
  have ht (x : K) : τ' (f x) = η (τ x) := DFunLike.congr_fun hτ x
  exact η.injective ((hh i).symm.trans ((h σ' τ' (by rw [hh, ht, he])).trans (ht i)))

private lemma slope_eq_row_div {K : Type} [Field K] {w u : K} (hw : Shape.hex.Root w) :
    Shape.hex.row w u 1 / Shape.hex.row w u 0 = Quadratic.slope w u := by
  have he : -w - (Shape.hex.e : K) = w ^ 2 := by
    rw [Shape.Root] at hw
    simp [Shape.e] at *
    linear_combination -hw
  change (w - (-w - Shape.hex.e) * u) / (1 - u) = (w - w ^ 2 * u) / (1 - u)
  rw [he]

private lemma sum_bound_pn {ι : Type} [Fintype ι] [Nonempty ι] {T S C : ι → ℝ} {D L G H : ℝ}
    (he : ∀ j, T j / 2 + C j = S j + D)
    (hb : (Fintype.card ι : ℝ) * G - ∑ j, C j ≤ ∑ j, (T j / 2 + L))
    (ha : ∑ j, S j ≤ Fintype.card ι * H) :
    G ≤ H + D + L := by
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => he j)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs hb
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < Fintype.card ι)
  linarith only [hs, hb, ha]

theorem comparison_PN {ι : Type} [Fintype ι] [Nonempty ι]
    (i w : Qbar) (a b : ι → Qbar) (H : ℝ) (g : Nat.Primes → ℝ)
    (hi : i ^ 2 = -1) (hw : Shape.hex.Root w)
    (hne : ∀ j, a j ≠ 0 ∧ b j ≠ 0)
    (hsplit : ∀ j u, u ^ 3 = a j / b j → Nonrational w u ∧ CanSplit i w (Quadratic.slope w u))
    (hg : g.HasFiniteSupport)
    (ha : ∀ σ : Qbar →+* ℂ, ∑ j, termInfinity (σ (a j)) (σ (b j)) ≤ Fintype.card ι * H)
    (hl : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : ι → ℝ, (∀ j, LocalPN p (σ w) (σ (a j)) (σ (b j)) (d j)) ∧
        Fintype.card ι * g p ≤ ∑ j, d j) :
    primeSum g ≤ H + log 3 / 4 - 0.3028927 := by
  choose z hz using fun j => IsAlgClosed.exists_pow_nat_eq (a j / b j) (show 0 < 3 by decide)
  obtain ⟨t2, ht2⟩ := IsAlgClosed.exists_pow_nat_eq (2 : Qbar) (show 0 < 2 by decide)
  have hη_ex (j : ι) : ∃ η : Qbar, Quadratic.Found (Quadratic.slope w (z j)) →
      Quadratic.Guided (Quadratic.slope w (z j)) η := by
    by_cases hf : Quadratic.Found (Quadratic.slope w (z j))
    · obtain ⟨η, hη⟩ := Quadratic.guide hf
      exact ⟨η, fun _ => hη⟩
    · exact ⟨0, fun h => (hf h).elim⟩
  choose η hη using hη_ex
  let S : Set Qbar :=
    insert t2 (insert i (insert w (Set.range a ∪ Set.range b ∪ Set.range z ∪ Set.range η)))
  have hS : S.Finite :=
    (((((((Set.finite_range a).union (Set.finite_range b)).union
      (Set.finite_range z)).union (Set.finite_range η)).insert w).insert i).insert t2)
  let ε : ℝ := -0.3028927 - Cover.feePN .D
  have hε : 0 < ε := sub_pos.mpr (OrderTriple.fee_upperPN .D)
  obtain ⟨K, _, _, _, f, hf, hK⟩ :=
    OrderTriple.Completion.realizationPS (k := .D) hS (OrderTriple.Realization.suffices_boundPS .D) hε
  obtain ⟨t2', ht2'⟩ := hf (Set.mem_insert t2 _)
  have hf1 : _ ⊆ Set.range f := Set.Subset.trans (Set.subset_insert t2 _) hf
  obtain ⟨i', hi'⟩ := hf1 (Set.mem_insert i _)
  have hf2 : _ ⊆ Set.range f := Set.Subset.trans (Set.subset_insert i _) hf1
  obtain ⟨w', hw'⟩ := hf2 (Set.mem_insert w _)
  have hf3 : _ ⊆ Set.range f := Set.Subset.trans (Set.subset_insert w _) hf2
  choose a' ha' using fun j => hf3 (Or.inl (Or.inl (Or.inl ⟨j, rfl⟩)))
  choose b' hb' using fun j => hf3 (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  choose z' hz' using fun j => hf3 (Or.inl (Or.inr ⟨j, rfl⟩))
  choose η' hη' using fun j => hf3 (Or.inr ⟨j, rfl⟩)
  have hwK : Shape.hex.Root w' := f.injective (by simpa [Shape.Root, hw'] using hw)
  have hiK : i' ^ 2 = -1 := f.injective (by rw [map_pow, hi', hi, map_neg, map_one])
  have ht2K : t2' ^ 2 = 2 := f.injective (by rw [map_pow, ht2', ht2, map_ofNat])
  have htot : IsTotallyComplex K := Neighbours.totally_complex hwK
  have hMB : MarkBoundPS .D K ε := hK htot
  have hneK (j : ι) : a' j ≠ 0 ∧ b' j ≠ 0 :=
    ⟨fun e => (hne j).1 (by rw [← ha' j, e, map_zero]),
     fun e => (hne j).2 (by rw [← hb' j, e, map_zero])⟩
  have hzK (j : ι) : z' j ^ 3 = a' j / b' j :=
    f.injective (by rw [map_pow, hz', hz, map_div₀, ha', hb'])
  have hnzK (j : ι) : z' j ≠ 0 := by
    intro e
    have h0 := hzK j
    rw [e, zero_pow (by decide)] at h0
    exact (div_ne_zero (hneK j).1 (hneK j).2) h0.symm
  have hnrK (j : ι) : Nonrational w' (z' j) := by
    obtain ⟨⟨h1, h2⟩, _⟩ := hsplit j (z j) (hz j)
    refine ⟨?_, ?_⟩
    · intro e; apply h1
      simpa only [map_sub, map_one, hz', map_zero] using congrArg f e
    · intro q e; apply h2 q
      simpa only [map_sub, map_mul, map_ratCast, map_pow, map_one, hw', hz'] using congrArg f e
  have hready (j : ι) : Quadratic.ReadyPS (Shape.hex.row w' (z' j)) := by
    refine ⟨⟨w', hwK⟩, ⟨t2', ht2K⟩, ?_⟩
    intro _
    rw [slope_eq_row_div hwK]
    have hfm : f (Quadratic.slope w' (z' j)) = Quadratic.slope w (z j) := by
      simp [Quadratic.slope, hw', hz']
    rcases (hsplit j (z j) (hz j)).2 with hI | hW | hF
    · exact SquareProfile.splitting hiK (sq_sep f (by rw [hi', hfm]; exact hI))
    · exact Neighbours.splitting hwK (Neighbours.sep f (by rw [hw', hfm]; exact hW))
    · have hgd : Quadratic.Guided (Quadratic.slope w' (z' j)) (η' j) :=
        Quadratic.Guided.of_map f (by rw [hfm, hη']; exact hη j hF)
      exact Quadratic.split hgd
  choose C hC he using fun j =>
    Height.total_adj hwK (hneK j).2 (hnzK j) ((eq_div_iff (hneK j).2).mp (hzK j))
  have hres := sum_bound_pn he (L := Cover.feePN .D + ε) (G := primeSum g) (H := H) ?_ ?_
  · dsimp [ε] at hres; linarith only [hres]
  · have hp : Weighted.Total (fun v : FinPlace K => g v.resPrime * OrderTriple.lp v) (primeSum g) :=
      Weighted.total_resPrime K (hg.mul_left (fun p => log p.val))
    refine hMB.sum (fun j => Height.mark_nr hwK (hnrK j)) hready
      ((hp.mul (Fintype.card ι)).sub (Weighted.Total.sum fun j _ => hC j)) ?_
    intro v
    obtain ⟨τ, hτ⟩ := Emb.exists_comp_eq f v.embedding
    obtain ⟨d, hd, hg'⟩ := hl v.resPrime τ
    refine ⟨fun j => d j * lp v - Height.adj w' (z' j) (a' j) (b' j) v, fun j => ?_, ?_⟩
    · apply quote_adjPS v (hzK j)
      have hsub (x : K) : v.embedding x = τ (f x) := by rw [← hτ]; rfl
      simpa only [hsub, hw', ha', hb'] using hd j
    · rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← mul_assoc]
      exact sub_le_sub (mul_le_mul_of_nonneg_right hg' (lp_pos v).le) le_rfl
  · rw [← Finset.expect_sum_comm]
    refine Finset.expect_le Finset.univ_nonempty fun σ _ => ?_
    obtain ⟨τ, hτ⟩ := Emb.exists_comp_eq f σ
    have hsub (x : K) : σ x = τ (f x) := by rw [← hτ]; rfl
    simpa only [hsub, ha', hb'] using ha τ

/-! ### Section 2: General zero-weight charts, negative-d bids, and rate helpers -/

lemma bid_neg {p : Nat.Primes} (s : ℝ) {c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ 0) :
    Neighbours.Bid p s c d (19 / 55 * d) := by
  apply Neighbours.Bid.of_income (w := 0) le_rfl
  unfold Neighbours.income
  rw [OrderTriple.cut_zero (by norm_num) (by norm_num),
      OrderTriple.cut_zero (by norm_num) (by norm_num),
      OrderTriple.cut_zero (by norm_num) (by norm_num),
      OrderTriple.cut_zero (by norm_num) (by norm_num),
      min_eq_left hc, min_eq_right hd, min_eq_left (by linarith : (0 : ℝ) ≤ 2 * c - d)]
  ring_nf
  exact le_rfl

lemma bid_short_rate {p : Nat.Primes} {c : ℝ} (hc : 5 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog true) c (c - 1) (1.479644 + (c - 5) * 0.310092) := by
  have h := Neighbours.bid_increment (p := p) (by norm_num) (by norm_num)
    Neighbours.baseS10 Neighbours.baseS2 (c - 5) (by linarith)
  simpa only [show 5 + (c - 5) = c by ring, show 4 + (c - 5) = c - 1 by ring] using h

lemma bid_long_rate {p : Nat.Primes} {c : ℝ} (hc : 5 / 2 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog false) c (c - 1) (0.281464 + (c - 5 / 2) * 0.141736) := by
  have h := Neighbours.bid_increment (p := p) (by norm_num) (by norm_num)
    Neighbours.baseL5 Neighbours.baseL2 (c - 5 / 2) (by linarith)
  simpa only [show (5 : ℝ) / 2 + (c - 5 / 2) = c by ring,
    show (3 : ℝ) / 2 + (c - 5 / 2) = c - 1 by ring] using h

lemma bid_long9_rate {p : Nat.Primes} {c : ℝ} (hc : 9 / 2 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog false) c (c - 1) (0.583198 + (c - 9 / 2) * 0.141736) := by
  have h := Neighbours.bid_increment (p := p) (by norm_num) (by norm_num)
    Neighbours.baseL9 Neighbours.baseL2 (c - 9 / 2) (by linarith)
  simpa only [show (9 : ℝ) / 2 + (c - 9 / 2) = c by ring,
    show (7 : ℝ) / 2 + (c - 9 / 2) = c - 1 by ring] using h

private lemma wronskian_aux {p : ℕ} [Fact p.Prime] {w z : PadicAlgCl p} {t D g : ℝ}
    (hw : Shape.hex.Root w) (hz : JExact z t (t - D))
    (hg : g ≤ -Shape.hex.vd p) (hg' : g ≤ Shape.hex.vd p - D + |t|) (j : Jet p) :
    VBound p (Shape.hex.row w z 0 * j.D (Shape.hex.row w z 1) -
      Shape.hex.row w z 1 * j.D (Shape.hex.row w z 0)) (2 * min 0 t + g) := by
  rw [Shape.row_zero, Shape.row_one]
  have hn := Shape.hex.vd_nonneg p
  have hmin := min_le_left 0 t
  have hmin' := min_le_right 0 t
  have hwlock : j.Proxy w 0 (-Shape.hex.vd p) :=
    ⟨hw.jet.bound.der_val, by rw [sub_zero]; exact hw.jet.der j⟩
  have hvlock : j.Proxy (Shape.hex.vel w) 0 (-Shape.hex.vd p) :=
    ⟨hw.jet_vel.der_val, by rw [sub_zero]; exact hw.jet_vel.der j⟩
  have hz' := j.proxy hz.val.bound
  have hx := (Jet.Proxy.one.mono hmin).sub (hz'.mono hmin')
  have hy := (hwlock.mono (show -Shape.hex.vd p + min 0 t ≤ _ by linarith)).add
    (hvlock.mul (hz'.mono hmin'))
  have herr := (hx.val.coe.mul hy.err).sub_min (hy.val.coe.mul hx.err)
  have hmain := hw.val_det.coe.bound.mul (hz.der j)
  apply ((herr.mono (show 2 * min 0 t + g ≤ _ from le_min (by linarith) (by linarith))).add
    (hmain.mono ?_)).congr
  · simp only [Shape.det, PadicComplex.coe_eq, map_sub, map_add, map_mul, map_one]
    ring
  · rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at hg'; linarith
    · rw [abs_of_nonpos h] at hg'; linarith

private lemma row_depth_aux {p : ℕ} [Fact p.Prime] {w z : PadicAlgCl p} {t : ℝ}
    (hw : Shape.hex.Root w) (hz : VExact p z t) :
    ∃ b : ℝ, min 0 t ≤ b ∧ b - min 0 t ≤ Shape.hex.vd p ∧
      VBound p (Shape.hex.row w z 0) b ∧ VBound p (Shape.hex.row w z 1) b ∧
      (VExact p (Shape.hex.row w z 0) b ∨ VExact p (Shape.hex.row w z 1) b) := by
  rw [Shape.row_zero, Shape.row_one]
  have hw' := hw.jet.val.bound
  have hv := hw.jet_vel.val
  have h₀ := VExact.one.bound.sub_min hz.bound
  have h₁ := hw'.add_min (hv.mul hz.bound)
  rw [zero_add] at h₁
  have hn : w + Shape.hex.vel w * z ≠ 0 ∨ 1 - z ≠ 0 := by
    by_contra! h
    apply hw.val_det.ne
    unfold Shape.det
    linear_combination h.1 + Shape.hex.vel w * h.2
  obtain ⟨b, hb, hb₀, hb₁, he⟩ : ∃ b, min 0 t ≤ b ∧
      VBound p (1 - z) b ∧ VBound p (w + Shape.hex.vel w * z) b ∧
      (VExact p (1 - z) b ∨ VExact p (w + Shape.hex.vel w * z) b) := by
    rcases le_total ‖w + Shape.hex.vel w * z‖ ‖1 - z‖ with h | h
    · have hx : 1 - z ≠ 0 := hn.elim
        (fun e => norm_pos_iff.mp ((norm_pos_iff.mpr e).trans_le h)) id
      obtain ⟨b, hb⟩ := VExact.exists (p := p) hx
      exact ⟨b, hb.bound_iff.mp h₀, hb.bound, hb.bound.of_norm_le h, Or.inl hb⟩
    · have hy : w + Shape.hex.vel w * z ≠ 0 := hn.elim id
        (fun e => norm_pos_iff.mp ((norm_pos_iff.mpr e).trans_le h))
      obtain ⟨b, hb⟩ := VExact.exists (p := p) hy
      exact ⟨b, hb.bound_iff.mp h₁, hb.bound.of_norm_le h, hb.bound, Or.inr hb⟩
  refine ⟨b, hb, ?_, hb₀, hb₁, he⟩
  rw [sub_le_iff_le_add, add_min, add_zero, le_min_iff]
  constructor
  · rw [← hw.val_det.bound_iff]
    have h := hv.mul hb₀
    rw [zero_add] at h
    exact (hb₁.add h).congr (by unfold Shape.det; ring)
  · rw [← (hw.val_det.mul hz).bound_iff]
    have h := hw'.mul hb₀
    rw [zero_add] at h
    exact (hb₁.sub h).congr (by unfold Shape.det; ring)

lemma chart_off {p : ℕ} [Fact p.Prime] {w z : PadicAlgCl p} {m D d : ℝ}
    (hw : Shape.hex.Root w) (hz : JExact (z ^ 3) m (m - D))
    (hok : p = 3 → m = 0 → VExact p (z ^ 3 - 1) 0)
    (hd : d ≤ -Shape.hex.vd p) (hd' : d ≤ Shape.hex.vd p - Shape.hex.wild p - D + |m| / 3) :
    ∃ s, Neighbours.Chart w z s 0 d 0 := by
  have h₁ := hz.of_pow (Shape.hex.val_n p)
  rw [sub_sub] at h₁
  have h₂ : d ≤ Shape.hex.vd p - (D + Shape.hex.wild p) + |m / 3| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith only [hd']
  change JExact z (m / 3) (m / 3 - (D + Shape.hex.wild p)) at h₁
  obtain ⟨b, blo, bhi, hx, hy, he⟩ := row_depth_aux hw h₁.val
  have hb : b = min 0 (m / 3) := by
    by_cases hp : p = 3
    · have hval : VExact p (1 - z) (min 0 (m / 3)) := by
        by_cases hm : m = 0
        · specialize hok hp hm
          rw [hm, zero_div] at h₁ ⊢
          rw [min_self]
          exact OrderTriple.val_cube_unit h₁.val hok
        · exact OrderTriple.val_ne_one h₁.val (by positivity)
      exact le_antisymm (hval.bound_iff.mp hx) blo
    · have hv : Shape.hex.vd p = 0 := by simp [Shape.vd, Shape.wild, Shape.n, hp]
      linarith
  subst b
  have hd₀ := hd.trans (neg_nonpos.mpr (Shape.hex.vd_nonneg p))
  have hi := wronskian_aux hw h₁ hd h₂
  rcases he with he | he
  · let F := Shape.bare !![1, 0; 0, 1] (by simp [Matrix.det_fin_two])
    have hp : F.pivot (Shape.hex.row w z) = Shape.hex.row w z 0 := by
      simp [F, Shape.bare, Spectral.Flag.pivot, Spectral.Flag.β]
    have hc : F.cross (Shape.hex.row w z) = Shape.hex.row w z 1 := by
      simp [F, Shape.bare, Spectral.Flag.cross, Spectral.Flag.α]
    have hv : VExact p (F.pivot (Shape.hex.row w z)) (min 0 (m / 3)) := by rwa [hp]
    refine ⟨Shape.hex.penalty F, F, rfl, hv.ne, ?_, ?_⟩
    · rw [Spectral.Flag.slope, hc, hp]
      exact JBound.of_wronskian he hy hd₀ hi
    · simp [Shape.corr_eq h₁.val hv (by rwa [hc])]
  · let F := Shape.bare !![0, 1; -1, 0] (by simp [Matrix.det_fin_two])
    have hp : F.pivot (Shape.hex.row w z) = Shape.hex.row w z 1 := by
      simp [F, Shape.bare, Spectral.Flag.pivot, Spectral.Flag.β]
    have hc : F.cross (Shape.hex.row w z) = -(Shape.hex.row w z 0) := by
      simp [F, Shape.bare, Spectral.Flag.cross, Spectral.Flag.α]
    have hv : VExact p (F.pivot (Shape.hex.row w z)) (min 0 (m / 3)) := by rwa [hp]
    refine ⟨Shape.hex.penalty F, F, rfl, hv.ne, ?_, ?_⟩
    · rw [Spectral.Flag.slope, hc, hp, neg_div]
      exact (JBound.of_wronskian he hx hd₀ (fun j => by simpa using (hi j).neg)).neg
    · simp [Shape.corr_eq h₁.val hv (by rw [hc]; exact hx.neg)]

lemma net_off_pn {p : Nat.Primes} {w z : PadicAlgCl p.val} {m D d : ℝ}
    (hw : Shape.hex.Root w) (hz : JExact (z ^ 3) m (m - D))
    (hok : p.val = 3 → m = 0 → VExact p.val (z ^ 3 - 1) 0)
    (hd : d ≤ -Shape.hex.vd p.val)
    (hd' : d ≤ Shape.hex.vd p.val - Shape.hex.wild p.val - D + |m| / 3) :
    Neighbours.Net (Neighbours.Bid p) w z (19 / 55 * d) := by
  obtain ⟨s, hch⟩ := chart_off hw hz hok hd hd'
  have hd0 : d ≤ 0 := hd.trans (neg_nonpos.mpr (Shape.hex.vd_nonneg p.val))
  exact hch.net le_rfl hd0 (bid_neg s le_rfl hd0) (by linarith)

lemma net_unit_pn {p : Nat.Primes} {w z : PadicAlgCl p.val}
    (hw : Shape.hex.Root w) (hp : p.val ≠ 3) (hz : JExact (z ^ 3) 0 0) :
    Neighbours.Net (Neighbours.Bid p) w z 0 := by
  have h := net_off_pn (p := p) (m := 0) (D := 0) (d := 0) hw (by simpa using hz)
    (fun h => (hp h).elim) (by simp [Shape.vd, Shape.wild, Shape.n, hp])
    (by simp [Shape.vd, Shape.wild, Shape.n, hp])
  simpa using h

lemma net_three_unit_pn {p : Nat.Primes} {w z : PadicAlgCl p.val}
    (hw : Shape.hex.Root w) (hp : p.val = 3) (hz : JExact (z ^ 3) 0 0)
    (h1 : VExact p.val (z ^ 3 - 1) 0) :
    Neighbours.Net (Neighbours.Bid p) w z (-19 / 110) := by
  have hu : JExact z 0 (-1) := by
    have h := (show JExact (z ^ 3) 0 (0 - 0) by simpa using hz).of_pow (Shape.hex.val_n p.val)
    simpa [Shape.wild, Shape.n, hp] using h
  have h1u : VExact p.val (1 - z) 0 := OrderTriple.val_cube_unit hu.val h1
  obtain ⟨s, hch⟩ := Neighbours.chart_shear hw hp (t := 0) (d := -1 / 2)
    (by norm_num; exact hu) le_rfl le_rfl h1u
  exact hch.net (by norm_num) (by norm_num) (bid_neg s (by norm_num) (by norm_num)) (by norm_num)

lemma net_two_unit_pn {p : Nat.Primes} {w z : PadicAlgCl p.val} {d : ℝ}
    (hw : Shape.hex.Root w) (hp : p.val = 2) (hz : JExact (z ^ 3) 0 d) (hd : d ≤ 0) :
    Neighbours.Net (Neighbours.Bid p) w z (19 / 55 * d) := by
  refine net_off_pn (m := 0) (D := -d) (d := d) hw (by simpa using hz)
    (fun h => by omega) ?_ ?_
  · simp [Shape.vd, Shape.wild, Shape.n, hp]; exact hd
  · simp [Shape.vd, Shape.wild, Shape.n, hp]

lemma termInfinity_holder (a b : ℂ) (hpos : 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2) :
    termInfinity a b ≤ log 2 / 2 + log ((‖a‖ ^ 2 + ‖b‖ ^ 2) / 2) / 6 := by
  unfold termInfinity
  have h1 : 0 ≤ ‖a‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖b‖ ^ 2 := sq_nonneg _
  have hr (x : ℝ) (hx : 0 ≤ x) : x ^ ((2 : ℝ) / 3) = (x ^ 2) ^ ((1 : ℝ) / 3) := by
    rw [← rpow_natCast_mul hx]; norm_num
  rw [hr ‖a‖ (norm_nonneg _), hr ‖b‖ (norm_nonneg _)]
  have hconc := Real.concaveOn_rpow (p := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  have hmid := hconc.2 (Set.mem_Ici.mpr h1) (Set.mem_Ici.mpr h2)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num)
  simp only [smul_eq_mul] at hmid
  have hsum : (‖a‖ ^ 2) ^ ((1 : ℝ) / 3) + (‖b‖ ^ 2) ^ ((1 : ℝ) / 3) ≤
      2 * ((‖a‖ ^ 2 + ‖b‖ ^ 2) / 2) ^ ((1 : ℝ) / 3) := by
    rw [show (1 : ℝ) / 2 * ‖a‖ ^ 2 + 1 / 2 * ‖b‖ ^ 2 = (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 by ring] at hmid
    linarith only [hmid]
  have hpos_lhs : 0 < (‖a‖ ^ 2) ^ ((1 : ℝ) / 3) + (‖b‖ ^ 2) ^ ((1 : ℝ) / 3) := by
    rcases lt_or_eq_of_le h1 with ha | ha
    · exact add_pos_of_pos_of_nonneg (rpow_pos_of_pos ha _) (rpow_nonneg h2 _)
    · have hb : 0 < ‖b‖ ^ 2 := by linarith
      exact add_pos_of_nonneg_of_pos (rpow_nonneg h1 _) (rpow_pos_of_pos hb _)
  have hlog := log_le_log hpos_lhs hsum
  rw [log_mul (by norm_num) (rpow_pos_of_pos (by linarith) _).ne',
      log_rpow (by linarith : 0 < (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2)] at hlog
  linarith

lemma termInfinity_parall (x y : ℂ) (hpos : 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2) :
    termInfinity (x + y) (x - y) ≤ log 2 / 2 + log (‖x‖ ^ 2 + ‖y‖ ^ 2) / 6 := by
  have hp := parallelogram_law_with_norm ℂ x y
  have h := termInfinity_holder (x + y) (x - y) (by linarith)
  rw [hp, show 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 by ring] at h
  exact h

lemma termInfinity_parall_i {i : ℂ} (hi : i ^ 2 = -1) (x y : ℂ) (hpos : 0 < ‖x‖ ^ 2 + ‖y‖ ^ 2) :
    termInfinity (i * (x + y)) (x - y) ≤ log 2 / 2 + log (‖x‖ ^ 2 + ‖y‖ ^ 2) / 6 := by
  have hni : ‖i‖ = 1 := by
    have h1 : ‖i‖ ^ 2 = 1 := by rw [← norm_pow, hi, norm_neg, norm_one]
    nlinarith [norm_nonneg i]
  have heq : termInfinity (i * (x + y)) (x - y) = termInfinity (x + y) (x - y) := by
    simp [termInfinity, hni]
  rw [heq]
  exact termInfinity_parall x y hpos

/-! ### Section 3: GaussianInt embeddings, norms, and p-adic jet calculus -/

def gN (z : GaussianInt) : ℕ := z.norm.natAbs

lemma gN_cast (z : GaussianInt) : (gN z : ℤ) = z.norm := by
  unfold gN
  exact Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by norm_num) z)

lemma gN_eq_sq (z : GaussianInt) : (gN z : ℤ) = z.re ^ 2 + z.im ^ 2 := by
  rw [gN_cast, Zsqrtd.norm_def]
  ring

lemma gN_mul (a b : GaussianInt) : gN (a * b) = gN a * gN b := by
  unfold gN
  rw [Zsqrtd.norm_mul, Int.natAbs_mul]

lemma gN_pow (a : GaussianInt) (n : ℕ) : gN (a ^ n) = gN a ^ n := by
  induction n with
  | zero => simp [gN]
  | succ n ih => rw [pow_succ, pow_succ, gN_mul, ih]

lemma gN_pos_iff {z : GaussianInt} : 0 < gN z ↔ z ≠ 0 := by
  constructor
  · intro h hz; subst hz; simp [gN] at h
  · intro hz
    have h : (0 : ℤ) < z.re ^ 2 + z.im ^ 2 := by
      by_contra! hle
      have hre : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      have him : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
      exact hz (Zsqrtd.ext hre him)
    have hcast : (0 : ℤ) < (gN z : ℤ) := by rw [gN_eq_sq]; exact h
    exact_mod_cast hcast

def embG {K : Type*} [CommRing K] (i : K) (hi : i ^ 2 = -1) : GaussianInt →+* K :=
  Zsqrtd.lift ⟨i, by rw [← sq, hi]; simp⟩

lemma embG_apply {K : Type*} [CommRing K] (i : K) (hi : i ^ 2 = -1) (z : GaussianInt) :
    embG i hi z = (z.re : K) + (z.im : K) * i := by
  simp [embG]

lemma embG_map {K L : Type*} [CommRing K] [CommRing L] (σ : K →+* L)
    (i : K) (hi : i ^ 2 = -1) (z : GaussianInt) :
    σ (embG i hi z) = embG (σ i) (by rw [← map_pow, hi, map_neg, map_one]) z := by
  simp [embG_apply]

lemma embG_mul_conj {K : Type*} [CommRing K] (i : K) (hi : i ^ 2 = -1) (z : GaussianInt) :
    embG i hi z * embG (-i) (by rw [neg_sq]; exact hi) z = (gN z : K) := by
  have hc : ((gN z : ℤ) : K) = (z.re : K) ^ 2 + (z.im : K) ^ 2 := by
    rw [gN_eq_sq]; push_cast; ring
  rw [embG_apply, embG_apply, ← Int.cast_natCast, hc]
  linear_combination -(z.im : K) ^ 2 * hi

lemma embG_ne_zero {K : Type*} [Field K] [CharZero K] (i : K) (hi : i ^ 2 = -1)
    {z : GaussianInt} (hz : z ≠ 0) : embG i hi z ≠ 0 := by
  intro e
  have h := embG_mul_conj i hi z
  rw [e, zero_mul] at h
  have hp : 0 < gN z := gN_pos_iff.mpr hz
  exact (Nat.cast_ne_zero.mpr hp.ne') h.symm

lemma embG_complex_norm_sq (i : ℂ) (hi : i ^ 2 = -1) (z : GaussianInt) :
    ‖embG i hi z‖ ^ 2 = (gN z : ℝ) := by
  have hi_cases : i = Complex.I ∨ i = -Complex.I := by
    have h0 : (i - Complex.I) * (i + Complex.I) = 0 := by
      linear_combination hi - Complex.I_sq
    rcases mul_eq_zero.mp h0 with h | h
    · left; exact sub_eq_zero.mp h
    · right; exact eq_neg_of_add_eq_zero_left h
  have hc : ((gN z : ℤ) : ℝ) = (z.re : ℝ) ^ 2 + (z.im : ℝ) ^ 2 := by
    rw [gN_eq_sq]; push_cast; ring
  rw [embG_apply, ← Int.cast_natCast, hc]
  rcases hi_cases with rfl | rfl
  · rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  · rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]

lemma embG_complex_norm (i : ℂ) (hi : i ^ 2 = -1) (z : GaussianInt) :
    ‖embG i hi z‖ = Real.sqrt (gN z : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), embG_complex_norm_sq]

lemma three_inert_dvd {z : GaussianInt} (h : 3 ∣ gN z) : (3 : ℤ) ∣ z.re ∧ (3 : ℤ) ∣ z.im := by
  have h1 : (3 : ℤ) ∣ (gN z : ℤ) := Int.natCast_dvd_natCast.mpr h
  rw [gN_eq_sq] at h1
  obtain ⟨k, hk⟩ := h1
  have hr : z.re % 3 = 0 ∧ z.im % 3 = 0 := by
    have hre := Int.emod_nonneg z.re (by decide : (3 : ℤ) ≠ 0)
    have hre' := Int.emod_lt_of_pos z.re (by decide : (0 : ℤ) < 3)
    have him := Int.emod_nonneg z.im (by decide : (3 : ℤ) ≠ 0)
    have him' := Int.emod_lt_of_pos z.im (by decide : (0 : ℤ) < 3)
    have hmod : (z.re ^ 2 + z.im ^ 2) % 3 = 0 := by rw [hk]; omega
    have hsq : ((z.re % 3) ^ 2 + (z.im % 3) ^ 2) % 3 = 0 := by
      have : z.re ^ 2 + z.im ^ 2 ≡ (z.re % 3) ^ 2 + (z.im % 3) ^ 2 [ZMOD 3] :=
        ((Int.mod_modEq z.re 3).symm.pow 2).add ((Int.mod_modEq z.im 3).symm.pow 2)
      rw [Int.ModEq] at this
      omega
    have h1 : z.re % 3 = 0 ∨ z.re % 3 = 1 ∨ z.re % 3 = 2 := by omega
    have h2 : z.im % 3 = 0 ∨ z.im % 3 = 1 ∨ z.im % 3 = 2 := by omega
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
      simp [h1, h2] at hsq ⊢
  exact ⟨Int.dvd_of_emod_eq_zero hr.1, Int.dvd_of_emod_eq_zero hr.2⟩

lemma three_val_even (z : GaussianInt) (hz : z ≠ 0) : Even ((gN z).factorization 3) := by
  induction hn : gN z using Nat.strong_induction_on generalizing z with
  | _ m ih =>
    subst hn
    by_cases h3 : 3 ∣ gN z
    · obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := three_inert_dvd h3
      let z' : GaussianInt := ⟨r, s⟩
      have hz_eq : z = (3 : GaussianInt) * z' := by
        apply Zsqrtd.ext <;> simp [z', hr, hs]
      have hz'_ne : z' ≠ 0 := fun e => hz (by rw [hz_eq, e, mul_zero])
      have hN : gN z = 9 * gN z' := by
        rw [hz_eq, gN_mul, show gN 3 = 9 by decide]
      have hlt : gN z' < gN z := by
        have hp : 0 < gN z' := gN_pos_iff.mpr hz'_ne
        omega
      have hev := ih (gN z') hlt z' hz'_ne rfl
      rw [hN, Nat.factorization_mul (by decide) (gN_pos_iff.mpr hz'_ne).ne', Finsupp.add_apply]
      have h9 : (9 : ℕ).factorization 3 = 2 := by
        rw [show (9 : ℕ) = 3 ^ 2 by decide, Nat.Prime.factorization_pow Nat.prime_three]
        simp
      rw [h9]
      exact Even.add ⟨1, rfl⟩ hev
    · rw [Nat.factorization_eq_zero_of_not_dvd h3]
      exact ⟨0, rfl⟩

lemma two_dvd_gN_iff {z : GaussianInt} : 2 ∣ gN z ↔ (2 : ℤ) ∣ (z.re - z.im) := by
  have h1 : 2 ∣ gN z ↔ (2 : ℤ) ∣ (gN z : ℤ) := Int.natCast_dvd_natCast.symm
  rw [h1, gN_eq_sq]
  have hmod : (z.re ^ 2 + z.im ^ 2) % 2 = ((z.re % 2) ^ 2 + (z.im % 2) ^ 2) % 2 := by
    have : z.re ^ 2 + z.im ^ 2 ≡ (z.re % 2) ^ 2 + (z.im % 2) ^ 2 [ZMOD 2] :=
      ((Int.mod_modEq z.re 2).symm.pow 2).add ((Int.mod_modEq z.im 2).symm.pow 2)
    exact this
  have hre : z.re % 2 = 0 ∨ z.re % 2 = 1 := by omega
  have him : z.im % 2 = 0 ∨ z.im % 2 = 1 := by omega
  constructor
  · rintro ⟨k, hk⟩
    have hz0 : (z.re ^ 2 + z.im ^ 2) % 2 = 0 := by rw [hk]; omega
    rw [hmod] at hz0
    refine ⟨(z.re - z.im) / 2, ?_⟩
    rcases hre with hre | hre <;> rcases him with him | him <;> simp [hre, him] at hz0 <;> omega
  · rintro ⟨k, hk⟩
    refine ⟨(z.re ^ 2 + z.im ^ 2) / 2, ?_⟩
    have : z.re = z.im + 2 * k := by omega
    rw [this]; ring_nf; omega

lemma one_add_i_dvd_iff {z : GaussianInt} :
    (⟨1, 1⟩ : GaussianInt) ∣ z ↔ 2 ∣ gN z := by
  rw [two_dvd_gN_iff]
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨-q.im, ?_⟩
    simp; ring
  · rintro ⟨k, hk⟩
    refine ⟨⟨z.im + k, -k⟩, ?_⟩
    apply Zsqrtd.ext
    · simp; omega
    · simp

lemma not_two_dvd_both {a b : GaussianInt} (hcop : IsCoprime a b)
    (ha : 2 ∣ gN a) : ¬ 2 ∣ gN b := by
  intro hb
  obtain ⟨u, v, huv⟩ := hcop
  have h1 : (⟨1, 1⟩ : GaussianInt) ∣ 1 := by
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right (one_add_i_dvd_iff.mpr ha) u)
      (dvd_mul_of_dvd_right (one_add_i_dvd_iff.mpr hb) v)
  obtain ⟨q, hq⟩ := h1
  have hN := congrArg gN hq
  rw [gN_mul] at hN
  have h2 : gN ⟨1, 1⟩ = 2 := by decide
  have h1' : gN 1 = 1 := by decide
  rw [h2, h1'] at hN
  omega

lemma embG_val_nonneg {p : ℕ} [Fact p.Prime] {i : PadicAlgCl p} (hi : i ^ 2 = -1)
    (w : GaussianInt) : VBound p (embG i hi w) 0 := by
  rw [embG_apply]
  have h1 : VBound p ((w.im : PadicAlgCl p) * i) (0 + 0) :=
    (JBound.intCast w.im).val.mul (OrderTriple.i_val hi).bound
  rw [zero_add] at h1
  exact (JBound.intCast w.re).val.add h1

lemma odd_p_embG_jets {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {i : PadicAlgCl p} (hi : i ^ 2 = -1) (z : GaussianInt) (hz : z ≠ 0) :
    ∃ k₁ k₂ : ℕ, k₁ + k₂ = (gN z).factorization p ∧
      JExact (embG i hi z) k₁ (if k₁ = 0 then 0 else (k₁ : ℝ) - 1) ∧
      JExact (embG (-i) (by rw [neg_sq]; exact hi) z) k₂
        (if k₂ = 0 then 0 else (k₂ : ℝ) - 1) := by
  have hiJ : JExact i 0 0 := OrderTriple.i_jet hi hp2
  have hniJ : JExact (-i) 0 0 := hiJ.neg
  have hJ0 (w : GaussianInt) : JBound (embG i hi w) 0 0 := by
    rw [embG_apply]
    exact (JBound.intCast w.re).add (by simpa using (JBound.intCast w.im).mul hiJ.bound)
  have hJ0' (w : GaussianInt) : JBound (embG (-i) (by rw [neg_sq]; exact hi) w) 0 0 := by
    rw [embG_apply]
    exact (JBound.intCast w.re).add (by simpa using (JBound.intCast w.im).mul hniJ.bound)
  let g := Nat.gcd z.re.natAbs z.im.natAbs
  let r := g.factorization p
  have hg_pos : 0 < g := by
    by_contra! h0
    have h0' : g = 0 := by omega
    have hre : z.re.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h0').1
    have him : z.im.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp h0').2
    exact hz (Zsqrtd.ext (Int.natAbs_eq_zero.mp hre) (Int.natAbs_eq_zero.mp him))
  have hpr_dvd_g : p ^ r ∣ g := Nat.ordProj_dvd g p
  have hpr_re : ((p ^ r : ℕ) : ℤ) ∣ z.re :=
    Int.natCast_dvd.mpr (hpr_dvd_g.trans (Nat.gcd_dvd_left _ _))
  have hpr_im : ((p ^ r : ℕ) : ℤ) ∣ z.im :=
    Int.natCast_dvd.mpr (hpr_dvd_g.trans (Nat.gcd_dvd_right _ _))
  obtain ⟨re', hre'⟩ := hpr_re
  obtain ⟨im', him'⟩ := hpr_im
  let z' : GaussianInt := ⟨re', im'⟩
  have hpr_eq : ((p ^ r : ℕ) : GaussianInt) = ⟨(p ^ r : ℤ), 0⟩ := rfl
  have hz_eq : z = ((p ^ r : ℕ) : GaussianInt) * z' := by
    rw [hpr_eq]
    apply Zsqrtd.ext
    · simp [z', hre']
    · simp [z', him']
  have hz'_ne : z' ≠ 0 := fun e => hz (by rw [hz_eq, e, mul_zero])
  have hnot_both : ¬ ((p : ℤ) ∣ z'.re ∧ (p : ℤ) ∣ z'.im) := by
    rintro ⟨h1, h2⟩
    have hd1 : p ∣ re'.natAbs := Int.natCast_dvd.mp h1
    have hd2 : p ∣ im'.natAbs := Int.natCast_dvd.mp h2
    have hdg : p ^ (r + 1) ∣ g := by
      have hre_nat : z.re.natAbs = p ^ r * re'.natAbs := by
        rw [hre', Int.natAbs_mul, Int.natAbs_natCast]
      have him_nat : z.im.natAbs = p ^ r * im'.natAbs := by
        rw [him', Int.natAbs_mul, Int.natAbs_natCast]
      rw [pow_succ]
      exact Nat.dvd_gcd (hre_nat ▸ Nat.mul_dvd_mul_left _ hd1)
        (him_nat ▸ Nat.mul_dvd_mul_left _ hd2)
    have hle := (hp.out.pow_dvd_iff_le_factorization hg_pos.ne').mp hdg
    omega
  have hu1_or_u2 : VExact p (embG i hi z') 0 ∨
      VExact p (embG (-i) (by rw [neg_sq]; exact hi) z') 0 := by
    obtain ⟨v1, hv1⟩ := VExact.exists (p := p) (embG_ne_zero i hi hz'_ne)
    obtain ⟨v2, hv2⟩ := VExact.exists (p := p)
      (embG_ne_zero (-i) (by rw [neg_sq]; exact hi) hz'_ne)
    have hv1_nn : 0 ≤ v1 := hv1.bound_iff.mp (hJ0 z').val
    have hv2_nn : 0 ≤ v2 := hv2.bound_iff.mp (hJ0' z').val
    by_contra! hnot
    have hv1_pos : 0 < v1 := lt_of_le_of_ne hv1_nn (fun e => hnot.1 (e ▸ hv1))
    have hv2_pos : 0 < v2 := lt_of_le_of_ne hv2_nn (fun e => hnot.2 (e ▸ hv2))
    let m0 := min v1 v2
    have hm0 : 0 < m0 := lt_min hv1_pos hv2_pos
    have hsum : embG i hi z' + embG (-i) (by rw [neg_sq]; exact hi) z' =
        (2 : PadicAlgCl p) * (z'.re : PadicAlgCl p) := by
      simp only [embG_apply]; ring
    have hdiff : embG i hi z' - embG (-i) (by rw [neg_sq]; exact hi) z' =
        (2 : PadicAlgCl p) * (z'.im : PadicAlgCl p) * i := by
      simp only [embG_apply]; ring
    have hb_re : VBound p (z'.re : PadicAlgCl p) m0 := by
      have h2 := OrderTriple.two_unit (p := p) hp2
      have hadd := (hv1.bound.mono (min_le_left v1 v2)).add (hv2.bound.mono (min_le_right v1 v2))
      rw [hsum, ← zero_add (min v1 v2)] at hadd
      exact h2.cancel_left hadd
    have hb_im : VBound p (z'.im : PadicAlgCl p) m0 := by
      have h2i : VExact p ((2 : PadicAlgCl p) * i) 0 := by
        have h := (OrderTriple.two_unit (p := p) hp2).mul hiJ.val
        rwa [zero_add] at h
      have hsub := (hv1.bound.mono (min_le_left v1 v2)).sub (hv2.bound.mono (min_le_right v1 v2))
      rw [hdiff, show (2 : PadicAlgCl p) * (z'.im : PadicAlgCl p) * i =
        ((2 : PadicAlgCl p) * i) * (z'.im : PadicAlgCl p) by ring, ← zero_add (min v1 v2)] at hsub
      exact h2i.cancel_left hsub
    have hd_re : (p : ℤ) ∣ z'.re := by
      by_cases h0 : z'.re = 0
      · simp [h0]
      · have hv := (OrderTriple.int_jet (p := p) (X := z'.re) rfl (Int.natAbs_pos.mpr h0)).val
        have hpos : (0 : ℝ) < (z'.re.natAbs.factorization p : ℝ) := hm0.trans_le (hv.bound_iff.mp hb_re)
        have hposN : 0 < z'.re.natAbs.factorization p := by exact_mod_cast hpos
        exact Int.natCast_dvd.mpr (Nat.dvd_of_factorization_pos hposN.ne')
    have hd_im : (p : ℤ) ∣ z'.im := by
      by_cases h0 : z'.im = 0
      · simp [h0]
      · have hv := (OrderTriple.int_jet (p := p) (X := z'.im) rfl (Int.natAbs_pos.mpr h0)).val
        have hpos : (0 : ℝ) < (z'.im.natAbs.factorization p : ℝ) := hm0.trans_le (hv.bound_iff.mp hb_im)
        have hposN : 0 < z'.im.natAbs.factorization p := by exact_mod_cast hpos
        exact Int.natCast_dvd.mpr (Nat.dvd_of_factorization_pos hposN.ne')
    exact hnot_both ⟨hd_re, hd_im⟩
  let s := (gN z').factorization p
  have hN_eq : gN z = (p ^ r) ^ 2 * gN z' := by
    rw [hz_eq, gN_mul, hpr_eq]
    have hnat : gN ⟨(p ^ r : ℤ), 0⟩ = (p ^ r) ^ 2 := by
      unfold gN; simp only [Zsqrtd.norm_def, mul_zero, sub_zero, sq]
      rw [← Nat.cast_pow, ← Nat.cast_mul, Int.natAbs_natCast]
    rw [hnat]
  have hfac : (gN z).factorization p = 2 * r + s := by
    rw [hN_eq, Nat.factorization_mul (pow_ne_zero 2 (pow_ne_zero r hp.out.ne_zero))
        (gN_pos_iff.mpr hz'_ne).ne',
        Finsupp.add_apply, ← pow_mul, Nat.Prime.factorization_pow hp.out, Finsupp.single_eq_same]
    ring
  have hNz'_jet : JExact (gN z' : PadicAlgCl p) s (if s = 0 then 0 else (s : ℝ) - 1) := by
    by_cases hs : s = 0
    · simp only [hs, ↓reduceIte, Nat.cast_zero]
      have hnd : ¬ p ∣ gN z' := by
        intro hdiv
        have := hp.out.factorization_pos_of_dvd (gN_pos_iff.mpr hz'_ne).ne' hdiv
        omega
      simpa using OrderTriple.int_unit (p := p) (X := gN z') (Int.natAbs_natCast _)
        (gN_pos_iff.mpr hz'_ne) hnd
    · simp only [hs, ↓reduceIte]
      simpa using OrderTriple.int_jet (p := p) (X := gN z') (Int.natAbs_natCast _)
        (gN_pos_iff.mpr hz'_ne)
  have hpr_jet : JExact ((p ^ r : ℕ) : PadicAlgCl p) r (if r = 0 then 0 else (r : ℝ) - 1) := by
    by_cases hr : r = 0
    · simp [hr, JExact.one]
    · simp only [hr, ↓reduceIte]
      have h1 := (JExact.self (p := p)).pow_loss r
      simpa [Nat.cast_pow] using h1
  have hmul_step : ∀ {x : PadicAlgCl p} {k : ℕ},
      JExact x k (if k = 0 then 0 else (k : ℝ) - 1) →
      JExact (((p ^ r : ℕ) : PadicAlgCl p) * x) ((r + k : ℕ) : ℝ)
        (if r + k = 0 then 0 else ((r + k : ℕ) : ℝ) - 1) := by
    intro x k hx
    by_cases hr : r = 0
    · simp only [hr, pow_zero, Nat.cast_one, one_mul, zero_add]
      exact hx
    · by_cases hk : k = 0
      · subst hk
        simp only [add_zero, hr, ↓reduceIte, Nat.cast_zero] at hpr_jet hx ⊢
        simpa using (hpr_jet.mul hx).mono (by simp)
      · have hrk : r + k ≠ 0 := by omega
        simp only [hr, hk, hrk, ↓reduceIte] at hpr_jet hx ⊢
        rw [Nat.cast_add]
        exact hpr_jet.mul_loss hx
  have hemb_mul (j : PadicAlgCl p) (hj : j ^ 2 = -1) :
      embG j hj z = ((p ^ r : ℕ) : PadicAlgCl p) * embG j hj z' := by
    rw [hz_eq, map_mul, map_natCast]
  rcases hu1_or_u2 with hu1 | hu2
  · have hJ1' : JExact (embG i hi z') 0 0 := (hJ0 z').exact hu1
    have hJ2' : JExact (embG (-i) (by rw [neg_sq]; exact hi) z') s
        (if s = 0 then 0 else (s : ℝ) - 1) := by
      have heq : embG (-i) (by rw [neg_sq]; exact hi) z' = (gN z' : PadicAlgCl p) / embG i hi z' :=
        (eq_div_iff hu1.ne).mpr (by rw [mul_comm]; exact embG_mul_conj i hi z')
      rw [heq]
      by_cases hs : s = 0
      · simp only [hs, ↓reduceIte, Nat.cast_zero] at hNz'_jet ⊢
        simpa using hNz'_jet.div hJ1'
      · simp only [hs, ↓reduceIte] at hNz'_jet ⊢
        simpa using hNz'_jet.div_loss (hJ1'.mono (by norm_num))
    refine ⟨r, r + s, by omega, ?_, ?_⟩
    · rw [hemb_mul i hi]
      simpa using hmul_step (k := 0) hJ1'
    · rw [hemb_mul (-i) _]
      exact hmul_step hJ2'
  · have hJ2' : JExact (embG (-i) (by rw [neg_sq]; exact hi) z') 0 0 := (hJ0' z').exact hu2
    have hJ1' : JExact (embG i hi z') s (if s = 0 then 0 else (s : ℝ) - 1) := by
      have heq : embG i hi z' = (gN z' : PadicAlgCl p) / embG (-i) (by rw [neg_sq]; exact hi) z' :=
        (eq_div_iff hu2.ne).mpr (embG_mul_conj i hi z')
      rw [heq]
      by_cases hs : s = 0
      · simp only [hs, ↓reduceIte, Nat.cast_zero] at hNz'_jet ⊢
        simpa using hNz'_jet.div hJ2'
      · simp only [hs, ↓reduceIte] at hNz'_jet ⊢
        simpa using hNz'_jet.div_loss (hJ2'.mono (by norm_num))
    refine ⟨r + s, r, by omega, ?_, ?_⟩
    · rw [hemb_mul i hi]
      exact hmul_step hJ1'
    · rw [hemb_mul (-i) _]
      simpa using hmul_step (k := 0) hJ2'

lemma coprime_not_both_pos {p : ℕ} [Fact p.Prime] {i : PadicAlgCl p} (hi : i ^ 2 = -1)
    {a b : GaussianInt} (hcop : IsCoprime a b) {ka kb : ℝ}
    (ha : VExact p (embG i hi a) ka) (hb : VExact p (embG i hi b) kb) :
    ¬ (0 < ka ∧ 0 < kb) := by
  rintro ⟨hka, hkb⟩
  obtain ⟨u, v, huv⟩ := hcop
  have hu : VBound p (embG i hi u) 0 := by
    rw [embG_apply]
    exact (JBound.intCast u.re).val.add
      (by simpa using (JBound.intCast u.im).val.mul (OrderTriple.i_val hi).bound)
  have hv : VBound p (embG i hi v) 0 := by
    rw [embG_apply]
    exact (JBound.intCast v.re).val.add
      (by simpa using (JBound.intCast v.im).val.mul (OrderTriple.i_val hi).bound)
  have h1 : VBound p (1 : PadicAlgCl p) (min ka kb) := by
    have hmap := congrArg (embG i hi) huv
    rw [map_add, map_mul, map_mul, map_one] at hmap
    rw [← hmap]
    have hA : VBound p (embG i hi u * embG i hi a) ka := by simpa using hu.mul ha.bound
    have hB : VBound p (embG i hi v * embG i hi b) kb := by simpa using hv.mul hb.bound
    exact (hA.mono (min_le_left _ _)).add (hB.mono (min_le_right _ _))
  have hle := VExact.one.bound_iff.mp h1
  linarith [lt_min hka hkb]

lemma embG_pow_jet {p : ℕ} [Fact p.Prime] {x : PadicAlgCl p} {k m : ℕ}
    (hx : JExact x k (if k = 0 then 0 else (k : ℝ) - 1)) :
    JExact (x ^ m) (m * k : ℕ) (if k = 0 then 0 else ((m * k : ℕ) : ℝ) - 1) := by
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, Nat.cast_zero, mul_zero] at hx ⊢
    have h := (show JExact x 0 (0 - 0) by simpa using hx).pow_loss m
    simpa using h
  · simp only [hk, ↓reduceIte] at hx ⊢
    simpa [Nat.cast_mul] using hx.pow_loss m

lemma embG_three_jet {p : ℕ} [Fact p.Prime] (hp : p = 3)
    {i : PadicAlgCl p} (hi : i ^ 2 = -1) (z : GaussianInt) (hz : z ≠ 0) :
    ∃ k : ℕ, 2 * k = (gN z).factorization 3 ∧
      JExact (embG i hi z) k (if k = 0 then 0 else (k : ℝ) - 1) := by
  obtain ⟨k₁, k₂, hsum, h1, h2⟩ := odd_p_embG_jets (by omega) hi z hz
  have heq : k₁ = k₂ := by
    have hne_both : ∀ w : GaussianInt, ¬ 3 ∣ gN w →
        VExact p (embG i hi w) 0 ∧ VExact p (embG (-i) (by rw [neg_sq]; exact hi) w) 0 := by
      intro w hnd
      have hw_ne : w ≠ 0 := fun e => hnd (by simp [e, gN])
      have hN0 : VExact p (gN w : PadicAlgCl p) 0 := by
        simpa [hp] using (OrderTriple.int_unit (p := p) (X := gN w)
          (Int.natAbs_natCast _) (gN_pos_iff.mpr hw_ne) (by rwa [hp])).val
      have hmul := embG_mul_conj i hi w
      have hb1 : VBound p (embG i hi w) 0 := embG_val_nonneg hi w
      have hb2 : VBound p (embG (-i) (by rw [neg_sq]; exact hi) w) 0 :=
        embG_val_nonneg (by rw [neg_sq]; exact hi) w
      obtain ⟨v1, hv1⟩ := VExact.exists (p := p) (embG_ne_zero i hi hw_ne)
      obtain ⟨v2, hv2⟩ := VExact.exists (p := p) (embG_ne_zero (-i) (by rw [neg_sq]; exact hi) hw_ne)
      have h1_nn : 0 ≤ v1 := hv1.bound_iff.mp hb1
      have h2_nn : 0 ≤ v2 := hv2.bound_iff.mp hb2
      have hadd := (hv1.mul hv2).unique (hmul.symm ▸ hN0)
      exact ⟨by rwa [show v1 = 0 by linarith] at hv1, by rwa [show v2 = 0 by linarith] at hv2⟩
    obtain ⟨m, hm⟩ := three_val_even z hz
    have pull : ∀ (n : ℕ) (w : GaussianInt), (gN w).factorization 3 = 2 * n → w ≠ 0 →
        ∃ w' : GaussianInt, w = ((3 ^ n : ℕ) : GaussianInt) * w' ∧ ¬ 3 ∣ gN w' := by
      intro n
      induction n with
      | zero =>
        intro w hfac hwne
        refine ⟨w, by simp, fun hd => ?_⟩
        have := Nat.prime_three.factorization_pos_of_dvd (gN_pos_iff.mpr hwne).ne' hd
        omega
      | succ n ih =>
        intro w hfac hwne
        have h3 : 3 ∣ gN w := Nat.dvd_of_factorization_pos (by omega)
        obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := three_inert_dvd h3
        let w₁ : GaussianInt := ⟨r, s⟩
        have hw_eq : w = (3 : GaussianInt) * w₁ := by apply Zsqrtd.ext <;> simp [w₁, hr, hs]
        have hw1_ne : w₁ ≠ 0 := fun e => hwne (by rw [hw_eq, e, mul_zero])
        have hN : gN w = 9 * gN w₁ := by rw [hw_eq, gN_mul, show gN 3 = 9 by decide]
        have hfac1 : (gN w₁).factorization 3 = 2 * n := by
          have h9 : (9 : ℕ).factorization 3 = 2 := by
            rw [show (9 : ℕ) = 3 ^ 2 by decide, Nat.Prime.factorization_pow Nat.prime_three]; simp
          rw [hN, Nat.factorization_mul (by decide) (gN_pos_iff.mpr hw1_ne).ne',
              Finsupp.add_apply, h9] at hfac
          omega
        obtain ⟨w', hw'eq, hnd⟩ := ih w₁ hfac1 hw1_ne
        refine ⟨w', ?_, hnd⟩
        rw [hw_eq, hw'eq, ← mul_assoc]
        congr 1
        push_cast; ring
    obtain ⟨w', hw'eq, hnd⟩ := pull m z (by omega) hz
    obtain ⟨hu1, hu2⟩ := hne_both w' hnd
    have hv3m : VExact p ((3 ^ m : ℕ) : PadicAlgCl p) m := by
      rw [Nat.cast_pow]
      simpa using (OrderTriple.val_three hp).pow m
    have he1 : embG i hi z = ((3 ^ m : ℕ) : PadicAlgCl p) * embG i hi w' := by
      rw [hw'eq, map_mul, map_natCast]
    have he2 : embG (-i) (by rw [neg_sq]; exact hi) z =
        ((3 ^ m : ℕ) : PadicAlgCl p) * embG (-i) (by rw [neg_sq]; exact hi) w' := by
      rw [hw'eq, map_mul, map_natCast]
    have hk1 : (k₁ : ℝ) = m := h1.val.unique (by rw [he1]; simpa using hv3m.mul hu1)
    have hk2 : (k₂ : ℝ) = m := h2.val.unique (by rw [he2]; simpa using hv3m.mul hu2)
    have : (k₁ : ℝ) = k₂ := hk1.trans hk2.symm
    exact_mod_cast this
  subst heq
  rw [hp] at hsum
  exact ⟨k₁, by omega, h1⟩

/-! ### Section 3b: Two-adic valuation and jet calculus for GaussianInt -/

lemma embG_two_odd_even_im {p : ℕ} [Fact p.Prime] (hp : p = 2)
    {i : PadicAlgCl p} (hi : i ^ 2 = -1) {z : GaussianInt}
    (hre : ¬ (2 : ℤ) ∣ z.re) (him : (2 : ℤ) ∣ z.im) :
    JExact (embG i hi z) 0 0 := by
  obtain ⟨k, hk⟩ := him
  have h2 : VExact p (2 : PadicAlgCl p) 1 := by simpa [hp] using (VExact.two (p := p))
  have h2J : JBound (2 : PadicAlgCl p) 1 0 := (JBound.natCast 2).tighten h2.bound
  have hiJ : JBound i 0 (-1) := by
    simpa using (OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)).bound
  have hkJ : JBound (k : PadicAlgCl p) 0 0 := JBound.intCast k
  have hterm : JBound ((2 : PadicAlgCl p) * (k : PadicAlgCl p) * i) 1 0 := by
    have h2k : JBound ((2 : PadicAlgCl p) * (k : PadicAlgCl p)) 1 0 := by
      simpa using h2J.mul hkJ
    simpa using (h2k.mul hiJ).mono le_rfl (le_min (by norm_num) (by norm_num))
  have hre_ne : z.re ≠ 0 := fun e => hre (by simp [e])
  have hre_nd : ¬ p ∣ z.re.natAbs := by
    rw [hp]; exact fun hd => hre (Int.natCast_dvd.mpr hd)
  have hreJ : JExact (z.re : PadicAlgCl p) 0 0 :=
    OrderTriple.int_unit (p := p) (X := z.re) rfl (Int.natAbs_pos.mpr hre_ne) hre_nd
  have heq : embG i hi z = (z.re : PadicAlgCl p) + (2 : PadicAlgCl p) * (k : PadicAlgCl p) * i := by
    rw [embG_apply, hk]; push_cast; ring
  rw [heq]
  simpa using hreJ.add_of_lt hterm (by norm_num)

lemma embG_two_unit_sq {p : ℕ} [Fact p.Prime] (hp : p = 2)
    {i : PadicAlgCl p} (hi : i ^ 2 = -1) {z : GaussianInt} (hnd : ¬ 2 ∣ gN z) :
    JExact (embG i hi (z ^ 2)) 0 0 := by
  have hpar : ¬ (2 : ℤ) ∣ (z.re - z.im) := mt two_dvd_gN_iff.mpr hnd
  have hre2 : ¬ (2 : ℤ) ∣ (z ^ 2).re := by
    have : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by simp [sq]; ring
    rw [this]; intro ⟨k, hk⟩
    have : (z.re - z.im) * (z.re + z.im) = 2 * k := by linarith
    have h2 : (z.re - z.im) % 2 = 1 := by omega
    have h2' : (z.re + z.im) % 2 = 1 := by omega
    have : ((z.re - z.im) * (z.re + z.im)) % 2 = 1 := by
      rw [Int.mul_emod, h2, h2']; decide
    omega
  have him2 : (2 : ℤ) ∣ (z ^ 2).im := by
    refine ⟨z.re * z.im, ?_⟩
    simp [sq]; ring
  exact embG_two_odd_even_im hp hi hre2 him2

lemma embG_two_unit_rough {p : ℕ} [Fact p.Prime] (hp : p = 2)
    {i : PadicAlgCl p} (hi : i ^ 2 = -1) {z : GaussianInt} (hnd : ¬ 2 ∣ gN z) :
    JExact (embG i hi z) 0 (-1) := by
  have hsq := embG_two_unit_sq hp hi hnd
  rw [map_pow] at hsq
  simpa using OrderTriple.root_square hsq

lemma embG_two_even_factor (z : GaussianInt) (hz : z ≠ 0) :
    ∃ (k : ℕ) (z' : GaussianInt), k = (gN z).factorization 2 ∧ ¬ 2 ∣ gN z' ∧
      z = (⟨1, 1⟩ : GaussianInt) ^ k * z' := by
  induction hn : gN z using Nat.strong_induction_on generalizing z with
  | _ m ih =>
    subst hn
    by_cases h2 : 2 ∣ gN z
    · obtain ⟨w, hw⟩ := one_add_i_dvd_iff.mpr h2
      have hw_ne : w ≠ 0 := fun e => hz (by rw [hw, e, mul_zero])
      have hN : gN z = 2 * gN w := by
        rw [hw, gN_mul, show gN ⟨1, 1⟩ = 2 by decide]
      have hlt : gN w < gN z := by
        have hp : 0 < gN w := gN_pos_iff.mpr hw_ne
        omega
      obtain ⟨k, z', hk, hnd, hwz⟩ := ih (gN w) hlt w hw_ne rfl
      refine ⟨k + 1, z', ?_, hnd, ?_⟩
      · rw [hN, Nat.factorization_mul (by decide) (gN_pos_iff.mpr hw_ne).ne', Finsupp.add_apply,
            Nat.Prime.factorization_self Nat.prime_two]
        omega
      · rw [hw, hwz, pow_succ', mul_assoc]
    · refine ⟨0, z, ?_, h2, by simp⟩
      rw [Nat.factorization_eq_zero_of_not_dvd h2]

lemma embG_two_pow_jet {p : ℕ} [Fact p.Prime] (hp : p = 2)
    {i : PadicAlgCl p} (hi : i ^ 2 = -1) (z : GaussianInt) (hz : z ≠ 0)
    {m : ℕ} (hm : 2 ≤ m) (h2 : 2 ∣ gN z) :
    let k := (gN z).factorization 2
    JExact (embG i hi (z ^ m)) ((m * k : ℕ) / 2 : ℝ)
      ((m * k : ℕ) / 2 - (if Even k then (1 : ℝ) else 3 / 2)) := by
  obtain ⟨k, z', hk, hnd, hzeq⟩ := embG_two_even_factor z hz
  have hk_pos : 1 ≤ k := by
    rw [hk]
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr hz).ne' h2
  have h2val : VExact p (2 : PadicAlgCl p) 1 := by simpa [hp] using (VExact.two (p := p))
  have h1i_val : VExact p (1 + i) (1 / 2) := OrderTriple.val_one_i hi h2val
  have h1i_sq : (embG i hi ⟨1, 1⟩) ^ 2 = (2 : PadicAlgCl p) * i := by
    simp only [embG_apply]; push_cast; linear_combination hi
  have h1i_eq : embG i hi ⟨1, 1⟩ = 1 + i := by simp [embG_apply]
  have h2J : JExact (2 : PadicAlgCl p) 1 (1 - 1) := by
    simpa [hp] using (JExact.self (p := p))
  have hiJ : JExact i 0 (-1) := by
    simpa using OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)
  have hz'J : JExact (embG i hi z') 0 (-1) := embG_two_unit_rough hp hi hnd
  have hz'2J : JExact (embG i hi z' ^ 2) 0 0 := by
    rw [← map_pow]; exact embG_two_unit_sq hp hi hnd
  dsimp only
  rw [← hk]
  rcases Nat.even_or_odd k with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hkq : k = 2 * q := by omega
    have hq_pos : 1 ≤ q := by omega
    have hev : Even k := ⟨q, hq⟩
    simp only [hev, ↓reduceIte]
    have hz_emb : embG i hi z = (2 : PadicAlgCl p) ^ q * (i ^ q * embG i hi z') := by
      rw [hzeq, map_mul, map_pow, hkq, pow_mul, h1i_sq, mul_pow, mul_assoc]
    have h2q : JExact ((2 : PadicAlgCl p) ^ q) q ((q : ℝ) - 1) := by
      simpa using h2J.pow_loss q
    have huq : JExact (i ^ q * embG i hi z') 0 (0 - 1) := by
      have hiq : JExact (i ^ q) 0 (0 - 1) := by
        simpa using (show JExact i 0 (0 - 1) by simpa using hiJ).pow_loss q
      simpa using hiq.mul_loss (show JExact (embG i hi z') 0 (0 - 1) by simpa using hz'J)
    have hzJ : JExact (embG i hi z) q ((q : ℝ) - 1) := by
      rw [hz_emb]
      simpa using h2q.mul_loss huq
    have hzm : JExact (embG i hi (z ^ m)) (m * q : ℝ) ((m * q : ℝ) - 1) := by
      rw [map_pow]; exact hzJ.pow_loss m
    have hcast : ((m * k : ℕ) : ℝ) / 2 = (m : ℝ) * (q : ℝ) := by
      rw [hkq, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
    rw [hcast]
    exact hzm
  · have hodd : ¬ Even k := Nat.not_even_iff_odd.mpr ⟨q, hq⟩
    simp only [hodd, ↓reduceIte]
    have h2q1 : JExact ((2 : PadicAlgCl p) ^ (2 * q + 1)) (2 * q + 1 : ℕ)
        (((2 * q + 1 : ℕ) : ℝ) - 1) := by
      simpa using h2J.pow_loss (2 * q + 1)
    have hz2_emb : embG i hi z ^ 2 = (2 : PadicAlgCl p) ^ (2 * q + 1) *
        (i ^ (2 * q + 1) * embG i hi z' ^ 2) := by
      rw [hzeq, map_mul, map_pow, mul_pow, ← pow_mul,
          show k * 2 = 2 * (2 * q + 1) by omega, pow_mul, h1i_sq, mul_pow, mul_assoc]
    have hz2J : JExact (embG i hi z ^ 2) (k : ℝ) ((k : ℝ) - 1) := by
      rw [hz2_emb]
      have hiu : JExact (i ^ (2 * q + 1) * embG i hi z' ^ 2) 0 (0 - 1) := by
        have hiq : JExact (i ^ (2 * q + 1)) 0 (0 - 1) := by
          simpa using (show JExact i 0 (0 - 1) by simpa using hiJ).pow_loss (2 * q + 1)
        simpa using hiq.mul_loss (hz'2J.mono (by norm_num))
      have hprod := h2q1.mul_loss hiu
      have hkqR : ((2 * q + 1 : ℕ) : ℝ) = k := by exact_mod_cast hq.symm
      simpa [hkqR] using hprod
    have hz_emb : embG i hi z = (2 : PadicAlgCl p) ^ q * ((1 + i) * (i ^ q * embG i hi z')) := by
      rw [hzeq, map_mul, map_pow, hq, pow_succ, pow_mul, h1i_sq, mul_pow, h1i_eq]
      ring
    have hzJ : JExact (embG i hi z) ((k : ℝ) / 2) ((k : ℝ) / 2 - 3 / 2) := by
      rw [hz_emb]
      have h1iJ : JExact (1 + i) (1 / 2) (-1) :=
        ((JExact.one.bound.mono le_rfl (by norm_num)).add hiJ.bound).exact h1i_val
      have hiq : JExact (i ^ q) 0 (-1) := by
        simpa using (show JExact i 0 (0 - 1) by simpa using hiJ).pow_loss q
      have htail : JExact ((1 + i) * (i ^ q * embG i hi z')) (1 / 2) (-1) := by
        have hiu : JExact (i ^ q * embG i hi z') 0 (-1) := by
          simpa using (show JExact (i ^ q) 0 (0 - 1) by simpa using hiq).mul_loss
            (show JExact (embG i hi z') 0 (0 - 1) by simpa using hz'J)
        simpa using (h1iJ.mul hiu).mono (by norm_num)
      have h2q : JExact ((2 : PadicAlgCl p) ^ q) q ((q : ℝ) - 1) := by
        simpa using h2J.pow_loss q
      have hprod := h2q.mul htail
      have hval : (q : ℝ) + 1 / 2 = (k : ℝ) / 2 := by
        have : (k : ℝ) = 2 * q + 1 := by exact_mod_cast hq
        linarith
      rw [hval] at hprod
      exact hprod.mono (le_min (by linarith) (by linarith))
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hm2 : m = 2 * r := by omega
      have hzm : JExact (embG i hi (z ^ m)) ((r : ℝ) * k) ((r : ℝ) * k - 1) := by
        rw [map_pow, hm2, pow_mul]
        simpa using hz2J.pow_loss r
      have hcast : ((m * k : ℕ) : ℝ) / 2 = (r : ℝ) * k := by
        rw [hm2, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]; ring
      rw [hcast]
      exact hzm.mono (by linarith)
    · have hr_pos : 1 ≤ r := by omega
      have hzr : JExact (embG i hi z ^ (2 * r)) ((r : ℝ) * k) ((r : ℝ) * k - 1) := by
        rw [pow_mul]; simpa using hz2J.pow_loss r
      have hzm : JExact (embG i hi (z ^ m)) ((r : ℝ) * k + (k : ℝ) / 2)
          ((r : ℝ) * k + (k : ℝ) / 2 - 3 / 2) := by
        rw [map_pow, hr, pow_succ]
        exact (hzr.mul hzJ).mono (le_min (by linarith) (by linarith))
      have hcast : ((m * k : ℕ) : ℝ) / 2 = (r : ℝ) * k + (k : ℝ) / 2 := by
        rw [hr, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring
      rw [hcast]
      exact hzm

/-! ### Section 4: Splitting lemmas (X-cover and D-cover) over GaussianInt -/

private lemma not_sq_three_gauss {K : Type*} [Field K] [CharZero K] {i : K} (hi : i ^ 2 = -1)
    {u v : ℚ} (h : ((u : K) + (v : K) * i) ^ 2 = 3) : False := by
  have heq : ((u ^ 2 - v ^ 2 - 3 : ℚ) : K) + ((2 * u * v : ℚ) : K) * i = 0 := by
    push_cast; linear_combination h - (v : K) ^ 2 * hi
  have him : 2 * u * v = 0 := by
    by_contra hne
    have hneK : ((2 * u * v : ℚ) : K) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have hi_rat : i = -(((u ^ 2 - v ^ 2 - 3) / (2 * u * v) : ℚ) : K) := by
      rw [Rat.cast_div, eq_neg_iff_add_eq_zero, add_comm, div_add' _ _ _ hneK,
          div_eq_zero_iff]
      left; linear_combination heq
    have hsq : (((u ^ 2 - v ^ 2 - 3) / (2 * u * v) : ℚ) : K) ^ 2 = -1 := by
      have := congrArg (fun z : K => z ^ 2) hi_rat
      rw [hi, neg_sq] at this
      exact this.symm
    have hq : ((u ^ 2 - v ^ 2 - 3) / (2 * u * v)) ^ 2 = (-1 : ℚ) := by
      apply Rat.cast_injective (α := K)
      rw [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      exact hsq
    nlinarith [sq_nonneg ((u ^ 2 - v ^ 2 - 3) / (2 * u * v))]
  have hre : u ^ 2 - v ^ 2 - 3 = 0 := by
    rw [him, Rat.cast_zero, zero_mul, add_zero] at heq
    exact Rat.cast_injective (α := K) (by simpa using heq)
  rcases mul_eq_zero.mp (show u * v = 0 by linarith) with hu | hv
  · subst hu; nlinarith [sq_nonneg v]
  · subst hv
    have hs : IsSquare ((3 : ℕ) : ℚ) := ⟨u, by push_cast; linarith⟩
    exact (irrational_sqrt_natCast_iff.mp Nat.prime_three.irrational_sqrt)
      (Rat.isSquare_natCast_iff.mp hs)

private lemma rat_add_i_eq_zero {K : Type*} [Field K] [CharZero K] {i : K} (hi : i ^ 2 = -1)
    {u v : ℚ} (h : (u : K) + (v : K) * i = 0) : u = 0 ∧ v = 0 := by
  have hv : v = 0 := by
    by_contra hne
    have hneK : (v : K) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have hi_eq : i = -((u / v : ℚ) : K) := by
      rw [Rat.cast_div, eq_neg_iff_add_eq_zero, add_comm, div_add' _ _ _ hneK, div_eq_zero_iff]
      left; linear_combination h
    have hq : (u / v) ^ 2 = (-1 : ℚ) := by
      apply Rat.cast_injective (α := K)
      have := congrArg (fun z : K => z ^ 2) hi_eq
      rw [hi, neg_sq] at this
      rw [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      exact this.symm
    nlinarith [sq_nonneg (u / v)]
  subst hv
  rw [Rat.cast_zero, zero_mul, add_zero] at h
  exact ⟨Rat.cast_injective (α := K) (by simpa using h), rfl⟩

private lemma gauss_div_rat {K : Type*} [Field K] [CharZero K] {i : K} (hi : i ^ 2 = -1)
    (X Y : GaussianInt) (hY : Y ≠ 0) :
    ∃ q₀ q₁ : ℚ, embG i hi X / embG i hi Y = (q₀ : K) + (q₁ : K) * i := by
  let q₀ : ℚ := (X.re * Y.re + X.im * Y.im : ℤ) / (gN Y : ℚ)
  let q₁ : ℚ := (X.im * Y.re - X.re * Y.im : ℤ) / (gN Y : ℚ)
  refine ⟨q₀, q₁, ?_⟩
  have hYne := embG_ne_zero i hi hY
  have hNpos : (0 : ℚ) < gN Y := by exact_mod_cast gN_pos_iff.mpr hY
  have hNne : ((gN Y : ℚ) : K) ≠ 0 := Rat.cast_ne_zero.mpr hNpos.ne'
  have hmul := embG_mul_conj i hi Y
  rw [div_eq_iff hYne]
  dsimp only [q₀, q₁]
  push_cast
  have hNeq : (gN Y : K) = (Y.re : K) ^ 2 + (Y.im : K) ^ 2 := by
    have : ((gN Y : ℤ) : K) = (Y.re : K) ^ 2 + (Y.im : K) ^ 2 := by
      rw [gN_eq_sq]; push_cast; ring
    simpa using this
  field_simp [show (gN Y : K) ≠ 0 by simpa using hNne]
  simp only [embG_apply]
  linear_combination ((X.re : K) * (Y.im : K) ^ 2 - (X.im : K) * (Y.re : K) * (Y.im : K)) * hi +
    ((X.re : K) + (X.im : K) * i) * hNeq

private lemma fourth_diff_aux {K : Type*} [CommRing K] {i : K} (hi : i ^ 2 = -1) (v : K) :
    (v - i) ^ 4 = (v ^ 2 - 1) ^ 2 - 4 * v ^ 2 - 4 * i * v * (v ^ 2 - 1) := by
  linear_combination (i ^ 2 - 4 * i * v + 6 * v ^ 2 - 1) * hi

lemma x_split_gauss {w i x y u : Qbar} {X Y : GaussianInt}
    (hw : Shape.hex.Root w) (hi : i ^ 2 = -1) (hXY : X ≠ Y)
    (hx : x ^ 4 = embG i hi X) (hy : y ^ 4 = embG i hi Y)
    (hv : u ^ 3 * (x - y) = i * (x + y)) (hu : u ^ 3 ≠ 0) :
    Nonrational w u ∧ CanSplit i w (Quadratic.slope w u) := by
  have hXY_emb : embG i hi X - embG i hi Y ≠ 0 := by
    rw [← map_sub]; exact embG_ne_zero i hi (sub_ne_zero.mpr hXY)
  have hrel (ρ r : Qbar) (hρ : ρ ^ 2 = -3) (he : (u ^ 3) ^ 2 - 1 = ρ * r * u ^ 3) :
      (embG i hi X - embG i hi Y) * (-3 * r ^ 2 - 4) =
        i * ρ * (4 * r * (embG i hi X + embG i hi Y)) := by
    have ht : (u ^ 3 - i) * x = (u ^ 3 + i) * y := by linear_combination hv
    have h4 := congrArg (fun z : Qbar => z ^ 4) ht
    have hp := fourth_diff_aux (show (-i) ^ 2 = -1 by rw [neg_sq, hi]) (u ^ 3)
    rw [sub_neg_eq_add] at hp
    simp only [mul_pow, hx, hy] at h4
    rw [fourth_diff_aux hi (u ^ 3), hp, he, mul_pow, mul_pow, hρ] at h4
    apply mul_right_cancel₀ (pow_ne_zero 2 hu)
    linear_combination h4
  have havoid : Avoid (u ^ 3) := by
    intro ρ hρ r he
    have heq := hrel ρ (r : Qbar) hρ he
    have hα_ne : (embG i hi X - embG i hi Y) * (-3 * (r : Qbar) ^ 2 - 4) ≠ 0 := by
      refine mul_ne_zero hXY_emb ?_
      have hq : (-3 * r ^ 2 - 4 : ℚ) ≠ 0 := by nlinarith [sq_nonneg r]
      exact_mod_cast hq
    have hβ_ne : (4 * (r : Qbar) * (embG i hi X + embG i hi Y)) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at heq
      exact hα_ne heq
    have hXY_add_ne : X + Y ≠ 0 := by
      intro h0
      apply hβ_ne
      rw [← map_add, h0, map_zero, mul_zero]
    obtain ⟨q₀, q₁, hq⟩ := gauss_div_rat hi (X - Y) (X + Y) hXY_add_ne
    have hr0 : r ≠ 0 := by
      rintro rfl; simp at hβ_ne
    let a0 : ℚ := q₀ * (-3 * r ^ 2 - 4) / (4 * r)
    let a1 : ℚ := q₁ * (-3 * r ^ 2 - 4) / (4 * r)
    have hquot : ((a0 : Qbar) + (a1 : Qbar) * i) = i * ρ := by
      have hdiv : ((embG i hi X - embG i hi Y) * (-3 * (r : Qbar) ^ 2 - 4)) /
          (4 * (r : Qbar) * (embG i hi X + embG i hi Y)) = i * ρ :=
        (div_eq_iff hβ_ne).mpr (by linear_combination heq)
      rw [← hdiv]
      rw [map_sub, map_add] at hq
      have hadd_ne : embG i hi X + embG i hi Y ≠ 0 := by
        rw [← map_add]; exact embG_ne_zero i hi hXY_add_ne
      have hrK : (r : Qbar) ≠ 0 := Rat.cast_ne_zero.mpr hr0
      dsimp only [a0, a1]; push_cast
      have hq' := (div_eq_iff hadd_ne).mp hq
      field_simp [hadd_ne, hrK]
      linear_combination ((-3 * (r : Qbar) ^ 2 - 4)) * hq'.symm
    have hsq : ((a0 : Qbar) + (a1 : Qbar) * i) ^ 2 = 3 := by
      rw [hquot, mul_pow, hi, hρ]; norm_num
    exact not_sq_three_gauss hi hsq
  have hnr : Nonrational w u := OrderTriple.avoid_mark hw havoid
  refine ⟨hnr, ?_⟩
  obtain ⟨hρ, hcode⟩ := Quadratic.key hw hu havoid
  let t := Quadratic.slope w u
  have heq := hrel (w - w ^ 2) (Quadratic.code t) hρ hcode
  have hc_ne : Quadratic.code t ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_mul] at hcode
    exact havoid (w - w ^ 2) hρ 0 (by simpa using hcode)
  by_cases hsum0 : X + Y = 0
  · right; right
    have h0 : embG i hi X + embG i hi Y = 0 := by rw [← map_add, hsum0, map_zero]
    rw [h0, mul_zero, mul_zero] at heq
    have hfac := (mul_eq_zero.mp heq).resolve_left hXY_emb
    refine ⟨none, -4 / 3, fun ⟨s, hs⟩ => by nlinarith [sq_nonneg s], ?_⟩
    rw [Quadratic.value]; push_cast; linear_combination -hfac / 3
  · obtain ⟨q₀, q₁, hq⟩ := gauss_div_rat hi (X - Y) (X + Y) hsum0
    rw [map_sub, map_add] at hq
    have hadd_ne : embG i hi X + embG i hi Y ≠ 0 := by
      rw [← map_add]; exact embG_ne_zero i hi hsum0
    have hq_rel : ((q₀ / 4 : ℚ) + (q₁ / 4 : ℚ) * i) * ((-3 * Quadratic.code t ^ 2 - 4) / Quadratic.code t) =
        i * (w - w ^ 2) := by
      have hq' := (div_eq_iff hadd_ne).mp hq
      push_cast
      field_simp [hc_ne]
      have : (embG i hi X - embG i hi Y) * (-3 * Quadratic.code t ^ 2 - 4) =
          ((q₀ : Qbar) + (q₁ : Qbar) * i) * (embG i hi X + embG i hi Y) * (-3 * Quadratic.code t ^ 2 - 4) := by
        rw [hq']
      apply mul_right_cancel₀ hadd_ne
      linear_combination this.symm.trans heq
    let F := (-3 * Quadratic.code t ^ 2 - 4) / Quadratic.code t
    have hF_map (σ : Qbar →+* ℂ) : σ F = (-3 * Quadratic.code (σ t) ^ 2 - 4) / Quadratic.code (σ t) := by
      dsimp only [F]
      have hcm : σ (Quadratic.code t) = Quadratic.code (σ t) := by
        simpa [Quadratic.value] using Quadratic.value_map none σ t
      simp [hcm, map_ofNat]
    by_cases hq1 : q₁ = 0
    · right; right
      refine ⟨some (q₀ / 4), 3, ?_, ?_⟩
      · exact fun hs => (irrational_sqrt_natCast_iff.mp Nat.prime_three.irrational_sqrt)
          (Rat.isSquare_natCast_iff.mp (by simpa using hs))
      · have hval : Quadratic.value (some (q₀ / 4)) t = i * (w - w ^ 2) := by
          rw [Quadratic.value]
          rw [hq1, zero_div, Rat.cast_zero, zero_mul, add_zero] at hq_rel
          linear_combination hq_rel
        rw [hval, mul_pow, hi, hρ]; norm_num
    · by_cases hq0 : q₀ = 0
      · right; left
        intro σ τ hst
        have hrel' : ((q₁ / 4 : ℚ) : Qbar) * F = w - w ^ 2 := by
          rw [hq0, zero_div, Rat.cast_zero, zero_add] at hq_rel
          have hi_ne : i ≠ 0 := fun e => by rw [e] at hi; norm_num at hi
          apply mul_left_cancel₀ hi_ne
          linear_combination hq_rel
        have hw_eq : 2 * w + 1 = w - w ^ 2 := by
          change w ^ 2 + ((1 : ℕ) : Qbar) * w + 1 = 0 at hw
          rw [Nat.cast_one, one_mul] at hw
          linear_combination hw
        have hσ := congrArg σ (hw_eq.trans hrel'.symm)
        have hτ := congrArg τ (hw_eq.trans hrel'.symm)
        simp only [map_add, map_mul, map_one, map_ofNat, map_ratCast, hF_map] at hσ hτ
        rw [hst] at hσ
        have h2 : (2 : ℂ) * σ w + 1 = 2 * τ w + 1 := hσ.trans hτ.symm
        linear_combination h2 / 2
      · left
        intro σ τ hst
        have hq_relF : (((q₀ / 4 : ℚ) : Qbar) + ((q₁ / 4 : ℚ) : Qbar) * i) * F = i * (w - w ^ 2) := hq_rel
        have hF_ne : F ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hq_relF
          have hsq := congrArg (fun z : Qbar => z ^ 2) hq_relF
          rw [zero_pow (by decide), mul_pow, hi, hρ] at hsq
          norm_num at hsq
        have hsq : (((q₀ / 4) ^ 2 - (q₁ / 4) ^ 2 : ℚ) : Qbar) +
            ((2 * (q₀ / 4) * (q₁ / 4) : ℚ) : Qbar) * i = 3 / F ^ 2 := by
          have h1 := congrArg (fun z : Qbar => z ^ 2) hq_relF
          rw [mul_pow, mul_pow, hi, hρ] at h1
          have h2 : (((q₀ / 4 : ℚ) : Qbar) + ((q₁ / 4 : ℚ) : Qbar) * i) ^ 2 * F ^ 2 = 3 := by
            linear_combination h1
          rw [eq_div_iff (pow_ne_zero 2 hF_ne)]
          push_cast at h2 ⊢
          linear_combination h2 - (((q₁ : Qbar) / 4) ^ 2 * F ^ 2) * hi
        have hσ := congrArg σ hsq
        have hτ := congrArg τ hsq
        simp only [map_add, map_mul, map_div₀, map_pow, map_ratCast, map_ofNat, hF_map] at hσ hτ
        rw [hst] at hσ
        have hdiff : ((2 * (q₀ / 4) * (q₁ / 4) : ℚ) : ℂ) * σ i =
            ((2 * (q₀ / 4) * (q₁ / 4) : ℚ) : ℂ) * τ i := by
          linear_combination hσ.trans hτ.symm
        have hcoeff_ne : ((2 * (q₀ / 4) * (q₁ / 4) : ℚ) : ℂ) ≠ 0 :=
          Rat.cast_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero hq0 (by norm_num)))
            (div_ne_zero hq1 (by norm_num)))
        exact mul_left_cancel₀ hcoeff_ne hdiff

lemma d_split_gauss {w i x y u : Qbar} {a b c : GaussianInt} {n : ℕ}
    (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (heqn : a ^ 3 + b ^ 5 = c ^ n)
    (hno_neg : ¬ ∃ r : ℚ, r < 0 ∧ embG i hi (b ^ 5) = (r : Qbar) * embG i hi (c ^ n))
    (hx : x ^ 2 = embG i hi (b ^ 5)) (hy : y ^ 2 = embG i hi (c ^ n))
    (hv : u ^ 3 * (x - y) = x + y) :
    Nonrational w u ∧ CanSplit i w (Quadratic.slope w u) := by
  let X := b ^ 5
  let Y := c ^ n
  have hX0 : X ≠ 0 := pow_ne_zero 5 hb0
  have hY0 : Y ≠ 0 := pow_ne_zero n hc0
  have hdiff_eq : X - Y = -(a ^ 3) := by dsimp [X, Y]; linear_combination heqn
  have hXY_ne : X - Y ≠ 0 := by rw [hdiff_eq]; exact neg_ne_zero.mpr (pow_ne_zero 3 ha0)
  have hXY_emb : embG i hi X - embG i hi Y ≠ 0 := by
    rw [← map_sub]; exact embG_ne_zero i hi hXY_ne
  have hxy_ne : x - y ≠ 0 := by
    intro h0
    apply hXY_emb
    rw [← hx, ← hy, sq_sub_sq, h0, mul_zero]
  have hu : u ^ 3 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hv
    have hxy : x = -y := eq_neg_of_add_eq_zero_left hv.symm
    apply hXY_emb
    rw [← hx, ← hy, hxy, neg_sq, sub_self]
  obtain ⟨u₀, u₁, hz_rat⟩ := gauss_div_rat hi X Y hY0
  have hz_ne1 : (u₀ : Qbar) + (u₁ : Qbar) * i ≠ 1 := by
    intro h1
    rw [← hz_rat, div_eq_one_iff_eq (embG_ne_zero i hi hY0)] at h1
    exact hXY_emb (sub_eq_zero.mpr h1)
  have hz_ne0 : (u₀ : Qbar) + (u₁ : Qbar) * i ≠ 0 := by
    rw [← hz_rat]; exact div_ne_zero (embG_ne_zero i hi hX0) (embG_ne_zero i hi hY0)
  have hrel (ρ r : Qbar) (hρ : ρ ^ 2 = -3) (he : (u ^ 3) ^ 2 - 1 = ρ * r * u ^ 3) :
      r ^ 2 = (-16 * embG i hi X * embG i hi Y) / (3 * (embG i hi X - embG i hi Y) ^ 2) := by
    have hv' : ((u ^ 3) ^ 2 - 1) * (x - y) ^ 2 = 4 * x * y := by
      rw [sub_mul, ← mul_pow, hv]; ring
    have ht : 4 * x * y = ρ * r * (embG i hi X - embG i hi Y) := by
      rw [← hv', he, ← hx, ← hy, sq_sub_sq, show (x - y) ^ 2 = (x - y) * (x - y) by ring]
      linear_combination ρ * r * (x - y) * hv
    have hh := congrArg (fun z : Qbar => z ^ 2) ht
    simp only [mul_pow, hx, hy, hρ] at hh
    rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hXY_emb))]
    linear_combination hh
  obtain ⟨q₀, q₁, hq_rat⟩ := gauss_div_rat hi (-16 * X * Y) (3 * (X - Y) ^ 2)
    (mul_ne_zero (by decide) (pow_ne_zero 2 hXY_ne))
  have hq_eq : (-16 * embG i hi X * embG i hi Y) / (3 * (embG i hi X - embG i hi Y) ^ 2) =
      (q₀ : Qbar) + (q₁ : Qbar) * i := by
    simpa [map_mul, map_neg, map_sub, map_pow, map_ofNat] using hq_rat
  by_cases hq1 : q₁ = 0
  · have hnsq : ¬ IsSquare q₀ := by
      have hz_inv : ∃ s : ℚ, ((u₀ : Qbar) + (u₁ : Qbar) * i - 1) ^ 2 /
          ((u₀ : Qbar) + (u₁ : Qbar) * i) = (s : Qbar) := by
        have hq0_ne : q₀ ≠ 0 := by
          intro h0
          rw [h0, hq1, Rat.cast_zero, zero_mul, add_zero] at hq_eq
          have hnum := (div_eq_zero_iff.mp hq_eq).resolve_right
            (mul_ne_zero (by norm_num) (pow_ne_zero 2 hXY_emb))
          exact mul_ne_zero (mul_ne_zero (by norm_num) (embG_ne_zero i hi hX0))
            (embG_ne_zero i hi hY0) hnum
        refine ⟨-16 / (3 * q₀), ?_⟩
        rw [hq1, Rat.cast_zero, zero_mul, add_zero] at hq_eq
        rw [← hz_rat]
        have hY_ne := embG_ne_zero i hi hY0
        have hX_ne := embG_ne_zero i hi hX0
        have hq0K : (q₀ : Qbar) ≠ 0 := Rat.cast_ne_zero.mpr hq0_ne
        push_cast
        rw [eq_div_iff (mul_ne_zero (by norm_num) hq0K)]
        have hq' := (div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hXY_emb))).mp hq_eq
        field_simp [hY_ne, hX_ne]
        linear_combination -hq'
      obtain ⟨s, hs⟩ := hz_inv
      have hnorm_pos : 0 < u₀ ^ 2 + u₁ ^ 2 := by
        by_contra! hle
        have h0 : u₀ = 0 := by nlinarith [sq_nonneg u₀, sq_nonneg u₁]
        have h1 : u₁ = 0 := by nlinarith [sq_nonneg u₀, sq_nonneg u₁]
        apply hz_ne0
        simp [h0, h1]
      have him_eq : u₁ * (u₀ ^ 2 + u₁ ^ 2 - 1) = 0 := by
        have hclear : ((u₀ : Qbar) + (u₁ : Qbar) * i - 1) ^ 2 =
            (s : Qbar) * ((u₀ : Qbar) + (u₁ : Qbar) * i) :=
          (div_eq_iff hz_ne0).mp hs
        have hpair := rat_add_i_eq_zero hi
          (u := u₀ ^ 2 - u₁ ^ 2 - 2 * u₀ + 1 - s * u₀)
          (v := 2 * u₀ * u₁ - 2 * u₁ - s * u₁) (by
            push_cast; linear_combination hclear - (u₁ : Qbar) ^ 2 * hi)
        by_cases hu1 : u₁ = 0
        · simp [hu1]
        · have hs_eq : s = 2 * u₀ - 2 := by
            have := hpair.2
            have : u₁ * (2 * u₀ - 2 - s) = 0 := by linarith
            have := (mul_eq_zero.mp this).resolve_left hu1
            linarith
          rw [hs_eq] at hpair
          have hu01 : u₀ ^ 2 + u₁ ^ 2 - 1 = 0 := by linarith [hpair.1]
          rw [hu01, mul_zero]
      rcases mul_eq_zero.mp him_eq with hu1 | hunit
      · have hu0_pos : 0 < u₀ := by
          have hXeq : embG i hi X = (u₀ : Qbar) * embG i hi Y := by
            rw [hu1, Rat.cast_zero, zero_mul, add_zero] at hz_rat
            exact (div_eq_iff (embG_ne_zero i hi hY0)).mp hz_rat
          have hu0_ne : u₀ ≠ 0 := by
            rintro rfl; rw [Rat.cast_zero, zero_mul] at hXeq
            exact embG_ne_zero i hi hX0 hXeq
          rcases lt_or_gt_of_ne hu0_ne with hlt | hgt
          · exact (hno_neg ⟨u₀, hlt, hXeq⟩).elim
          · exact hgt
        have hq0_eq : q₀ = -16 * u₀ / (3 * (u₀ - 1) ^ 2) := by
          have hXeq : embG i hi X = (u₀ : Qbar) * embG i hi Y := by
            rw [hu1, Rat.cast_zero, zero_mul, add_zero] at hz_rat
            exact (div_eq_iff (embG_ne_zero i hi hY0)).mp hz_rat
          rw [hq1, Rat.cast_zero, zero_mul, add_zero, hXeq] at hq_eq
          have hY_ne := embG_ne_zero i hi hY0
          have hu1_ne : (u₀ : Qbar) - 1 ≠ 0 := by
            intro h0; apply hXY_emb; rw [hXeq]; linear_combination embG i hi Y * h0
          have h1 : (q₀ : Qbar) = ((-16 * u₀ / (3 * (u₀ - 1) ^ 2) : ℚ) : Qbar) := by
            rw [← hq_eq]; push_cast
            field_simp [hY_ne, hu1_ne]
          exact Rat.cast_injective (α := Qbar) h1
        rintro ⟨r, hr⟩
        have hden : 0 < 3 * (u₀ - 1) ^ 2 := by
          have : u₀ ≠ 1 := by
            rintro rfl; apply hz_ne1; simp [hu1]
          positivity
        have hneg : q₀ < 0 := by
          rw [hq0_eq]
          exact div_neg_of_neg_of_pos (by linarith) hden
        nlinarith [sq_nonneg r]
      · have hN_ratio : ((gN X : ℚ) / (gN Y : ℚ)) = u₀ ^ 2 + u₁ ^ 2 := by
          have hXeq : embG i hi X = ((u₀ : Qbar) + (u₁ : Qbar) * i) * embG i hi Y :=
            (div_eq_iff (embG_ne_zero i hi hY0)).mp hz_rat
          let σ : Qbar →+* ℂ := Classical.ofNonempty
          have hσi : (σ i) ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
          have hσ := congrArg (fun z : Qbar => ‖σ z‖ ^ 2) hXeq
          rw [map_mul, norm_mul, mul_pow, embG_map, embG_map,
              embG_complex_norm_sq, embG_complex_norm_sq] at hσ
          have hu_norm : ‖σ ((u₀ : Qbar) + (u₁ : Qbar) * i)‖ ^ 2 = ((u₀ ^ 2 + u₁ ^ 2 : ℚ) : ℝ) := by
            have hi_cases : σ i = Complex.I ∨ σ i = -Complex.I := by
              have h0 : (σ i - Complex.I) * (σ i + Complex.I) = 0 := by
                linear_combination hσi - Complex.I_sq
              rcases mul_eq_zero.mp h0 with h | h
              · left; exact sub_eq_zero.mp h
              · right; exact eq_neg_of_add_eq_zero_left h
            simp only [map_add, map_mul, map_ratCast]
            rcases hi_cases with hc | hc <;> rw [hc, Complex.sq_norm, Complex.normSq_apply] <;>
              simp [sq]
          rw [hu_norm] at hσ
          have hYpos : (0 : ℚ) < gN Y := by exact_mod_cast gN_pos_iff.mpr hY0
          apply Rat.cast_injective (α := ℝ)
          push_cast at hσ ⊢
          rw [div_eq_iff (by exact_mod_cast hYpos.ne')]
          exact hσ
        have hNX_eq_NY : gN X = gN Y := by
          have hYpos : (0 : ℚ) < gN Y := by exact_mod_cast gN_pos_iff.mpr hY0
          have : (gN X : ℚ) = (gN Y : ℚ) := by
            rw [← div_eq_one_iff_eq hYpos.ne', hN_ratio]; linarith
          exact_mod_cast this
        have hNa_ratio : ((gN (X - Y) : ℚ) / (gN Y : ℚ)) = (u₀ - 1) ^ 2 + u₁ ^ 2 := by
          have hsub : embG i hi (X - Y) = (((u₀ - 1 : ℚ) : Qbar) + (u₁ : Qbar) * i) * embG i hi Y := by
            have hXeq := (div_eq_iff (embG_ne_zero i hi hY0)).mp hz_rat
            rw [map_sub, hXeq]; push_cast; ring
          let σ : Qbar →+* ℂ := Classical.ofNonempty
          have hσi : (σ i) ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
          have hσ := congrArg (fun z : Qbar => ‖σ z‖ ^ 2) hsub
          rw [map_mul, norm_mul, mul_pow, embG_map, embG_map,
              embG_complex_norm_sq, embG_complex_norm_sq] at hσ
          have hu_norm : ‖σ (((u₀ - 1 : ℚ) : Qbar) + (u₁ : Qbar) * i)‖ ^ 2 =
              (((u₀ - 1) ^ 2 + u₁ ^ 2 : ℚ) : ℝ) := by
            have hi_cases : σ i = Complex.I ∨ σ i = -Complex.I := by
              have h0 : (σ i - Complex.I) * (σ i + Complex.I) = 0 := by
                linear_combination hσi - Complex.I_sq
              rcases mul_eq_zero.mp h0 with h | h
              · left; exact sub_eq_zero.mp h
              · right; exact eq_neg_of_add_eq_zero_left h
            simp only [map_add, map_mul, map_ratCast]
            rcases hi_cases with hc | hc <;> rw [hc, Complex.sq_norm, Complex.normSq_apply] <;>
              simp [sq]
          rw [hu_norm] at hσ
          have hYpos : (0 : ℚ) < gN Y := by exact_mod_cast gN_pos_iff.mpr hY0
          apply Rat.cast_injective (α := ℝ)
          push_cast at hσ ⊢
          rw [div_eq_iff (by exact_mod_cast hYpos.ne')]
          exact hσ
        have hq0_val : q₀ = 16 * (gN Y : ℚ) / (3 * (gN (X - Y) : ℚ)) := by
          have h1 : ((u₀ : Qbar) + (u₁ : Qbar) * i - 1) ^ 2 / ((u₀ : Qbar) + (u₁ : Qbar) * i) =
              -(((u₀ - 1) ^ 2 + u₁ ^ 2 : ℚ) : Qbar) := by
            rw [div_eq_iff hz_ne0]
            push_cast
            have hunit' : (u₀ : Qbar) ^ 2 + (u₁ : Qbar) ^ 2 - 1 = 0 := by exact_mod_cast hunit
            linear_combination ((u₁ : Qbar) ^ 2) * hi + ((u₀ : Qbar) - 1 + (u₁ : Qbar) * i) * hunit'
          have h2 : (q₀ : Qbar) = ((16 * (gN Y : ℚ) / (3 * (gN (X - Y) : ℚ)) : ℚ) : Qbar) := by
            rw [hq1, Rat.cast_zero, zero_mul, add_zero] at hq_eq
            rw [← hz_rat] at h1
            have hY_ne := embG_ne_zero i hi hY0
            have hX_ne := embG_ne_zero i hi hX0
            have hNa_ne : (gN (X - Y) : Qbar) ≠ 0 := by
              exact_mod_cast (gN_pos_iff.mpr hXY_ne).ne'
            have hNa_eq : (((u₀ - 1) ^ 2 + u₁ ^ 2 : ℚ) : Qbar) = (gN (X - Y) : Qbar) / (gN Y : Qbar) := by
              rw [← hNa_ratio]; push_cast; rfl
            rw [hNa_eq] at h1
            have hYpos' : (gN Y : Qbar) ≠ 0 := by exact_mod_cast (gN_pos_iff.mpr hY0).ne'
            rw [← hq_eq]; push_cast
            field_simp [hY_ne, hX_ne, hXY_emb, hNa_ne, hYpos'] at h1 ⊢
            linear_combination -h1
          exact Rat.cast_injective (α := Qbar) h2
        rintro ⟨r, hr⟩
        rw [← sq] at hr
        have hr_eq : (r.num : ℚ) ^ 2 * (3 * (gN (X - Y) : ℚ)) =
            (r.den : ℚ) ^ 2 * (16 * (gN Y : ℚ)) := by
          have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
          have hna : (gN (X - Y) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (gN_pos_iff.mpr hXY_ne).ne'
          have h1 : (r.num : ℚ) ^ 2 / (r.den : ℚ) ^ 2 = 16 * (gN Y : ℚ) / (3 * (gN (X - Y) : ℚ)) := by
            rw [← div_pow, Rat.num_div_den, ← hr, hq0_val]
          field_simp [hden, hna] at h1
          linarith
        have hnat : r.num.natAbs ^ 2 * (3 * gN (X - Y)) = r.den ^ 2 * (16 * gN Y) := by
          have hint : (r.num ^ 2 : ℤ) * (3 * gN (X - Y) : ℤ) = (r.den ^ 2 : ℤ) * (16 * gN Y : ℤ) := by
            exact_mod_cast hr_eq
          have h := congrArg Int.natAbs hint
          simpa [Int.natAbs_mul, Int.natAbs_pow] using h
        have hr_num_ne : r.num.natAbs ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by decide), zero_mul] at hnat
          have : 0 < r.den ^ 2 * (16 * gN Y) := by
            have := r.pos
            have := gN_pos_iff.mpr hY0
            positivity
          omega
        have hfac := congrArg (fun m : ℕ => m.factorization 3) hnat
        rw [Nat.factorization_mul (pow_ne_zero 2 hr_num_ne) (mul_ne_zero (by decide) (gN_pos_iff.mpr hXY_ne).ne'),
            Nat.factorization_mul (pow_ne_zero 2 r.den_ne_zero) (mul_ne_zero (by decide) (gN_pos_iff.mpr hY0).ne'),
            Nat.factorization_mul (by decide) (gN_pos_iff.mpr hXY_ne).ne',
            Nat.factorization_mul (by decide) (gN_pos_iff.mpr hY0).ne',
            Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
            Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
            smul_eq_mul, smul_eq_mul, Nat.Prime.factorization_self Nat.prime_three,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 16)] at hfac
        obtain ⟨k1, hk1⟩ := three_val_even (X - Y) hXY_ne
        obtain ⟨k2, hk2⟩ := three_val_even Y hY0
        omega
    have havoid : Avoid (u ^ 3) := by
      intro ρ hρ r he
      have hsq := hrel ρ (r : Qbar) hρ he
      rw [hq_eq, hq1, Rat.cast_zero, zero_mul, add_zero] at hsq
      have hrq : r ^ 2 = q₀ := Rat.cast_injective (α := Qbar) (by push_cast; exact hsq)
      exact hnsq ⟨r, by rw [← sq]; exact hrq.symm⟩
    have hnr := OrderTriple.avoid_mark hw havoid
    refine ⟨hnr, Or.inr (Or.inr ?_)⟩
    obtain ⟨hρ, hcode⟩ := Quadratic.key hw hu havoid
    have hsq := hrel (w - w ^ 2) (Quadratic.code (Quadratic.slope w u)) hρ hcode
    rw [hq_eq, hq1, Rat.cast_zero, zero_mul, add_zero] at hsq
    exact ⟨none, q₀, hnsq, hsq⟩
  · have havoid : Avoid (u ^ 3) := by
      intro ρ hρ r he
      have hsq := hrel ρ (r : Qbar) hρ he
      rw [hq_eq] at hsq
      have h0 := rat_add_i_eq_zero hi (u := q₀ - r ^ 2) (v := q₁) (by push_cast; linear_combination -hsq)
      exact hq1 h0.2
    have hnr := OrderTriple.avoid_mark hw havoid
    refine ⟨hnr, Or.inl ?_⟩
    obtain ⟨hρ, hcode⟩ := Quadratic.key hw hu havoid
    let t := Quadratic.slope w u
    have hsq := hrel (w - w ^ 2) (Quadratic.code t) hρ hcode
    rw [hq_eq] at hsq
    intro σ τ hst
    have hcm (η : Qbar →+* ℂ) : η (Quadratic.code t) = Quadratic.code (η t) := by
      simpa [Quadratic.value] using Quadratic.value_map none η t
    have hσ := congrArg σ hsq
    have hτ := congrArg τ hsq
    simp only [map_pow, map_add, map_mul, map_ratCast, hcm] at hσ hτ
    rw [hst] at hσ
    have hdiff : (q₁ : ℂ) * σ i = (q₁ : ℂ) * τ i := by linear_combination hσ.symm.trans hτ
    exact mul_left_cancel₀ (Rat.cast_ne_zero.mpr hq1) hdiff


end SeventeenCoprimeMiddleMaster
end
