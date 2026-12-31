import GaussianModel.RankTwo.Lift.FixedFrame.FrameModel
import GaussianModel.RankTwo.Lift.FixedFrame.UnitMultiplier
import GaussianModel.RankTwo.Lift.BoundedHeight.FrameCopies
import GaussianModel.RankTwo.Lift.BoundedHeight.VanishingSections
import GaussianModel.RankTwo.Heights.Frames.GeneralSections

set_option maxHeartbeats 600000
noncomputable section
namespace RankTwoForms.Lift.Fixed.Window
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass ValuedField Heights Set

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {Λ Θ θ₀ e σ : ℝ} (𝒲 : Window 𝓛 Λ Θ θ₀ e) {U : Set Site}

structure IsHalf (σ : ℝ) (i : Bool) (P V Q : Form 𝓛) (c : Cheap 𝓛) (T : Set Site) : Prop where
  model : ∃ c, 𝒲.IsModel 1 (halfFrameDegree σ i) c P
  cut : 𝒲.IsCut i (σ ^ 3)⁻¹ (2 - 2 * σ) V Q
  disjoint : Disjoint P.sites Q.sites
  fits : c.Fits (P * Q) T (𝒲.M ^ 36)
  misses : c.N ⊓ c.Z = ⊥
  likely : 𝓛.Likely (3 / 𝒲.M) fun u => ∀ 𝒦, 𝒲.At u 𝒦 → IsUnitOf (P.space u * Q.space u) 𝓛.Q.w Θ (6 * σ) (c.at u) ∧
    (P.space u * V.space u).part 𝓛.Q.w Θ (c.at u) ≤ 2 * (e * Θ)

theorem inside {i A w V Q} (h : 𝒲.IsCut i A w V Q) (u) : Inside (Q.space u) (V.space u) :=
  ⟨⟨h.valid.space u, Space.ext rfl rfl (funext (h.const u).kernel) (by simpa [h.valid.lat] using (h.const u).rank)⟩, h.built.valid.space u, h.subset,
    (𝓛.emb u).mono h.le⟩

theorem cut {i A w V Q u 𝒦} (h : 𝒲.IsCut i A w V Q) (k : 𝒲.At u 𝒦) : ∃ G : 𝒦.Cut i A w, G.V = V.amb u ∧ G.Q = Q.amb u := by
  obtain ⟨𝒦₀, g, e⟩ := 𝒲.good k
  rw [e]
  exact h.cut g

variable (s : SmallErrorBounds σ Λ e) (v : U.Countable)
include s v

theorem exists_half (i) : ∃ P V Q c T, 𝒲.IsHalf σ i P V Q c T ∧ Disjoint U ((P * Q).sites ∪ T) := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _⟩ := And.intro 𝒲.numbers s
  obtain ⟨P, p, up⟩ := 𝒲.exists_isModel (g := 1) (a := halfFrameDegree σ i) (c := fun k => if k = i then 2 - 2 * σ else 0) (by simp) (by grind [halfFrameDegree]) v
  have _ := p.is
  obtain ⟨V, Q, q, dq⟩ := 𝒲.exists_cut (A := (σ ^ 3)⁻¹) (w := 2 - 2 * σ) i (by grind) (by linarith) (v.union p.is.1.countable)
  have ⟨⟨_, m, _, _⟩, n, _, _, _, _, _, _⟩ := q; have pq := dq.mono_left subset_union_right; have pv := pq.mono_right q.subset
  have f := p.is.1.mul q.valid pq
  obtain ⟨T, _, dt, -, ⟨c, b, rfl⟩, h⟩ := 𝒲.exists_solves (F := P * V) (n := 6) (θ := Θ) (p.is.1.mul q.built.1 pv) f
    (by simpa [n, p.gen] using p.made.mul m (by simp [n])) (by simp [n, p.gen]) (f.isNeutralQuotientLattice_const 𝒲.M_pos.le) (bot_lattice_family_small 𝒲.M_pos.le) (inf_le_inf_left _ q.le)
    (mul_le_mul_of_nonneg_left q.rank p.is.1.rank_pos.le) le_rfl (v.union f.countable) (by grind) (union_subset_union (Subset.refl _) q.subset) subset_union_right (by simp) (by simp)
  obtain ⟨T', Γ, -, dt', b', z, g⟩ := 𝒲.exists_sample b f v le_rfl
  refine ⟨P, V, Q, _, _, ⟨⟨_, p⟩, q, pq, b', z, h.mono fun u h 𝒦 k => ?_⟩, (up.union_right (dq.mono_left subset_union_left)).union_right ((dt.mono_left subset_union_left).union_right (dt'.mono_left subset_union_left))⟩
  obtain ⟨𝒦₀, good, e₀⟩ := 𝒲.good k
  obtain ⟨G, eV, eQ⟩ := 𝒲.cut q k
  have fine := 𝒲.fine k
  have l := (p.splits k i).late
  have _ : (P.amb u).size ≤ 11 := by
    simp only [Amb.size_eq, Amb.tot_def, Form.amb_deg, Form.amb_count, p.count]; grind [p.deg true, p.deg false, halfFrameDegree]
  have fr : 𝒦.Frame (P.amb u * V.amb u) := eV ▸ (l.mul G.plain (by simp [G.gen, p.gen]) (by rw [eV]; exact pv)).frame (by degs [G.size_le, fine.numbers])
  replace h : 𝒦.Solves (P.amb u) G.V G.Q Θ (P.amb u).source ⊥ (c.at u) := by
    rw [eV, eQ, e₀]
    exact h 𝒦₀ good (by rw [e₀] at fr; exact ⟨fr.1, fr.2⟩) rfl rfl rfl
  have _ : 0 < Θ := by linarith
  have _ := 𝒦.η_pos
  have η : Λ ^ 2 * 𝒦.η ≤ e * Θ := by grw [← show θ₀ ≤ Θ by linarith, ← fine.small, ← 𝒦.error_mono (k := 2) (by norm_num), show Λ ≤ 𝒦.H by linarith [fine.numbers]]
  have η' := (le_mul_of_one_le_left 𝒦.η_pos.le (one_le_pow₀ (n := 2) ‹1 ≤ Λ›)).trans η
  have h₀ : (P.amb u * G.V).share 𝒦.w Θ (c.at u) ≤ 𝒦.η := by simpa using h.share_le (eV ▸ fr.valid) bot_le
  have h₁ {J} := G.balanced (N := P.amb u) (J := J) (θ := Θ) fine s (by simpa using ‹0 < e›.le) (by simpa using p.splits k i) (by simp [p.gen]) (by simp [p.count])
    (fun k => by rw [Form.amb_deg, abs_le]; exact ⟨(neg_nonpos.2 ‹0 < e›.le).trans (sub_nonneg.2 (p.deg k).1), (sub_le_iff_le_add'.2 (p.deg k).2)⟩) (by rw [eQ]; exact pq) ⟨by linarith, le_rfl⟩ h.le h₀ η (by simpa only [bot_sup_eq] using h.complete.trans η')
  rw [eQ, fine.w, ← Form.form_ambient_mul] at h₁
  obtain ⟨r, g, general⟩ := g u
  have x : c.at u ≤ ((P * Q).amb u).source := b.at_le f u
  have y := b'.at_le f u
  have a := f.amb_is_space u
  rw [Form.space_mul] at a
  refine ⟨⟨a.3 ▸ y, r.trans (min_eq_left ?_), ?_⟩, ?_⟩
  · have h := h₁ (twist_le_self ‹0 < Θ›.le (c.at u)) ⟨Θ, le_rfl⟩
    have _ := f.rank_pos
    have _ := (f.amb u).rank_pos
    have w := (𝒲.unit_mem (g := ((P * Q).amb u).gen) k (by simp [n, p.gen])).2
    have _ := rk_nonneg (span (c.at u))
    grw [Amb.share_eq_zero _ ((twist Θ).mono x), Kit.Data.length, ← w, len_le_mul_rk ‹0 < Θ›.le le_rfl, ← show (σ ^ 3)⁻¹ ≤ Λ by linarith, Form.amb_rank,
      mul_zero, add_zero] at h
    field_simp at h
    nlinarith only [h, rk_nonneg (span (c.at u)), ‹σ ≤ 1 / 99›, f.rank_pos]
  · have h := h₁ le_rfl (by within)
    rw [𝒦.length_of_le _ le_rfl, zero_add, mul_le_mul_iff_right₀ (by positivity)] at h
    refine le_trans ?_ (a.share ..).le
    change _ ≤ Amb.share _ _ _ (c.d u (neutralLat 𝓛 Γ))
    linarith [g _ Huge.w_mem Θ (by grind), show 𝒦.η = 𝒲.η by rw [e₀], mul_le_mul_of_nonneg_right ‹99 * e ≤ σ› ‹0 < Θ›.le]
  · rw [← ((p.is.1.amb_is_space u).mul (q.built.1.amb_is_space u) pv).share]
    rw [eV, fine.w] at h₀
    refine ((P.amb u * V.amb u).share_le_share _ Θ (general 𝒦₀ good).le fr.valid (x.trans ?_)).trans (by linarith)
    rw [a.3, ((p.is.1.amb_is_space u).mul (q.built.1.amb_is_space u) pv).3]
    exact Space.lat_mono (P.space u) (𝒲.inside q u).le

structure IsBridge (σ : ℝ) (M F P Q : Form 𝓛) (c : Cheap 𝓛) (T : Set Site) (R : E.Sub Unit) (u : MainLog) : Prop where
  const : (Q.space u).IsConst
  unit : IsUnitOf ((P * Q).space u) 𝓛.Q.w Θ (2 * (6 * σ)) (c.at u)
  len_le {Γ Z} : On ((M * (F * P) * Q).sites ∪ T)ᶜ Γ → On ((F * Q).sites ∪ T)ᶜ Z →
    len (c.at u ⊓ sub ((M * F).space u).source ⊓ sub Γ) (sub (𝓛.emb u R ⊓ Γ ⊔ Z) ⊔ ball Θ) ≤
      (F * Q).rank * (99 * σ * Θ * 𝒲.κ 3 * (M * P).rank * rk Γ + len (lat (((M * P).space u).source ⊓ Γ)) (sub Z ⊔ ball Θ))

def both (σ : ℝ) : Kind E := ⟨𝒲.base 1 * 𝒲.O ^ 4, 𝒲.pair (halfFrameDegree σ true)⟩ * ⟨𝒲.base 1 * 𝒲.O ^ 4, 𝒲.pair (halfFrameDegree σ false)⟩

theorem exists_bridge {M : Form 𝓛} {F : Bool → Form 𝓛} (m : 𝒲.IsModel 3 0 0 M) (f : ∀ i, 𝒲.Tamed 1 (halfFrameDegree σ i) (F i))
    (ff : Disjoint (F true).sites (F false).sites) (mf : Disjoint M.sites (F true * F false).sites) (su : (M * (F true * F false)).sites ⊆ U) :
    ∃ (P Q : Form 𝓛) (c : Cheap 𝓛) (T : Set Site), P.Is (𝒲.both σ).D (𝒲.both σ).s ∧ Q.Valid ∧ Q.sys = 1 ∧ Disjoint P.sites Q.sites ∧
      Disjoint U ((P * Q).sites ∪ T) ∧ c.Fits (P * Q) T (𝒲.M ^ 36 + 𝒲.M ^ 36) ∧ c.N ⊓ c.Z = ⊥ ∧ Made 𝒲.H 𝒲.base 𝒲.rod 3 15 (M * P).sys ∧
      ((M * P).gen = 3 ∧ (M * P).count = 15 ∧ ∀ i, (M * P).deg i ∈ Set.Icc 2 (2 + 3 * e)) ∧ 𝓛.Likely (3 / 𝒲.M + 3 / 𝒲.M) fun u => ∀ 𝒦, 𝒲.At u 𝒦 →
        𝒦.Late ((M * P).amb u) ∧ ∀ R, ((M * (F true * F false * P)).space u).Tight 𝓛.Q.w (𝓛.emb u R) θ₀ e (16 * 𝒲.κ 3) →
          𝒦.Linked θ₀ e 3 (𝒲.κ 3) (fun _ => 4) ((M * (F true * F false * P)).space u) → 𝒲.IsBridge σ M (F true * F false) P Q c T R u := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _⟩ := And.intro 𝒲.numbers s
  have le (i k) : halfFrameDegree σ i k ≤ Λ := by grind [halfFrameDegree]
  obtain ⟨P, V, Q, c, T, ⟨⟨_, p⟩, q, pq, b, z, h⟩, du⟩ := 𝒲.exists_half s v true
  have um := subset_union_left.trans su; have uf := subset_union_right.trans su; have vpq := p.is.1.mul q.valid pq
  obtain ⟨P', V', Q', c', T', ⟨⟨_, p'⟩, q', pq', b', z', h'⟩, du'⟩ := 𝒲.exists_half (U := U ∪ ((P * Q).sites ∪ T)) s (v.union (vpq.countable.union b.1)) false
  have dd := du'.mono_left subset_union_right; have dx := dd.mono subset_union_left subset_union_left; have pp := dx.mono subset_union_left subset_union_left; have qq := dx.mono subset_union_right subset_union_right; have ppqq := (pq.union_right (dx.mono subset_union_left subset_union_right)).union_left ((dx.symm.mono subset_union_left subset_union_right).union_right pq'); have vpq' := p'.is.1.mul q'.valid pq'; have vpp := p.is.1.mul p'.is.1 pp; have vqq := q.valid.mul q'.valid qq
  have deg (i) : (M * (P * P')).deg i ∈ Set.Icc 2 (2 + 3 * e) := by
    have := And.intro (m.deg i) (And.intro (p.deg i) (p'.deg i))
    simp only [Form.mul_deg, Pi.zero_apply] at this ⊢
    cases i <;> grind only [halfFrameDegree, Set.mem_Icc]
  have gen : (M * (P * P')).gen = 3 ∧ (M * (P * P')).count = 15 := by simp [m.gen, p.gen, p'.gen, m.count, p.count, p'.count]
  have tt := dd.mono subset_union_right subset_union_right; have subn : c.T ∪ c.R ⊆ (P * Q).sites ∪ T := b.subset.trans subset_union_right; have subn' : c'.T ∪ c'.R ⊆ (P' * Q').sites ∪ T' := b'.subset.trans subset_union_right; have onN : On ((P * Q).sites ∪ T) c.N := On.mono b.on_sites (union_subset_union (Subset.refl _) sdiff_subset); have onN' : On ((P' * Q').sites ∪ T') c'.N := On.mono b'.on_sites (union_subset_union (Subset.refl _) sdiff_subset); have dt := (b.disjoint.union_right (dd.mono subset_union_left subset_union_right)).union_left ((dd.symm.mono subset_union_left subset_union_right).union_right b'.disjoint); have fits := b.join (G := P * P' * (Q * Q')) b' (Class.inf _ b.neutral b'.neutral) ((inf_le_inf b.le b'.le).trans (inf_inf_inf_comm ..).le) tt (by rw [mul_mul_mul_comm P P' Q Q']; exact dt) (by rw [mul_mul_mul_comm P P' Q Q']; exact Class.inf _ (On.mono b.on_sites fun _ m => m.elim (fun a => Or.inl (Or.inl a)) (fun a => Or.inr ⟨Or.inl a.1, fun h => h.elim a.2 (fun r => Set.disjoint_left.1 tt a.1 (b'.subset (Or.inr r)))⟩)) (On.mono b'.on_sites fun _ m => m.elim (fun a => Or.inl (Or.inr a)) (fun a => Or.inr ⟨Or.inr a.1, fun h => h.elim (fun r => Set.disjoint_left.1 tt (b.subset (Or.inr r)) a.1) a.2⟩))); have dU : Disjoint U ((P * P' * (Q * Q')).sites ∪ (T ∪ T')) := by rw [mul_mul_mul_comm P P' Q Q']; exact ((du.mono_right subset_union_left).union_right (du'.mono subset_union_left subset_union_left)).union_right ((du.mono_right subset_union_right).union_right (du'.mono subset_union_left subset_union_right))
  refine ⟨P * P', Q * Q', _, _, p.is.mul p'.is pp, vqq, by simp [q.numbers, q'.numbers], ppqq, dU, fits,
    (Heights.inf_inf_sup (N := c.N) (N' := c'.N) (A := c.Z) (A' := c'.Z) (T := (P * Q).sites ∪ T) onN (On.mono b.scalar.on_sites (subset_union_left.trans subn)) (On.compl onN' dd) (On.compl b'.scalar.on_sites (dd.mono_right (subset_union_left.trans subn')))).trans (by simp [z, z', bot_sup_eq, inf_bot_eq]),
    by simpa [mul_assoc] using (m.made.mul p.made (by simp)).mul p'.made (by simp), ⟨gen.1, gen.2, deg⟩, (h.and h').mono fun u ⟨h, h'⟩ 𝒦 k => ?_⟩
  have up := dU.mono_right (subset_union_left.trans subset_union_left); have uq := dU.mono_right (subset_union_right.trans subset_union_left); have mp := up.mono_left um; have fp := up.mono_left uf; have fq := uq.mono_left uf; have mq := uq.mono_left um; have late : 𝒦.Late ((M * (P * P')).amb u) := by
    rw [← mul_assoc]
    exact ((m.splits k true).late.mul (p.splits k true).late.plain (by simp [m.gen, p.gen]) (mp.mono_right subset_union_left)).mul (p'.splits k true).late.plain
      (by simp [m.gen, p'.gen]) ((mp.mono_right subset_union_right).union_left pp)
  refine ⟨late, fun R r l => ?_⟩
  have fine := 𝒲.fine k
  have t : Θ ∈ Set.Icc θ₀ Θ := ⟨by linarith, le_rfl⟩
  have a : |2 - 2 * σ - (2 - 2 * σ)| ≤ e := by simpa using ‹0 < e›.le
  obtain ⟨⟨G, eV, eQ⟩, G', eV', eQ'⟩ := And.intro (𝒲.cut q k) (𝒲.cut q' k)
  have ins : ∀ i, Inside (cond i (Q.space u) (Q'.space u)) (cond i (V.space u) (V'.space u)) := Bool.rec (𝒲.inside q' u) (𝒲.inside q u)
  have eq : (c.join c' (c.N ⊓ c'.N)).at u = c.at u * c'.at u := by
    have onL : Lies ((P * Q).sites ∪ T) (neutralLat 𝓛 c.N) := lies_lat.2 ((𝓛.emb 0).toPoint.on onN); have onL' : Lies ((P' * Q').sites ∪ T') (neutralLat 𝓛 c'.N) := lies_lat.2 ((𝓛.emb 0).toPoint.on onN')
    change c'.d u (c.d u (neutralLat 𝓛 (c.N ⊓ c'.N))) = _
    rw [neutralLat_inf (On.indep onN onN' dd), mul_comm, (b.down u).mul (neutralLat 𝓛 c'.N) (neutralLat 𝓛 c.N) (Lies.compl onL' (dd.mono_left subn)) (Lies.apart onL' onL dd.symm), mul_comm]
    exact (b'.down u).mul (c.at u) (neutralLat 𝓛 c'.N) (Lies.compl (b.lies u) (dd.symm.mono_left subn')) (Lies.apart (b.lies u) onL' dd)
  obtain ⟨x, x'⟩ := IsUnitOf.pair (F := (cond · (P.space u) (P'.space u))) (u := (cond · (c.at u) (c'.at u)))
    (T := (cond · ((P * Q).sites ∪ T) ((P' * Q').sites ∪ T'))) ins (by linarith) dd
    (Bool.rec ⟨p'.is.1.space u, pq', Set.subset_union_left, b'.lies u, h' 𝒦 k⟩ ⟨p.is.1.space u, pq, Set.subset_union_left, b.lies u, h 𝒦 k⟩)
  have lies := fits.lies u
  replace x' := eq ▸ x'
  replace x := eq ▸ x
  have ctt := b.1.union b'.1; have vf := (f true).1.mul (f false).1 ff; have vmp := m.is.1.mul vpp mp
  clear h h' z z' b b' eq
  refine ⟨by simpa using (𝒲.inside q u).1.times (𝒲.inside q' u).1 qq, by simpa using x, fun {Γ Z} og oz => ?_⟩
  generalize (c.join c' (c.N ⊓ c'.N)).at u = y at x x' lies
  clear fits
  obtain ⟨⟨A, ca, ga⟩, B, cb, zb⟩ := And.intro (exists_on Γ) (exists_on Z); let Y := (P * P' * (Q * Q')).sites ∪ (T ∪ T'); have cy : Y.Countable := (vpp.countable.union vqq.countable).union ctt; have cs := ((v.union cy).union ca).union cb; have fa := (f true).1.space u; have fb := (f false).1.space u
  have old (i) : 𝓛.Q.w.IsMeanExchangeable ((F i).space u).kernel := ((f i).1.values u).old (f i).1.field (by simp)
  obtain ⟨C, g, γ, dc, dg, g₁⟩ := exists_unit (T := U ∪ Y ∪ A ∪ B) fine s (by simp) (𝒲.unit_mem k (by simp)).1 t
    ((f true).linked k (le _)) fa G a (eQ ▸ q.valid.amb_is_space u) (eV ▸ q.built.1.amb_is_space u) (𝒲.inside q u) (fq.mono subset_union_left subset_union_left) cs
  obtain ⟨C', g', γ', dc', dg', g₂⟩ := exists_unit (T := U ∪ Y ∪ A ∪ B ∪ C.sites) fine s (by simp) (𝒲.unit_mem k (by simp)).1 t
    ((f false).linked k (le _)) fb G' a (eQ' ▸ q'.valid.amb_is_space u) (eV' ▸ q'.built.1.amb_is_space u) (𝒲.inside q' u) (fq.mono subset_union_right subset_union_right) (cs.union γ.1.countable); have cc := dc'.mono_left (subset_union_right.trans subset_union_left); have γγ := γ.times γ' cc; have dsc := (dc.mono_left subset_union_left).union_right (dc'.mono_left (subset_union_left.trans subset_union_left)); have dyc := dsc.mono_left (subset_union_right.trans (subset_union_left.trans subset_union_left)); have duc := dsc.mono_left (subset_union_left.trans (subset_union_left.trans subset_union_left)); have dpc := dyc.mono_left (subset_union_left.trans subset_union_left); have dqc := dyc.mono_left (subset_union_right.trans subset_union_left); have dfc := duc.mono_left uf; have dmc := duc.mono_left um
  obtain ⟨w, w'⟩ := IsUnitOf.pair (F := (cond · ((F true).space u * C) ((F false).space u * C'))) (u := (cond · g g'))
    (T := (cond · ((F true).space u * C * Q.space u).sites ((F false).space u * C' * Q'.space u).sites)) ins (by linarith) ((((ff.union_right (dfc.mono subset_union_left subset_union_right)).union_right (fq.mono subset_union_left subset_union_right)).union_left (((dfc.symm.mono subset_union_left subset_union_right).union_right cc).union_right (dqc.symm.mono subset_union_left subset_union_right))).union_left (((fq.symm.mono subset_union_left subset_union_right).union_right (dqc.mono subset_union_left subset_union_right)).union_right qq))
    (Bool.rec ⟨fb.mul γ'.1 (dfc.mono subset_union_right subset_union_right), (fq.mono subset_union_right subset_union_right).union_left (dqc.symm.mono subset_union_right subset_union_right), subset_rfl, dg', g₂⟩
      ⟨fa.mul γ.1 (dfc.mono subset_union_left subset_union_left), (fq.mono subset_union_left subset_union_left).union_left (dqc.symm.mono subset_union_left subset_union_left), subset_rfl, dg, g₁⟩)
  simp only [Bool.cond_true, Bool.cond_false, mul_mul_mul_comm _ C] at w w'
  have _ := 𝒲.κ_pos (g := 3) (by simp); have vm := m.is.1.space u; have vf' := fa.mul fb ff; have vp' := (p.is.1.space u).mul (p'.is.1.space u) pp; have vmf := vm.mul vf' mf; have vmfc := vmf.mul γγ.1 (dmc.union_left dfc); have vmp' := vm.mul vp' mp
  have bal : ((M * (P * P')).space u).toSample₂.BalancedAt 𝓛.Q.w Θ σ (4 * 𝒲.κ 3) := by
    have vol : 4 ≤ ((M * (P * P')).amb u).vol := by change _ ≤ (M * (P * P')).deg true * (M * (P * P')).deg false; nlinarith only [(deg true).1, (deg false).1]
    have _ := 𝒦.unit_pos 3
    have := fine.numbers
    refine ((fine.w ▸ (vmp.amb_is_space u).balancedAt (ξ := e) (μ := 4 * 𝒦.unit 3) (θ := Θ) ⟨late, ?_⟩ (by grind) ?_ (by positivity)
      (by rw [Form.amb_gen, gen.1]; gcongr)).raise (τ := e) (μ' := 4 * 𝒲.κ 3) (by linarith [𝒲.unit_near k (g := 3) (by simp)]) (p := by linarith)).mono le_rfl (by linarith) (by linarith)
    · simp only [Amb.tot, Form.amb_deg, Form.amb_count, gen.2]; push_cast; linarith [(deg true).2, (deg false).2]
    · nlinarith only [vol, (𝒦.η_le 5).trans fine.small, ‹0 < e›, ‹θ₀ ≤ 1›]
  simp only [Form.space_mul] at l r bal ⊢; have gw : Lies (((F true).space u * (F false).space u * (C * C') * (Q.space u * Q'.space u)).sites) (g * g') := Lies.mono (Lies.mul (Lies.inl dg) (Lies.inr dg')) (by simp only [Space.mul_sites]; exact Eq.subset (by ac_rfl))
  have o := multiples_nearly_fill_solutions (M := M.space u) (F := (F true).space u * (F false).space u) (N := P.space u * P'.space u) fine s (by simp) (𝒲.unit_mem k (by simp)).1 t l r bal
    (w := fun _ => 2 - 2 * σ) (Bool.rec G' G) (fun _ => a) (Bool.rec (eQ' ▸ q'.valid.amb_is_space u) (eQ ▸ q.valid.amb_is_space u))
    (Bool.rec (eV' ▸ q'.built.1.amb_is_space u) (eV ▸ q.built.1.amb_is_space u)) ins γγ ⟨vm, vf', vp'⟩
    ⟨qq, fp, mf.union_right mp, dmc.union_left (dfc.union_left dpc), (mq.union_left (fq.union_left ppqq)).union_left dqc.symm, Lies.compl lies ((dU.mono_left su).union_left dyc.symm), gw⟩ x.le w x' w'
  let D := (M * (F true * F false * (P * P')) * (Q * Q')).sites ∪ (T ∪ T'); have yd : Y ⊆ D := union_subset_union (union_subset_union (subset_union_right.trans subset_union_right) (Subset.refl _)) (Subset.refl _); have rd : (M * (F true * F false * (P * P'))).sites ⊆ D := subset_union_left.trans subset_union_left; have mfd : (M * (F true * F false)).sites ⊆ D := (union_subset_union (Subset.refl _) subset_union_left).trans rd; have mpd : (M * (P * P')).sites ⊆ D := (union_subset_union (Subset.refl _) subset_union_right).trans rd; have fqd : (F true * F false * (Q * Q')).sites ⊆ D := (union_subset_union (subset_union_left.trans subset_union_right) (Subset.refl _)).trans subset_union_left; have ag := On.compl ga (dsc.mono_left (subset_union_right.trans subset_union_left)).symm; have bz := On.compl zb (dsc.mono_left subset_union_right).symm; have gc : On (D ∪ (C * C').sites)ᶜ Γ := by rw [Set.compl_union]; exact On.inter og ag
  have i : y ≤ ball 0 := x.le.trans (by simp); have gy : Lies (D ∪ (C * C').sites) y := Lies.mono lies (yd.trans subset_union_left); have gθ := Class.inf _ gy (lies_sub.2 (On.mono vmfc.source_on (union_subset_union mfd (Subset.refl _)))); have off {J : 𝓛.K.Sub Unit} (hf : On (F true * F false * (Q * Q')).sitesᶜ J) (hc : On (C * C').sitesᶜ J) : On ((F true).space u * (F false).space u * (C * C') * (Q.space u * Q'.space u)).sitesᶜ J := On.mono (On.inter hf hc) fun _ a b => b.elim (fun c => c.elim (fun f => a.1 (Or.inl f)) a.2) (fun q => a.1 (Or.inr q)); have om := On.mono vmp'.source_on mpd; have orr := On.mono r.on_sites rd
  have n := len_inf_le_of_near_inclusion (X := y ⊓ sub (M.space u * ((F true).space u * (F false).space u) * (C * C')).source) (Γ := Γ) (Z := Z) (R := 𝓛.emb u R) (θ := Θ)
    (T := ((F true).space u * (F false).space u * (C * C') * (Q.space u * Q'.space u)).sites) (by linarith) (inf_le_left.trans i) (w.le.trans (by simp))
    (M.space u * (P.space u * P'.space u)).source gw (On.compl vmp'.source_on (((mf.symm.union_right fp).union_left (dmc.union_left dpc).symm).union_left (mq.union_left ppqq).symm)) (off (On.mono og (compl_subset_compl.mpr fqd)) ag) (off (On.mono oz (compl_subset_compl.mpr subset_union_left)) bz) (Lies.apart (lies_sub.2 gc) gθ disjoint_compl_left) (On.indep_compl om og).symm (On.indep_compl orr og).symm
  have yc := Lies.compl lies dyc.symm; have mc := On.compl vmf.source_on (dmc.union_left dfc).symm; have rc := On.compl r.on_sites (dmc.union_left (dfc.union_left dpc)).symm; have lc := lies_sub.2 γγ.1.source_on; have li := Class.inf _ (Class.inf _ yc (lies_sub.2 mc)) (lies_sub.2 ag); have lj := Class.sup _ (lies_sub.2 (Class.sup _ (Class.inf _ rc ag) bz)) (lies_ball _ Θ); grw [o, w.rank, Space.mul_source _ (C * C'), Hom.map_inf, ← inf_assoc y, inf_right_comm, len_inf_sub _ _ (C * C').source ((within_ball (inf_le_left.trans (inf_le_left.trans i)) Θ).trans_le le_sup_right) (Lies.apart lc li disjoint_compl_right) (Lies.apart lc lj disjoint_compl_right), γγ.rk_source] at n
  refine le_of_mul_le_mul_left (n.trans_eq ?_) γγ.1.rank_pos
  simp only [Form.space_mul, Space.mul_rank, Form.mul_rank, Form.space_rank, cond]
  ring

end RankTwoForms.Lift.Fixed.Window

-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
