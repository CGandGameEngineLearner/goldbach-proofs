import GaussianModel.RankTwo.Lift.FixedFrame.GeneralMatrixSolutions
import GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.GeneralSection

set_option maxHeartbeats 600000
noncomputable section
namespace RankTwoForms.Lift.Fixed
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass ValuedField Set Heights

section
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N M F Q C : Space K P} {X Y u u' : K.Mod Unit} {v : Weight P} {R Γ Z : K.Sub Unit}
  {θ θ₀ e δ σ κ : ℝ}

theorem exists_valid_ambientSystem (n : N.Valid) : ∃ A : Amb K P, A.Valid ∧ A.Is N :=
  ⟨factor N 0 0, ⟨n.1, n.lies, n.kernel_on, by simp, by simpa using n.rank_eq, n.rank_pos, by simp⟩, n, rfl, rfl, rfl, rfl⟩

theorem part_mul (N M : Space K P) (v : Weight P) [v.IsMean] (t : 0 ≤ θ) (x : X ≤ N.lat) (y : Y ≤ M.lat) (n : N.Valid := by valid) (m : M.Valid := by valid)
    (d : Disjoint N.sites M.sites := by sites) (a : Lies M.sitesᶜ X := by sites) (b : Lies N.sitesᶜ Y := by sites) (c : Apart X Y := by sites) :
    X * Y ≤ (N * M).lat ∧ (N * M).part v θ (X * Y) ≤ N.part v θ X ∧ (N * M).part v θ (X * Y) ≤ M.part v θ Y ∧
      N.part v θ X + M.part v θ Y ≤ θ + (N * M).part v θ (X * Y) := by
  obtain ⟨⟨A, va, i⟩, B, vb, k⟩ := And.intro (exists_valid_ambientSystem n) (exists_valid_ambientSystem m)
  simp only [← (i.mul k).3, ← (i.mul k).share, ← i.share, ← k.share, ← i.3, ← k.3, ← i.2, ← k.2] at x y a b ⊢
  have dab : Disjoint A.sites B.sites := by rwa [i.2, k.2]
  refine ⟨mul_le_mul_of_apart x y c (Lies.apart a vb.lies disjoint_compl_left) (Lies.apart va.lies vb.lies dab), A.share_mul_le_left v B θ X Y, A.share_mul_le_right v B θ X Y, ?_⟩
  have := A.deficit_mul_le v B θ X Y
  simp only [Amb.deficit_eq] at this
  linarith

structure IsUnitOf (N : Space K P) (v : Weight P) (θ δ : ℝ) (u : K.Mod Unit) : Prop where
  le : u ≤ N.lat
  rank : rk (span u) = N.rank
  part : θ - δ * θ ≤ N.part v θ u

def target (Q V : Bool → Space K P) : Bool → Space K P | true => V true * Q false | false => Q true * V false

structure Inside (Q V : Space K P) : Prop where
  const : Q.IsConst
  valid : V.Valid
  subset : V.sites ⊆ Q.sites
  le : Q.source ≤ V.source

theorem Inside.target {Q V : Bool → Space K P} (h : ∀ i, Inside (Q i) (V i)) (d : Disjoint (Q true).sites (Q false).sites) (i) :
    Inside (Q true * Q false) (target Q V i) := by
  obtain ⟨⟨a, va, sa, l⟩, b, vb, sb, k⟩ := And.intro (h true) (h false)
  cases i <;> rw [Fixed.target]
  exacts [⟨a.times b d, a.1.mul vb (d.mono_right sb), union_subset_union (Subset.refl _) sb, inf_le_inf_left _ k⟩, ⟨a.times b d, va.mul b.1 (d.mono_left sa), union_subset_union sa (Subset.refl _), inf_le_inf_right _ l⟩]

theorem IsUnitOf.pair [v.IsMean] {F Q V : Bool → Space K P} {u : Bool → K.Mod Unit} {T : Bool → Set Site} (q : ∀ i, Inside (Q i) (V i)) (t : 0 ≤ θ)
    (d : Disjoint (T true) (T false)) (h : ∀ i, (F i).Valid ∧ Disjoint (F i).sites (Q i).sites ∧ (F i * Q i).sites ⊆ T i ∧ Lies (T i) (u i) ∧
      IsUnitOf (F i * Q i) v θ δ (u i) ∧ (F i * V i).part v θ (u i) ≤ e) :
    IsUnitOf (F true * F false * (Q true * Q false)) v θ (2 * δ) (u true * u false) ∧ ∀ i, (F true * F false * target Q V i).part v θ (u true * u false) ≤ e := by
  obtain ⟨⟨qa, va, sua, i⟩, qb, vb, subb, j⟩ := And.intro (q true) (q false)
  obtain ⟨⟨fa, da, sa, oa, a, l⟩, fb, db, sb, ob, b, k⟩ := And.intro (h true) (h false)
  have na := fa.mul qa.1 da; have nb := fb.mul qb.1 db; have ma := fa.mul va (da.mono_right sua); have mb := fb.mul vb (db.mono_right subb); have sa' : (F true * V true).sites ⊆ T true := (union_subset_union (Subset.refl _) sua).trans sa; have sb' : (F false * V false).sites ⊆ T false := (union_subset_union (Subset.refl _) subb).trans sb; have ab := Lies.apart oa ob d; have oab := Lies.compl oa (d.symm.mono_left sb); have oba := Lies.compl ob (d.mono_left sa)
  simp only [Bool.forall_bool, target, mul_mul_mul_comm (F true) (F false)]
  obtain ⟨x, -, -, y⟩ := part_mul _ _ v t a.le b.le na nb (d.mono sa sb) oab oba ab
  exact ⟨⟨x, by rw [span_mul, rk_times _ _ (On.indep (Lies.span oa) (Lies.span ob) d), a.rank, b.rank]; rfl, by linarith [a.part, b.part]⟩,
    (part_mul _ _ v t a.le (b.le.trans (Space.lat_mono _ j)) na mb (d.mono sa sb') (Lies.compl oa (d.symm.mono_left sb')) oba ab).2.2.1.trans k, (part_mul _ _ v t (a.le.trans (Space.lat_mono _ i)) b.le ma nb (d.mono sa' sb) oab (Lies.compl ob (d.mono_left sa')) ab).2.1.trans l⟩

theorem len_inf_le_of_near_inclusion {T : Set Site} (t : 0 ≤ θ) (x : X ≤ ball 0) (l : u ≤ ball 0) (A : K.Sub Unit) (_ : Lies T u) (_ : On Tᶜ A) (_ : On Tᶜ Γ) (_ : On Tᶜ Z)
    (_ : Apart (sub Γ) X) (_ : Indep Γ A) (_ : Indep Γ R) : len (X ⊓ sub Γ) (sub (R ⊓ Γ ⊔ Z) ⊔ ball θ) ≤
      rk Γ * len X (u ⊓ sub A ⊔ (sub R ⊔ ball θ)) + rk (span u) * len (lat (A ⊓ Γ)) (sub Z ⊔ ball θ) := by
  have a : (u ⊓ sub A ⊔ (sub R ⊔ ball θ)) ⊓ sub Γ ≤ u * lat (A ⊓ Γ) ⊔ (sub (R ⊓ Γ ⊔ Z) ⊔ ball θ) := by
    rw [← mul_lat (Q := Γ), sup_mul_eq, sup_mul_eq, mul_lat, mul_lat, mul_lat, mul_lat, inf_assoc, ← Hom.map_inf, ← Hom.map_inf]
    gcongr
    exacts [le_sup_left, inf_le_left]
  have b : u * (sub Z ⊔ ball θ) ≤ sub (R ⊓ Γ ⊔ Z) ⊔ ball θ := by
    rw [mul_sup_eq, mul_sub_eq, mul_ball_eq]
    exact sup_le_sup (sub.mono (inf_le_right.trans le_sup_right)) (by simpa using (twist θ).mono l)
  have _ : u * lat (A ⊓ Γ) ≤ ball 0 := by rw [mul_lat]; exact inf_le_left.trans l
  grw [len_triangle (X ⊓ sub Γ) (u * lat (A ⊓ Γ) ⊔ (sub (R ⊓ Γ ⊔ Z) ⊔ ball θ)) (sub (R ⊓ Γ ⊔ Z) ⊔ ball θ), len_sup_of_le le_rfl]
  gcongr ?_ + ?_
  · rw [← len_inf_sub X (u ⊓ sub A ⊔ (sub R ⊔ ball θ)) Γ, ← len_inf_of_le (Z := u ⊓ sub A ⊔ _) inf_le_right]
    exact len_mono_right _ a
  · grw [len_mono_right _ b (Within.mul (by within) (by within)), len_mul_right u (lat (A ⊓ Γ)) (sub Z ⊔ ball θ), eq_len, len_twist_self u zero_le_one, one_mul]

end

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j} {𝒦 : Kit ℋ.K ℋ.Q.P}
  {N M F C : Space ℋ.K ℋ.Q.P} {X u u' : ℋ.K.Mod Unit} {R : ℋ.K.Sub Unit} {T : Set Site} {g : ℕ} {θ θ₀ Θ e σ κ Λ : ℝ}
  (f : 𝒦.Fine ℋ.Q.w Λ Θ θ₀ e) (s : SmallErrorBounds σ Λ e) (l : g ≤ 8) (k : 𝒦.unit g ∈ Icc (κ / 2) κ) (t : θ ∈ Icc θ₀ Θ)
include f s l k t

theorem exists_unit {i w} {Q V : Space _ _} (h : 𝒦.Linked θ₀ e g κ (halfFrameDegree σ i) F) (v : F.Valid) [ℋ.Q.w.IsMeanExchangeable F.kernel] (G : 𝒦.Cut i (σ ^ 3)⁻¹ w)
    (a : |w - (2 - 2 * σ)| ≤ e) (q : G.Q.Is Q) (b : G.V.Is V) (m : Inside Q V) (d : Disjoint F.sites Q.sites) (c : T.Countable) :
    ∃ C : Space _ _, ∃ u, C.IsConst ∧ Disjoint (T ∪ (F * Q).sites) C.sites ∧ Lies (F * C * Q).sites u ∧ IsUnitOf (F * C * Q) ℋ.Q.w θ (6 * σ) u ∧
      (F * C * V).part ℋ.Q.w θ u ≤ 2 * (e * θ) := by
  obtain ⟨⟨qg, vg, sg, _, -⟩, _, _, ⟨_, _⟩, -⟩ := G.facts f s a
  obtain ⟨⟨_, _, _, _, _, _, _⟩, ⟨_, _⟩, _, _, _, _, _, _, _, _⟩ := And.intro f.numbers (And.intro t s)
  have p : 0 < θ := by linarith
  have ⟨_, _, _, _⟩ := m
  obtain ⟨C, N', N, γ, dc, n, rfl, z, y, h⟩ := h (T ∪ Q.sites) (c.union m.const.1.countable) (fun k => if k = i then w else 0) (by grind [halfFrameDegree])
  replace h := (h θ t.1).symm
  obtain ⟨_, vc, en⟩ := h.facts; have qc := dc.mono_left (subset_union_right.trans subset_union_left); have fcq := d.union_left qc.symm
  have nq : Disjoint N'.sites Q.sites := by rw [← en]; exact fcq
  have nl := (y i).2.late; have dnq : Disjoint N.sites G.Q.sites := by rw [n.2, q.2]; exact nq
  have _ : N.size ≤ 15 := by rw [N.size_eq, N.tot_def]; have : (N.count : ℝ) ≤ 9 := mod_cast z; grind [y true, y false, halfFrameDegree]
  have r : 𝒦.Frame (N * G.V) := (nl.mul G.plain (G.gen ▸ nl.gen_pos) (dnq.mono_right sg)).frame (by rw [Amb.mul_size]; linarith)
  have j := n.mul q nq
  have x : N.source * G.Q.source ⊓ 𝒦.zero (N * G.V) θ ≤ (N' * Q).lat := j.3 ▸ inf_le_left
  obtain ⟨Y, y₁, y₂, y₃, h₁, h₂⟩ := h.transfer m.const x nq.symm
  have _ := 𝒦.unit_pos N.gen
  have _ := 𝒦.η_pos
  have η : Λ ^ 2 * 𝒦.η ≤ e * θ := by grw [← t.1, ← f.small, ← 𝒦.error_mono (k := 2) (by norm_num), show Λ ≤ 𝒦.H by linarith]
  have h₀ : 𝒦.unit N.gen * (σ ^ 2 * (θ - 5 * σ * θ)) ≤ (N' * Q).bulk ℋ.Q.w θ (𝒦.unit N.gen * σ ^ 2) (N.source * G.Q.source ⊓ 𝒦.zero (N * G.V) θ) :=
    j.1.le_bulk fun J o w => by
      grw [G.balanced f s a (by simpa using (y i).2) l z (fun k => (y k).1) dnq t (X := N.source * G.Q.source ⊓ 𝒦.zero (N * G.V) θ) inf_le_left
        (((N * G.V).share_le_share 𝒦.w θ inf_le_right).trans (r.share_zero θ)) η (by rw [𝒦.length_of_le _ le_sup_left]; positivity) o w,
        j.share, f.w, Kit.Data.length, j.5, show (N * G.Q).gen = N.gen by degs]
      exact le_of_eq (by field_simp)
  have v : (F * C * Q).Valid := vc.mul m.const.1 fcq
  replace h₁ := h₁ univ (𝒦.unit N.gen * σ ^ 2) (by positivity)
  replace h₂ := h₂ univ V m.valid (nq.symm.mono_left m.subset) m.le
  rw [Weight.restrict_univ] at h₁ h₂
  grw [← h₀, v.bulk_le_part _ θ (𝒦.unit N.gen * σ ^ 2) y₁, show κ ≤ 2 * 𝒦.unit N.gen by linarith [k.1]] at h₁
  have : ℋ.Q.w.IsMeanExchangeable (F * C * Q).kernel := by
    rwa [show (F * C * Q).kernel = F.kernel from funext fun z => by simp [γ.kernel_bot, m.const.kernel_bot]]
  have o : span Y = (F * C * Q).source := le_antisymm ((span.mono y₁).trans (span_lat _).le) ((span_lat _).ge.trans y₂.span_le)
  have _ := v.rank_pos; have oy := y₃ (N.sites ∪ G.Q.sites) (Class.inf _ (Lies.mul (Lies.inl nl.valid.lies) (Lies.inr qg.1.lies)) (Lies.mono (r.lies_zero θ) (union_subset_union (Subset.refl _) sg))); rw [n.2, q.2, ← en] at oy
  obtain ⟨z⟩ := ℋ.Q.w.nonempty
  obtain ⟨u, U, ⟨cU, du, ou, i, -, e₁⟩, tu, e₂⟩ := exists_isSection_lenShare (X := Y) (r := (F * C * Q).rank) ℋ.Q.w _ v.kernel_on v.1 c
    (fun z => (o ▸ v.rank_eq z).le) (by rw [o, ← v.rank_eq z]; exact excess_le_rk₂ ..) (mul_pos (half_pos ‹0 < σ›) v.rank_pos) (Lies.mono oy (union_subset (union_subset subset_union_right subset_union_left) (Subset.refl _)))
  replace e₂ : (F * C * Q).part ℋ.Q.w θ Y ≤ (F * C * Q).part ℋ.Q.w θ u + θ * (σ / 2) := by
    have := v.rank_pos
    grw [Space.part, Space.share, e₂ _ (fun _ => θ) θ y₁ p.le fun _ => le_rfl, add_div, ← mul_assoc, mul_div_cancel_right₀ _ this.ne']
    rfl
  refine ⟨{ C with sites := C.sites ∪ U }, u, ⟨⟨γ.1.1.union cU, On.inl γ.1.source_on, fun z => On.inl (γ.1.kernel_on z), γ.1.4, γ.1.5⟩,
    Space.ext rfl rfl (funext γ.kernel_bot) γ.rk_source.symm⟩, ((dc.mono_left (subset_union_left.trans subset_union_left)).union_left ((dc.mono_left subset_union_right).union_left qc)).union_right (tu.union_left (du.mono_left (union_subset (subset_union_left.trans subset_union_left) subset_union_right))), Lies.mono ou (union_subset (union_subset (union_subset_union (Subset.refl _) subset_union_left |>.trans subset_union_left) subset_union_right) (subset_union_right.trans (subset_union_right.trans subset_union_left))), ⟨i.trans y₁, e₁, ?_⟩, ?_⟩
  · change _ ≤ (F * C * Q).part ℋ.Q.w θ u
    suffices θ - 11 / 2 * σ * θ ≤ (F * C * Q).part ℋ.Q.w θ Y by linarith
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 𝒦.unit N.gen * σ ^ 2)
    have : e * (2 + σ ^ 2) ≤ σ ^ 3 / 2 := by nlinarith only [‹0 < e›, ‹99 * e ≤ σ ^ 3›, pow_le_one₀ (n := 2) ‹0 < σ›.le (by linarith)]
    linarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ θ * 𝒦.unit N.gen)]
  · change (F * C * V).part ℋ.Q.w θ u ≤ _
    have _ := y₁.trans (Space.lat_mono _ m.le)
    refine ((vc.mul m.valid (fcq.mono_right m.subset)).share_mono _ i fun _ => le_rfl).trans (h₂.trans ?_)
    grw [← (n.mul b (nq.mono_right m.subset)).share, ← f.w, (N * G.V).share_le_share 𝒦.w θ (inf_le_right (b := 𝒦.zero (N * G.V) θ)), r.share_zero θ]
    linarith [le_mul_of_one_le_left 𝒦.η_pos.le (one_le_pow₀ (n := 2) ‹1 ≤ Λ›)]

theorem bulk_both {w : Bool → ℝ} {Q V : Bool → Space _ _} (h : 𝒦.Linked θ₀ e g κ (fun _ => 4) F) (G : ∀ i, 𝒦.Cut i (σ ^ 3)⁻¹ (w i))
    (a : ∀ i, |w i - (2 - 2 * σ)| ≤ e) (q : ∀ i, (G i).Q.Is (Q i)) (b : ∀ i, (G i).V.Is (V i)) (m : ∀ i, Inside (Q i) (V i)) (γ : C.IsConst) (v : F.Valid)
    (d : Disjoint (Q true).sites (Q false).sites) (fc : Disjoint F.sites C.sites) (fcq : Disjoint (F * C).sites (Q true * Q false).sites)
    (x : X ≤ (F * (C * (Q true * Q false))).lat) (z : ∀ i, (F * (C * target Q V i)).part ℋ.Q.w θ X ≤ 8 * (e * θ)) :
    (F * (C * (Q true * Q false))).bulk ℋ.Q.w θ (16 * κ) X ≤ (4 + 16 * σ) * θ * κ := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, ⟨_, _⟩, _, _, _, _, _, _, _, _⟩ := And.intro f.numbers (And.intro t s)
  have p : 0 < θ := by linarith
  have _ := (𝒦.unit_pos g).trans_le k.2
  have τ := Inside.target m d
  have cq := fcq.mono_left subset_union_right; have fcqq := fc.union_right (fcq.mono_left subset_union_left)
  have γ' := γ.times (τ true).1 cq
  obtain ⟨T, cT, ox⟩ := exists_lies X
  obtain ⟨D, N', N, δ, dd, n, rfl, c, y, h⟩ := h ((C * (Q true * Q false)).sites ∪ T) (γ'.1.countable.union cT) 0 fun _ => by simp
  replace h := h θ t.1
  obtain ⟨-, _, en⟩ := h.facts; have cqd := dd.mono_left (subset_union_left.trans subset_union_left); have fd := dd.mono_left subset_union_right; have od := Lies.compl ox (dd.mono_left (subset_union_right.trans subset_union_left)).symm; have cqfd := fcqq.symm.union_right cqd
  obtain ⟨C', cc, i⟩ := γ.exists_isConst_ambient
  have ncq : Disjoint N'.sites (C * (Q true * Q false)).sites := by rw [en]; exact cqfd.symm
  obtain ⟨Y, y₁, -, -, h₁, h₂⟩ := h.transfer γ' (X := X ⊓ sub D.source) (by rw [mul_right_comm]; exact Space.inf_le_lat x D) cqfd
  replace h₂ (i) : (N' * (C * target Q V i)).part ℋ.Q.w θ Y ≤ 9 * (e * θ) := by
    obtain ⟨_, vi, si, l⟩ := τ i; have vs := γ.1.mul vi (cq.mono_right si); have ss : (C * target Q V i).sites ⊆ (C * (Q true * Q false)).sites := union_subset_union (Subset.refl _) si
    have := h₂ univ (C * target Q V i) vs (cqfd.mono_left ss) (inf_le_inf_left _ l)
    rw [mul_right_comm F, Space.part_inf _ D _ _ (x.trans (F.lat_mono (M := C * target Q V i) (inf_le_inf_left _ l))) (v.mul vs (fcqq.mono_right ss)) δ.1 (fd.union_left (cqd.mono_left ss)) od, Weight.restrict_univ] at this
    linarith [z i]
  replace h₁ := h₁ univ (16 * κ) (by positivity)
  rw [mul_right_comm F, (v.mul γ'.1 fcqq).bulk_inf δ _ _ _ x (fd.union_left cqd) od] at h₁
  have nl := (y true).2.late; have nc := ncq.mono_right subset_union_left; have nq := (ncq.mono_right subset_union_right).union_left cq; have nq₁ := nq.mono_right subset_union_left; have nq₂ := nq.mono_right subset_union_right; have nc' : Disjoint N.sites C'.sites := by rw [n.2, i.2]; exact nc
  have j₀ := n.mul i nc; have j₁ := j₀.mul (q true) nq₁; have j := j₁.mul (q false) (nq₂.union_left d); have jv := (j₀.mul (b true) (nq₁.mono_right (m true).subset)).mul (q false) (nq₂.union_left (d.mono_left (m true).subset)); have jv' := j₁.mul (b false) ((nq₂.union_left d).mono_right (m false).subset)
  simp only [Bool.forall_bool, target, ← mul_assoc N', ← mul_assoc (N' * C), ← j.3, ← jv.share,
    ← jv'.share] at h₁ h₂ y₁
  have _ : N.size ≤ 19 := by rw [N.size_eq, N.tot_def]; have : (N.count : ℝ) ≤ 9 := mod_cast c; grind [y true, y false]
  have := 𝒦.unit_pos N.gen; have dnq : Disjoint (N * C').sites ((G true).Q.sites ∪ (G false).Q.sites) := by rw [j₀.2, (q true).2, (q false).2]; exact nq
  obtain ⟨⟨⟨qa, -⟩, -⟩, ⟨qb, -⟩, -⟩ := And.intro ((G true).facts f s (a _)) ((G false).facts f s (a _)); have dab : Disjoint (G true).Q.sites (G false).Q.sites := by rw [(q true).2, (q false).2]; exact d
  have fn := (nl.frame (by linarith)).mul_const cc nc'; have fab := (fn.mul_const qa (dnq.mono_right subset_union_left)).mul_const qb ((dnq.mono_right subset_union_right).union_left dab); have h₃ := j.bulk_le (𝒦 := 𝒦) (θ := θ) (Λ := 16 * κ) fab univ (by degs) y₁ (by positivity)
  rw [f.w] at h₃
  grw [h₃, show (N * C' * (G true).Q * (G false).Q).gen = N.gen by degs,
    Kit.Data.Cut.dim_both f s G a fn.late (by degs) (by simpa [cc.count]) (fun i => by simpa [cc.deg] using (y i).1) dnq dab t y₁
      (f.w ▸ h₂.2) (f.w ▸ h₂.1), k.2, (𝒦.η_le 5).trans f.small, t.1, Weight.restrict_univ] at h₁
  linarith [mul_le_mul_of_nonneg_right ‹99 * e ≤ σ› (by positivity : 0 ≤ θ * κ), show 0 ≤ e * θ * κ by positivity]

theorem multiples_nearly_fill_solutions {w : Bool → ℝ} {Q V : Bool → Space _ _} (h : 𝒦.Linked θ₀ e g κ (fun _ => 4) (M * (F * N))) (r : (M * (F * N)).Tight ℋ.Q.w R θ₀ e (16 * κ))
    (z : (M * N).toSample₂.BalancedAt ℋ.Q.w θ σ (4 * κ)) (G : ∀ i, 𝒦.Cut i (σ ^ 3)⁻¹ (w i)) (a : ∀ i, |w i - (2 - 2 * σ)| ≤ e) (q : ∀ i, (G i).Q.Is (Q i))
    (b : ∀ i, (G i).V.Is (V i)) (m : ∀ i, Inside (Q i) (V i)) (γ : C.IsConst) (v : M.Valid ∧ F.Valid ∧ N.Valid)
    (d : Disjoint (Q true).sites (Q false).sites ∧ Disjoint F.sites N.sites ∧ Disjoint M.sites (F * N).sites ∧ Disjoint (M * (F * N)).sites C.sites ∧
      Disjoint (M * (F * N) * C).sites (Q true * Q false).sites ∧ Lies (M * F * C).sitesᶜ u ∧ Lies (F * C * (Q true * Q false)).sites u')
    (x : u ≤ (N * (Q true * Q false)).lat) (y : IsUnitOf (F * C * (Q true * Q false)) ℋ.Q.w θ (2 * (6 * σ)) u')
    (x' : ∀ i, (N * target Q V i).part ℋ.Q.w θ u ≤ 2 * (e * θ)) (y' : ∀ i, (F * C * target Q V i).part ℋ.Q.w θ u' ≤ 2 * (e * θ)) :
    len (u ⊓ sub (M * F * C).source) (u' ⊓ sub (M * N).source ⊔ (sub R ⊔ ball θ)) ≤ 99 * σ * θ * κ * (M * (F * N) * (C * (Q true * Q false))).rank := by
  obtain ⟨⟨_, _, _, _, _, _, _⟩, ⟨_, _⟩, _, _, _, _, _, _, _, _⟩ := And.intro f.numbers (And.intro t s)
  obtain ⟨⟨vm, vf, vn⟩, d, dfn, dmfn, dmc, dq, ou, ou'⟩ := And.intro v d; have mf := dmfn.mono_right subset_union_left; have mn := dmfn.mono_right subset_union_right; have mc := dmc.mono_left subset_union_left; have fc := dmc.mono_left (subset_union_left.trans subset_union_right); have nc := dmc.mono_left (subset_union_right.trans subset_union_right)
  have p : 0 < θ := by linarith
  have _ := (𝒦.unit_pos g).trans_le k.2; have cq := dq.mono_left subset_union_right; have rq := dq.mono_left subset_union_left; have fq := rq.mono_left (subset_union_left.trans subset_union_right); have nq := rq.mono_left (subset_union_right.trans subset_union_right); have mq := rq.mono_left subset_union_left
  have τ := Inside.target m d
  have γ' := γ.times (τ true).1 cq; have fcq := fq.union_left cq; have rcc := dmc.union_right rq; have vfc := vf.mul γ.1 fc; have vmfc := (vm.mul vf mf).mul γ.1 (mc.union_left fc); have vmn := vm.mul vn mn
  set W := M * (F * N) * (C * (Q true * Q false)) with hW
  have ω := r.times γ' rcc; have nmfc := (mn.symm.union_right dfn.symm).union_right nc; have qmfc := (mq.symm.union_right fq.symm).union_right cq.symm; have fcmn := (mf.symm.union_right dfn).union_left (mc.symm.union_right nc.symm); have qmn := mq.symm.union_right nq.symm; have fcqmn := fcmn.union_left qmn; have omn := Lies.compl ou' fcqmn.symm
  have e₁ (V) : N * V * (M * F * C) = M * (F * N) * (C * V) := by ac_rfl
  have e₂ (V) : F * C * V * (M * N) = M * (F * N) * (C * V) := by ac_rfl
  have i₁ : u ⊓ sub (M * F * C).source ≤ W.lat := by rw [hW, ← e₁]; exact Space.inf_le_lat x _
  have i₂ : u' ⊓ sub (M * N).source ≤ W.lat := by rw [hW, ← e₂]; exact Space.inf_le_lat y.le _
  have i := sup_le i₁ i₂
  have h₁ := bulk_both f s l k t h G a q b m γ r.valid d dmc dq i fun k => by
      obtain ⟨_, vk, sk, l⟩ := τ k; have vc := γ.1.mul vk (cq.mono_right sk); have ss : (C * target Q V k).sites ⊆ (C * (Q true * Q false)).sites := union_subset_union (Subset.refl _) sk
      have ii := i.trans ((M * (F * N)).lat_mono (M := C * target Q V k) (inf_le_inf_left _ l))
      have a := Space.part_inf _ (M * F * C) ℋ.Q.w θ (x.trans (Space.lat_mono _ l)) (vn.mul vk (nq.mono_right sk)) vmfc (nmfc.union_left (qmfc.mono_left sk)) ou
      have b := Space.part_inf _ (M * N) ℋ.Q.w θ (y.le.trans (Space.lat_mono _ l)) (vfc.mul vk (fcq.mono_right sk)) vmn (fcmn.union_left (qmn.mono_left sk)) omn
      rw [e₁] at a
      rw [e₂] at b
      exact ((r.valid.mul vc (rcc.mono_right ss)).share_sup_le _ (fun _ => θ) _ _ ii.within).trans (by linarith [x' k, y' k, mul_pos ‹0 < e› p])
  have h₂ := ω.len_le_bulk t.1 i le_rfl
  have h₃ := ω.part_zero p.le
  set Z := W.zero θ (R ⊓ (C * (Q true * Q false)).source)
  have n : (F * C * (Q true * Q false)).Valid := vfc.mul (τ true).const.1 fcq
  have j : u' ⊔ twist θ (F * C * (Q true * Q false)).lat ≤ _ := sup_le y.le (twist_le_self p.le _)
  have h₄ := Space.le_len_mul (C := M * N) (Z := Z) (m := fun _ => θ) n vmn fcqmn z (fun _ => ⟨p.le, le_rfl⟩) j ⟨θ, le_sup_right⟩ (Class.sup _ ou' (lies_twist.2 n.lies))
    (by rw [e₂]; exact W.zero_le ..) (by rw [e₂]; exact ⟨θ, le_sup_right⟩)
  have := ω.valid.rank_pos
  grw [← Space.mul_rank, sup_mul_eq (I' := twist θ (F * C * (Q true * Q false)).lat) (Lies.apart ou' vmn.lies fcqmn) (Lies.apart (lies_twist.2 n.lies) vmn.lies fcqmn), twist_mul, ← Space.lat_mul n vmn fcqmn, e₂, len_sup_of_le le_sup_right, mul_lat,
    ← n.share_mono ℋ.Q.w (le_sup_left (a := u')) fun _ => le_rfl, ← Space.part, ← Space.part, ← y.part, h₃] at h₄
  have w : W.lat ≲ Z := ⟨θ, le_sup_right⟩
  grw [h₁, div_le_iff₀ this, len_sup_eq _ _ Z] at h₂
  grw [len_mono_right _ (sup_le_sup_left (show Z ≤ sub R ⊔ ball θ from
    sup_le_sup (inf_le_right.trans (sub.mono inf_le_left)) (by simp [twist_lat])) _)]
  linarith [mul_le_mul_of_nonneg_right ‹99 * e ≤ σ› (by positivity : 0 ≤ θ * κ * W.rank), show 0 ≤ e * θ * κ * W.rank by positivity]

end RankTwoForms.Lift.Fixed

-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
