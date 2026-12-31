import GaussianModel.RankTwo.Lift.BoundedHeight.LatticeSums
import GaussianModel.RankTwo.Lift.BoundedHeight.Parameters.Defs
import GaussianModel.RankTwo.Lift.Basic.LengthsAndDimensions
import GaussianModel.RankTwo.Heights.Sections.CongruenceSolutions
import GaussianModel.RankTwo.Foundations.ValuedFields.Generators

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass Lin.Sub ValuedField Heights

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {F G : Form 𝓛} {P P' V : Set Site} {R : E.Sub Unit} {s κ θ : ℝ} {X Y : MainLog → 𝓛.K.Mod Unit} {b : Budget 𝓛}

namespace Budget
variable (b)

theorem H_pos : 0 < b.H := by linarith [b.large]

theorem μ_pos : 0 < b.μ := b.H_pos.trans_le b.le_μ

theorem pow_le (n : ℕ) (l : n ≤ 19 := by norm_num) : 99 * (b.μ ^ n * b.ζ) ≤ b.η := by
  have := b.ζ_pos; have := b.μ_pos; have o := b.large.trans b.le_μ
  grw [← b.ζ_le, o, ← mul_assoc, ← pow_succ']; gcongr <;> linarith

theorem le_M' : b.H ≤ b.M := by
  refine le_of_mul_le_mul_left ?_ b.ζ_pos
  nlinarith [b.pow_le 1, b.η_le, b.le_M, b.le_μ, b.ζ_pos, b.μ_pos]

theorem M_large : 99 ≤ b.M := b.large.trans b.le_M'

theorem M_pos : 0 < b.M := b.H_pos.trans_le b.le_M'

end Budget

theorem Cheap.Fits.share_le {c : Cheap 𝓛} (h : c.Fits G P s) (f : F.Valid) (n : 𝓛.neutral R) (l : R ≤ F.N) (o : On c.Rᶜ R) (d : Disjoint F.sites P) (t : 0 ≤ θ) (u) :
    (F.amb u).share 𝓛.Q.w θ (c.d u (neutralLat 𝓛 R)) ≤ θ / (1 - rk c.Z) * exc (Fun.const E R) (F.A ⊔ Fun.const E c.Z) / F.rank := by
  have df := (d.mono_right h.subset).symm; have := h.subset; have := f.lies; have := f.rank_pos; have := h.scalar.pos
  have i : neutralLat 𝓛 R ≤ F.L := f.lat ▸ lat_mono ((𝓛.emb 0).mono l)
  rw [Amb.share_eq, ← ((f.values u).sup (.const c.Z)).share_emb Huge.w_mem, Weight.share, ← Weight.const_mul]
  refine div_le_div_of_nonneg_right (Weight.mono _ (fun z => ?_) (Amb.bdd_val (N := F.amb u) θ ((h.down u).le_off i (Lies.compl f.lies df)))) f.rank_pos.le
  have := f.values_on u z
  dsimp only [Amb.val, Form.amb]
  rw [(h.down u).len_off _ _ (y := Lies.compl (Class.sup _ (lies_twist.2 f.lies) (lies_sub.2 (f.values_on u z))) df), sup_assoc, ← Hom.map_sup, Emb.rk_eq, div_mul_eq_mul_div, 𝓛.emb_neutral u n]
  gcongr
  grw [← i, len_twist_sup_sub _ _ t, span_lat]

namespace Budget.Relations
variable (r : b.Relations F κ R) (f : F.Valid)
include r f
set_option maxHeartbeats 550000 in
theorem exists_exact (x : IsNeutralQuotientLattice G P s X) (y : IsNeutralQuotientLattice F P' s Y) (l : G.N ≤ F.N) (m : b.M ≤ s) (v : V.Countable) (fg : F.sites ⊆ G.sites) (gv : G.sites ⊆ V)
    (dv : Disjoint V (P ∪ P')) (dp : Disjoint P P') : ∃ Q B, Disjoint V Q ∧ P ∪ P' ⊆ Q ∧ IsNeutralQuotientLattice G Q (s ^ 12) B ∧
      (∀ u, B u ≤ X u ∧ ∃ W ≤ F.L, (F.amb u).share 𝓛.Q.w b.H W ≤ 4 * b.H * b.ζ ∧ B u ≤ Y u ⊔ W) ∧
      𝓛.Likely b.M⁻¹ fun u => len (X u ⊓ (Y u ⊔ sub (𝓛.emb u R))) (B u ⊔ ball b.H) ≤ b.ζ * (κ * F.rank) := by
  obtain ⟨c, N, h, n, i, o, rfl, rfl⟩ : ∃ (c : Cheap 𝓛) (N : _), c.Fits G (P ∪ P') (s + s) ∧ 𝓛.neutral N ∧ N ≤ F.N ∧ On (G.sites ∪ (P ∪ P') \ c.R) N ∧ c.at = X ∧
      (c.d · (neutralLat 𝓛 N)) = Y := by
    obtain ⟨⟨c, h, rfl⟩, c', k, rfl⟩ := And.intro x y
    have dg := dv.mono_left gv; have ol : On (G.sites ∪ (P ∪ P') \ (c.R ∪ c'.R)) c.N := On.mono h.on_sites (Set.union_subset_union (Set.Subset.refl _) fun _ u => ⟨Or.inl u.1, fun v => v.elim u.2 (fun i => Set.disjoint_left.1 dp u.1 (k.subset (Or.inr i)))⟩)
    exact ⟨_, c'.N, h.join k h.neutral h.le dp dg ol, k.neutral, k.le, On.mono k.on_sites (Set.union_subset_union fg fun _ u => ⟨Or.inr u.1, fun v => v.elim (fun i => Set.disjoint_left.1 dp (h.subset (Or.inr i)) u.1) u.2⟩), h.join_left k ((dg.mono_right Set.subset_union_right).union_left dp), h.join_right k (((dg.mono_left fg).mono_right Set.subset_union_left).union_left dp.symm)⟩
  clear x y
  have df := dv.mono_left (fg.trans gv); have fc := (Fun.const E).on (On.compl h.scalar.on_sites (df.mono_right (Set.subset_union_left.trans h.subset))); have := h.facts; have := r.on_sites; have := f.source_on; have := f.kernel_on; have := f.lies
  have q := h.scalar.pos; have ρ := f.rank_pos; have κ0 := r.pos; have ζ := b.ζ_pos; have M := b.M_large; have M0 := b.M_pos; have H := b.H_pos
  have s0 := M0.trans_le m
  obtain ⟨C, lC, sec⟩ := b.sections
  obtain ⟨w, ew⟩ : ∃ w, w = b.M ^ 4 * (3 * s) := ⟨_, rfl⟩
  have big : b.M * (3 * s) ≤ w := by rw [ew]; gcongr; exact le_self_pow₀ (by linarith) (by simp)
  have w1 : 1 ≤ w := by nlinarith only [big, M, m]
  have cost : 𝓛.BothSizesLeCost ((1 - rk c.Z) * (κ * F.rank) / b.M ^ 3 * w) (R ⊔ F.N ⊓ c.Z) := fun k => by
    have a := (r.costs k).mul_pow (T := F.sites) (N' := ⊤) (h.scalar.costs k) f.neutral (Class.top _) ((Fun.const E).mono r.le) (by simp) ‹_› (by sites) (by simp)
      fc
    simp only [Lax.map_top, pow_unit, inf_top_eq, Emb.rk_eq, ← excess_of_ge₂ r.le] at a
    simp only [Hom.map_sup, Hom.map_inf]
    refine a.mono ?_
    grw [r.corank, ew]; simp; field_simp; linarith
  obtain ⟨T, Z, Γ, W, d, z, nΓ, nW, oΓ, oW, iΓ, e, obeys, -, mean⟩ := sec.solve (V := V ∪ (P ∪ P')) (ε := (1 - rk c.Z) * (b.ζ * F.rank)) h.neutral n cost h.on_sites o
    (Class.sup _ (On.inl (On.mono r.on_sites fg)) (Class.inf _ (On.inl (On.mono f.source_on fg)) (On.inr (On.mono h.scalar.on_sites fun _ m => ⟨h.subset (Or.inl m), Set.disjoint_left.1 (h.down 0).disjoint m⟩)))) (Set.union_subset_union gv Set.sdiff_subset) (v.union h.countable) one_pos w1 le_rfl (by positivity) (by positivity)
  obtain ⟨c', Q, k, d', rfl, rfl⟩ := Cheap.exists_of_scalar (F := G) z (v.union h.countable) d (gv.trans Set.subset_union_left)
  have := k.facts; have q' := z.pos; have pq := d'.mono_left Set.subset_union_right; have dq := dv.union_right (d'.mono_left Set.subset_union_left); have fq := dq.mono_left (fg.trans gv); have gq := dq.mono_left gv
  have st : G.sites ∪ (P ∪ P') \ c.R ∪ c'.T ⊆ G.sites ∪ (P ∪ P' ∪ Q) \ (c.R ∪ c'.R) := by rintro x ((a|b)|c); exact Or.inl a; exact Or.inr ⟨Or.inl b.1, fun e => e.elim b.2 (fun m => Set.disjoint_left.1 pq b.1 (k.subset (Or.inr m)))⟩; exact Or.inr ⟨Or.inr (k.subset (Or.inl c)), fun e => e.elim (fun m => Set.disjoint_left.1 pq (h.subset (Or.inr m)) (k.subset (Or.inl c))) (Set.disjoint_left.1 (k.down 0).disjoint c)⟩
  have g := h.join k nΓ (iΓ.trans h.le) pq gq (On.mono oΓ st); have rkZ := h.scalar.rk_sup z (pq.mono (Set.subset_union_left.trans h.subset) (Set.subset_union_left.trans k.subset))
  have notR : G.sites ∪ (P ∪ P' ∪ Q) \ (c.R ∪ c'.R) ⊆ (c.R ∪ c'.R)ᶜ := fun _ x => x.elim (fun i v => Set.disjoint_left.1 gq i (v.elim (fun a => Or.inl (h.subset (Or.inr a))) (fun a => Or.inr (k.subset (Or.inr a))))) And.right; have iW : W ≤ F.N := le_sup_left.trans (e.ge.trans (sup_le (iΓ.trans (h.le.trans l)) i))
  have same {N} (o : On (G.sites ∪ (P ∪ P') \ c.R) N) (u) : c.d u (neutralLat 𝓛 N) = (c.join c' Γ).d u (neutralLat 𝓛 N) :=
    ((k.down u).off _ (Lies.compl ((h.down u).lies_of (lies_lat.2 ((𝓛.emb 0).toPoint.on (On.mono o (Set.union_subset_union gv Set.sdiff_subset)))) (h.subset.trans Set.subset_union_right)) (d'.mono_right k.subset).symm)).symm
  have eR : (c.join c' Γ).R = c.R ∪ c'.R := rfl; have sn := Set.subset_union_left.trans st; have rwg := On.mono oW (st.trans notR); have rn := On.mono o (sn.trans notR); have rc := On.mono h.on_sites (sn.trans notR); have rγ := On.mono oΓ (st.trans notR)
  have eT : (c.join c' Γ).T = c.T ∪ c'.T := rfl; have ff := (fq.mono_right g.subset).symm; have doq := (d'.mono_right (Set.subset_union_left.trans k.subset)).symm
  refine ⟨_, _, dq, Set.subset_union_left, IsNeutralQuotientLattice.mono ⟨_, g, rfl⟩ ?_, fun u => ?_, ?_⟩
  · have : 0 ≤ C := by linarith [sec.one_le]
    grw [div_one, ← sq, ew, lC.trans m, m]
    have := le_self_pow₀ (a := s) (n := 11) (by linarith) (by simp)
    nlinarith only [this, M, m]
  · simp only [Cheap.at, same h.on_sites, same o, Cheap.join_N]
    refine ⟨(g.down u).mono (lat_mono ((𝓛.emb 0).mono iΓ)), _, (g.down u).le_off (X := neutralLat 𝓛 W) (f.lat ▸ lat_mono ((𝓛.emb 0).mono iW)) (Lies.compl f.lies ff), ?_, ?_⟩
    · have a := r.sized.mul_pow (T := F.sites) (N' := ⊤) (h.scalar.costs 1) f.neutral (Class.top _) inf_le_left (by simp) ‹_› (by sites) (by simp) fc
      replace a := obeys (by have ofc := On.compl f.kernel_on (doq.mono_right ((fg.trans gv).trans Set.subset_union_left)); have ofn := On.compl f.source_on (doq.mono_right ((fg.trans gv).trans Set.subset_union_left)); have oz := On.compl h.scalar.on_sites (doq.mono_right ((Set.subset_union_left.trans h.subset).trans Set.subset_union_right)); sites) a
      simp only [Lax.map_top, pow_unit, inf_top_eq, Emb.rk_eq] at a
      have x : rk F.N - rk (Fun.const E F.N ⊓ F.A) = F.rank := by rw [← f.rank_eq, excess_eq_rank_sub_rank_inf₂, Emb.rk_eq]
      have y : exc (Fun.const E (R ⊔ F.N ⊓ c.Z)) (Fun.const E F.N ⊓ F.A ⊔ Fun.const E F.N ⊓ Fun.const E c.Z) ≤ (1 - rk c.Z) * (b.ζ * F.rank) := by
        have e := Heights.inf_inf_sup (T := F.sites) (N := Fun.const E F.N) (A := F.A) (N' := ⊤) (A' := Fun.const E c.Z) (by sites) ‹_› (by simp) fc
        have p := congrArg Sys.rank (sys_mul (S := F.sites) (N := Fun.const E R) (A := F.A) (N' := ⊤) (A' := Fun.const E c.Z) (by sites) ‹_› (by simp) fc)
        simp only [inf_top_eq, top_inf_eq, Sys.rank_mul, Sys.rank_sys] at e p
        rw [Hom.map_sup, Hom.map_inf, exc, sup_assoc, sup_of_le_right (a := _ ⊓ Fun.const E c.Z) le_sup_right, ← exc, ← e, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_of_le_left ((Fun.const E).mono r.le), ← excess_eq_rank_sub_rank_inf₂, ← p, excess_of_ge₂ le_top]
        rw [mul_comm]; simp [q, r.share]
      have t : ((1 - rk c.Z) * (b.M * F.rank) + F.rank * ((1 - rk c.Z) * (s + s))) / w ≤ (1 - rk c.Z) * (b.ζ * F.rank) := by
        grw [← big]; field_simp; nlinarith only [b.le_M, m, s0]
      rw [x, show rk (⊤ : E.Sub Unit) = 1 by simp] at a
      grw [y, t] at a
      replace a : exc (Fun.const E W) (F.A ⊔ Fun.const E (c.Z ⊔ c'.Z)) ≤ _ := (excess_mono₃ le_rfl (by rw [Hom.map_sup]; order)).trans a
      grw [g.share_le f nW iW rwg fq H.le, Cheap.join_Z, rkZ, a]
      apply le_of_eq; field_simp; ring
    · rw [← (g.down u).sup (neutralLat 𝓛 N) (neutralLat 𝓛 W) (lies_lat.2 ((𝓛.emb 0).toPoint.on rn)) (lies_lat.2 ((𝓛.emb 0).toPoint.on rwg))]
      refine (g.down u).mono ?_
      rw [sup_comm, ← 𝓛.lat_sup_neutral nW n, ← Hom.map_sup, ← e]
      exact lat_mono ((𝓛.emb 0).mono le_sup_left)
  · refine ((mean b.H (by linarith [b.large])).likely (t := b.ζ * (κ * F.rank) * ((1 - rk c.Z) * (1 - rk c'.Z))) (fun _ => len_nonneg ..) (by positivity) ?_
      (bdd_len (s := 0) (fun _ => inf_le_left.trans inf_le_right) fun _ => le_sup_right)).mono fun u a => ?_
    · grw [b.le_M']; field_simp; linarith [b.le_M]
    have D := g.down u; have r₁ := lies_lat.2 ((𝓛.emb 0).toPoint.on rn); have r₂ := lies_lat.2 ((𝓛.emb 0).toPoint.on rc); have r₃ := lies_lat.2 ((𝓛.emb 0).toPoint.on rγ); have fr := Lies.compl (lies_sub.2 ((𝓛.emb u).toPoint.on r.on_sites)) ff; have rs := Lies.mono fr (Set.compl_subset_compl.mpr Set.subset_union_right)
    have zc : On (G.sites ∪ (P ∪ P') \ c.R) c.Z := On.mono h.scalar.on_sites fun _ m => Or.inr ⟨h.subset (Or.inl m), Set.disjoint_left.1 (h.down 0).disjoint m⟩; have rz := lies_sub.2 ((𝓛.emb u).toPoint.on (On.mono zc (sn.trans notR))); simp only [Cheap.at, same h.on_sites, same o, Cheap.join_N]
    rw [← D.off (sub (𝓛.emb u R)) fr, ← D.off (ball b.H), ← D.sup (neutralLat 𝓛 N) (sub (𝓛.emb u R)) r₁ rs, ← D.sup (neutralLat 𝓛 Γ) (ball b.H) r₃ (lies_ball _ _)]
    have e : (c.join c' Γ).d u (neutralLat 𝓛 c.N) ⊓ (c.join c' Γ).d u (neutralLat 𝓛 N ⊔ sub (𝓛.emb u R)) =
        (c.join c' Γ).d u (neutralLat 𝓛 c.N ⊓ (neutralLat 𝓛 N ⊔ sub (𝓛.emb u R) ⊔ sub (𝓛.emb u c.Z))) := by
      have this (X) (x : Lies Qᶜ X) : (c.join c' Γ).d u X = c.d u X := (k.down u).off _ (Lies.mono ((h.down u).lies_of x (pq.mono_left h.subset).subset_compl_right) (Set.compl_subset_compl.mpr k.subset))
      have sq : G.sites ∪ (P ∪ P') \ c.R ⊆ Qᶜ := (d'.mono_left (Set.union_subset_union gv Set.sdiff_subset)).subset_compl_right; have qc := lies_lat.2 ((𝓛.emb 0).toPoint.on (On.mono h.on_sites sq)); have qnr := Class.sup _ (lies_lat.2 ((𝓛.emb 0).toPoint.on (On.mono o sq))) (lies_sub.2 ((𝓛.emb u).toPoint.on (On.compl r.on_sites (fq.mono_right Set.subset_union_right).symm))); have qz := lies_sub.2 ((𝓛.emb u).toPoint.on (On.mono zc sq)); rw [this (neutralLat 𝓛 c.N) qc, this (neutralLat 𝓛 N ⊔ sub (𝓛.emb u R)) qnr, this (neutralLat 𝓛 c.N ⊓ (neutralLat 𝓛 N ⊔ sub (𝓛.emb u R) ⊔ sub (𝓛.emb u c.Z))) (Class.inf _ qc (Class.sup _ qnr qz)), (h.down u).inf _ _]
    rw [e, D.len_eq (neutralLat 𝓛 c.N ⊓ (neutralLat 𝓛 N ⊔ sub (𝓛.emb u R) ⊔ sub (𝓛.emb u c.Z))) (neutralLat 𝓛 Γ ⊔ ball b.H) (x := Class.inf _ r₂ (Class.sup _ (Class.sup _ r₁ rs) rz)) (y := Class.sup _ r₃ (lies_ball _ _)), Emb.rk_eq, Cheap.join_Z, rkZ, div_le_iff₀ (mul_pos q q')]
    simp only [Legs.embeddedLattice, lat_emb h.neutral, lat_emb n, lat_emb nΓ, pow_unit, Hom.map_sup, Hom.map_inf] at a ⊢
    refine le_trans (len_mono (le_inf inf_le_left ?_) (by order)) a
    have p {N} (l : N ≤ F.N) : neutralLat 𝓛 N ≤ sub (𝓛.emb u F.N) := 𝓛.emb_neutral u f.neutral ▸ (lat_le_sub _).trans (sub.mono ((𝓛.emb 0).mono l))
    rw [← sup_assoc, inf_comm (sub _), ← sup_inf_assoc_of_le _ (sup_le (p i) (sub.mono ((𝓛.emb u).mono r.le))), inf_comm]
    exact inf_le_inf_left _ (p (h.le.trans l))

end Budget.Relations
end RankTwoForms.Lift

-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
