import GaussianModel.RankTwo.Lift.BoundedHeight.SystemCopies

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass Lin.Sub ValuedField Heights

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {F F' G : Form 𝓛} {P P' T V : Set Site} {N Z : E.Sub Unit} {s s' : ℝ} {c c' : Cheap 𝓛} {X Y : MainLog → 𝓛.K.Mod Unit}

def IsNeutralQuotientLattice (F : Form 𝓛) (P : Set Site) (s : ℝ) (X : MainLog → 𝓛.K.Mod Unit) : Prop := ∃ c : Cheap 𝓛, c.Fits F P s ∧ c.at = X

namespace Cheap

variable (𝓛) in
@[simps] def of (N : E.Sub Unit) : Cheap 𝓛 := ⟨N, ⊥, ∅, ∅, fun _ => id⟩

theorem fits_of (n : 𝓛.neutral N) (l : N ≤ F.N) (o : On F.sites N) (p : 0 ≤ s) : (of 𝓛 N).Fits F ∅ s :=
  ⟨by simp, by simp, n, l, by simpa, by simp, .bot p, fun _ => by simpa using .id⟩

@[simps] def join (c c' : Cheap 𝓛) (N : E.Sub Unit) : Cheap 𝓛 := ⟨N, c.Z ⊔ c'.Z, c.T ∪ c'.T, c.R ∪ c'.R, fun u X => c'.d u (c.d u X)⟩

macro_rules | `(tactic| sites) => `(tactic| (simp only [join_N, join_Z, join_T, join_R]; sites))

namespace Fits
variable (h : c.Fits F P s)
include h

theorem facts : Disjoint F.sites P ∧ On (F.sites ∪ P \ c.R) c.N ∧ c.T ∪ c.R ⊆ P ∧ On c.T c.Z ∧ Disjoint c.T c.R :=
  ⟨h.disjoint, h.on_sites, h.subset, h.scalar.on_sites, (h.down 0).disjoint⟩

protected theorem join (k : c'.Fits F' P' s') (n : 𝓛.neutral N) (l : N ≤ G.N) (d : Disjoint P P' := by sites) (e : Disjoint G.sites (P ∪ P') := by sites)
    (o : On (G.sites ∪ (P ∪ P') \ (c.R ∪ c'.R)) N := by sites) : (c.join c' N).Fits G (P ∪ P') (s + s') :=
  have := h.subset; have := k.subset
  ⟨h.countable.union k.countable, e, n, l, o, by sites, h.scalar.sup k.scalar ((d.mono h.subset k.subset).mono Set.subset_union_left Set.subset_union_left), fun u => by
    rw [join_Z, Hom.map_sup]; exact (h.down u).comp (k.down u) (d.mono h.subset k.subset)⟩

theorem lies (u) : Lies (F.sites ∪ P) (c.at u) := have := h.facts; (h.down u).lies_of (by sites) (by sites)

theorem at_le (f : F.Valid) (u) : c.at u ≤ F.L :=
  have := h.facts; have := f.lies; (h.down u).le_off (f.lat ▸ lat_mono ((𝓛.emb 0).mono h.le)) (Lies.compl f.lies (h.disjoint.mono_right h.subset).symm)

theorem join_left (k : c'.Fits F' P' s') (d : Disjoint (F.sites ∪ P) P' := by sites) : (c.join c' c.N).at = c.at :=
  funext fun u => have := h.lies u; have := k.subset; (k.down u).off (c.at u) (Lies.compl (h.lies u) (d.mono_right k.subset).symm)

theorem join_right (k : c'.Fits F' P' s') (d : Disjoint (F'.sites ∪ P') P := by sites) : (c.join c' c'.N).at = c'.at :=
  funext fun u => have := h.subset; have := k.on_sites; congrArg (c'.d u) ((h.down u).off (neutralLat 𝓛 c'.N) (Lies.compl (lies_lat.2 ((𝓛.emb 0).toPoint.on (On.mono k.on_sites (Set.union_subset_union (Set.Subset.refl _) Set.sdiff_subset)))) (d.mono_right h.subset).symm))

end Fits

theorem exists_of_scalar (z : 𝓛.Scalar T s Z) (v : V.Countable) (d : Disjoint V T) (l : F.sites ⊆ V) :
    ∃ (c : Cheap 𝓛) (P : _), c.Fits F P s ∧ Disjoint V P ∧ c.Z = Z ∧ c.T = T := by
  obtain ⟨R, r, i, e⟩ := exists_infinite (v.union z.countable)
  choose f h using fun u => exists_isDown (Z := 𝓛.emb u Z) z.countable (by simpa using z.on_sites) (by simpa using z.rk_lt) i (e.mono_left Set.subset_union_right)
  exact ⟨⟨⊥, Z, T, R, f⟩, T ∪ R, ⟨z.countable.union r, (d.union_right (e.mono_left Set.subset_union_left)).mono_left l, Class.bot _, bot_le, Class.bot _, le_rfl, z, h⟩, d.union_right (e.mono_left Set.subset_union_left), rfl, rfl⟩

end Cheap

theorem Form.Valid.isNeutralQuotientLattice_const (f : F.Valid) (p : 0 ≤ s) : IsNeutralQuotientLattice F ∅ s fun _ => F.L :=
  ⟨_, Cheap.fits_of f.neutral le_rfl f.source_on p, funext fun _ => f.lat.symm⟩

theorem bot_lattice_family_small (p : 0 ≤ s) : IsNeutralQuotientLattice F ∅ s fun _ => ⊥ :=
  ⟨_, Cheap.fits_of (Class.bot _) bot_le (Class.bot _) p, funext fun _ => by simp [Cheap.at, neutralLat]⟩

namespace IsNeutralQuotientLattice
variable (h : IsNeutralQuotientLattice F P s X)
include h

theorem countable : P.Countable := h.elim fun _ h => h.1.countable

theorem disjoint : Disjoint F.sites P := h.elim fun _ h => h.1.disjoint

theorem lies (u) : Lies (F.sites ∪ P) (X u) := h.elim fun _ h => h.2 ▸ h.1.lies u

theorem le (f : F.Valid) (u) : X u ≤ F.L := h.elim fun _ h => h.2 ▸ h.1.at_le f u

theorem mono (l : s ≤ s') : IsNeutralQuotientLattice F P s' X := h.imp fun _ h => ⟨{ h.1 with scalar := h.1.scalar.mono l }, h.2⟩

theorem congr (e : F.sites = G.sites) (l : F.N ≤ G.N) : IsNeutralQuotientLattice G P s X :=
  h.imp fun _ ⟨h, k⟩ => ⟨{ h with disjoint := e ▸ h.disjoint, le := h.le.trans l, on_sites := e ▸ h.on_sites }, k⟩

protected theorem mul (g : G.Valid) (d : Disjoint G.sites (F.sites ∪ P)) : IsNeutralQuotientLattice (G * F) P s fun u => G.L * X u := by
  obtain ⟨c, h, rfl⟩ := h
  have := h.facts; have := g.source_on; have oc : On (F.sites ∪ P) c.N := On.mono h.on_sites (Set.union_subset_union (Set.Subset.refl _) Set.sdiff_subset)
  refine ⟨{ c with N := G.N ⊓ c.N }, ⟨h.countable, (d.mono_right Set.subset_union_right).union_left h.disjoint, Class.inf _ g.neutral h.neutral, inf_le_inf_left _ h.le, by sites, h.subset, h.scalar,
    h.down⟩, funext fun u => ?_⟩
  dsimp only [Cheap.at]
  rw [neutralLat_inf (On.indep g.source_on oc d), g.lat]; exact (h.down u).mul (neutralLat 𝓛 G.N) (neutralLat 𝓛 c.N) (Lies.compl (g.lat ▸ g.lies) (d.mono_right (h.subset.trans Set.subset_union_right)).symm) (Lies.apart (g.lat ▸ g.lies) (lies_lat.2 ((𝓛.emb 0).toPoint.on oc)) d)

protected theorem sup (k : IsNeutralQuotientLattice F P' s' Y) (d : Disjoint P P') : IsNeutralQuotientLattice F (P ∪ P') (s + s') fun u => X u ⊔ Y u := by
  obtain ⟨c, h, rfl⟩ := h; obtain ⟨c', k, rfl⟩ := k
  have dl := h.disjoint.union_right k.disjoint; have ol : On (F.sites ∪ (P ∪ P') \ (c.R ∪ c'.R)) c.N := On.mono h.on_sites (Set.union_subset_union (Set.Subset.refl _) fun _ u => ⟨Or.inl u.1, fun v => v.elim u.2 (fun i => Set.disjoint_left.1 d u.1 (k.subset (Or.inr i)))⟩)
  have orr : On (F.sites ∪ (P ∪ P') \ (c.R ∪ c'.R)) c'.N := On.mono k.on_sites (Set.union_subset_union (Set.Subset.refl _) fun _ u => ⟨Or.inr u.1, fun v => v.elim (fun i => Set.disjoint_left.1 d (h.subset (Or.inr i)) u.1) u.2⟩); have m := h.join k (Class.sup _ h.neutral k.neutral) (sup_le h.le k.le) d dl (Class.sup _ ol orr)
  have off : F.sites ∪ (P ∪ P') \ (c.R ∪ c'.R) ⊆ (c.R ∪ c'.R)ᶜ := fun _ x => x.elim (fun i v => Set.disjoint_left.1 dl i (v.elim (fun a => Or.inl (h.subset (Or.inr a))) (fun a => Or.inr (k.subset (Or.inr a))))) And.right; refine ⟨_, m, funext fun u => ?_⟩
  rw [← h.join_left k (k.disjoint.union_left d), ← h.join_right k (h.disjoint.union_left d.symm), Cheap.at, Cheap.join_N, neutralLat, Hom.map_sup, 𝓛.lat_sup_neutral h.neutral k.neutral]
  exact (m.down u).sup _ _ (lies_lat.2 ((𝓛.emb 0).toPoint.on (On.mono ol off))) (lies_lat.2 ((𝓛.emb 0).toPoint.on (On.mono orr off)))

end IsNeutralQuotientLattice

theorem exists_power {C θ H ε π : ℝ} (h : 𝓛.Sections C) (f : F.Valid) (v : V.Countable) (t : 0 < θ) (p : 0 < H) (e : 0 < ε) (q : 0 < π) :
    ∃ P Y, Disjoint V P ∧ IsNeutralQuotientLattice F P (C * θ) Y ∧
      𝓛.Likely (π + π) fun u => len (Y u) (twist θ F.L) ≤ ε ∧ len (twist θ F.L) (Y u ⊔ twist H F.L) ≤ ε := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (mul_pos q e) (θ + H)
  obtain ⟨T, Z, Γ, a, z, n, o, k⟩ := h.power (v.union f.countable) t d
  obtain ⟨c, P, m, b, rfl, rfl⟩ := Cheap.exists_of_scalar (F := .const 𝓛 ∅ ⊤) z (v.union f.countable) a (by simp)
  have := m.facts; have r := z.pos; have := f.lies; have := f.integral; have df := b.mono_left Set.subset_union_right; have off := On.compl o (m.down 0).disjoint.symm
  have m' : Cheap.Fits { c with N := Γ } (.const 𝓛 ∅ ⊤) P _ := ⟨m.countable, m.disjoint, n, le_top, On.mono o (fun _ i => Or.inr ⟨m.subset (Or.inl i), Set.disjoint_left.1 (m.down 0).disjoint i⟩), m.subset, z, m.down⟩
  refine ⟨P, _, b.mono_left Set.subset_union_left, (IsNeutralQuotientLattice.mul ⟨_, m', rfl⟩ f (by simpa using df)).congr (by simp) (by simp), ?_⟩
  refine ((k.le.likely (η := π) (fun _ => len_nonneg ..) (mul_pos r e) (by nlinarith [mul_pos r (mul_pos p d)])).and
    ((k.ge p.le).likely (η := π) (fun _ => len_nonneg ..) (mul_pos r e) (by nlinarith [mul_pos r (mul_pos t d)])
      (bdd_len (fun _ => le_rfl) fun _ => le_sup_right))).mono fun u ⟨k, k'⟩ => ?_
  have y : Lies P (c.d u (neutralLat 𝓛 Γ)) := (m.down u).lies_of (lies_lat.2 ((𝓛.emb 0).toPoint.on (On.mono o (Set.subset_union_left.trans m.subset)))) m.subset
  have i : c.d u (neutralLat 𝓛 Γ) ≤ ball 0 := (m.down u).le_off inf_le_right; have og : Lies c.Rᶜ (neutralLat 𝓛 Γ) := lies_lat.2 ((𝓛.emb 0).toPoint.on off)
  have key {X Y : 𝓛.K.Mod Unit} (w : X ≲ Y) (x : Lies P X) (y : Lies P Y) : len (F.L * X) (F.L * Y) ≤ len X Y := by
    have := len_mul_target X Y F.L ⊥ ⊥ (h := Lies.apart (Class.prod _ x (Class.prod _ y (lies_sub.2 (Class.bot _)))) (Class.prod _ f.lies (lies_sub.2 (Class.bot _))) df.symm)
    simp only [Lax.map_bot, sup_bot_eq, mul_comm _ F.L] at this
    exact this.trans_le (mul_le_of_le_one_right (len_nonneg ..) ((excess_le_rk₂ ..).trans (by simpa using rk_le_card (span F.L))))
  dsimp only [Cheap.at]
  rw [← mul_ball_eq, ← mul_ball_eq, ← mul_sup_eq (Lies.apart f.lies y df) (by sites)]
  refine ⟨(key (by within) y (by sites)).trans ?_, (key (by within) (by sites) (by sites)).trans ?_⟩
  · rwa [(m.down u).len_off _ _ (x := og), Emb.rk_eq, div_le_iff₀' r, sup_comm, ← lat_emb n u]
  · rw [← (m.down u).off (ball θ), ← (m.down u).off (ball H), ← (m.down u).sup _ _ og, (m.down u).len_eq _ _ (y := Class.sup _ og (lies_ball _ _)), Emb.rk_eq, div_le_iff₀' r, sup_right_comm]
    simpa [Legs.embeddedLattice, lat_emb n] using k'

end RankTwoForms.Lift

-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
