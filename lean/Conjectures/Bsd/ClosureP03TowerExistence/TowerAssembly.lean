import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.TowerSections
import Conjectures.Bsd.ClosureP03TowerExistence.TowerLaws

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/Tower/Build/Basic.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Tower.Construction

open AG Filter

open scoped TensorProduct

variable {T : Tower} [T.CoreBridge] [T.Levels]
  {W V : HMat ℕ} {D : ℕ} {I J : Finset ℕ}

private def incl (T : Tower) [T.CoreBridge] [T.Levels] (h : Valid D W) :
    (T.levelLine D W).sects →ₗ[KB] T.H W :=
  ((T.ofLevel D W).comp ((T.levelLine D W).sects.restrictScalars KB).subtype).codRestrict _
    (fun _ => T.level_le D W (T.ofLevel_mem h.1 h.2 _))

private lemma in_range (h : Valid D W) (s : T.H W) (hs : s.val ∈ T.level D W) :
    s ∈ (incl T h).range :=
  ⟨⟨_,T.levelSection_mem D W s.val⟩,Subtype.ext (T.ofLevel_levelSection hs)⟩

private lemma tensor_in_range (x : T.H W ⊗[KB] T.H V) :
    ∀ᶠ D in divFilter, ∀ (h : Valid D W) (k : Valid D V),
      x ∈ (TensorProduct.map (incl T h) (incl T k)).range := by
  induction x using TensorProduct.inductionWithZero with
  | zero => exact Eventually.of_forall fun _ _ _ => Submodule.zero_mem _
  | add _ _ hx hy => exact (hx.and hy).mono fun _ ha h k =>
      Submodule.add_mem _ (ha.1 h k) (ha.2 h k)
  | tmul s t =>
    filter_upwards [T.eventually_level s.property, T.eventually_level t.property]
      with D hs ht h k
    obtain ⟨u,rfl⟩ := in_range h s hs
    obtain ⟨v,rfl⟩ := in_range k t ht
    exact ⟨u ⊗ₜ v, TensorProduct.map_tmul ..⟩

private lemma diagram (h : Valid D W) (k : Valid D V)
    (x : (T.levelLine D W).sects ⊗[KB] (T.levelLine D V).sects) :
    T.tensorMul W V (TensorProduct.map (incl T h) (incl T k) x) =
      T.ofSection D (T.levelLine D W + T.levelLine D V)
        (TensorProduct.lift ((T.levelLine D W).Γmul (T.levelLine D V)) x).val := by
  induction x using TensorProduct.inductionWithZero with
  | zero => simp
  | add _ _ hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
  | tmul s t =>
    rw [TensorProduct.map_tmul, tensorMul_tmul, TensorProduct.lift.tmul]
    exact (T.ofSection_mul h.1 (T.levelLine_strict h.2) (T.levelLine_strict k.2)
      s.property t.property).symm

variable [Curve.WidthRank]

private lemma injective (hW : W.Width I) (hV : V.Width J) (hd : Disjoint I J) :
    Function.Injective (T.tensorMul W V) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨D,h,k,u⟩ := ((eventually_valid hW.allowed).and
    ((eventually_valid hV.allowed).and (tensor_in_range x))).exists
  obtain ⟨y,rfl⟩ := u h k
  rw [diagram] at hx
  suffices y = 0 by rw [this, map_zero]
  apply (T.E.kunneth_width kbI color (on_scale hW.on D) (on_scale hV.on D) hd).1
  rw [map_zero]
  refine Subtype.ext (T.ofSection_inj h.1 ((T.levelLine_strict h.2).add (T.levelLine_strict k.2))
    (Subtype.property _) (Subtype.property _) ?_)
  exact hx.trans (map_zero (T.ofSection D _)).symm

variable [Seeds T]

private lemma range_eq (hW : W.Width I) (hV : V.Width J) (hd : Disjoint I J) :
    (T.tensorMul W V).range = T.H (W+V) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x,rfl⟩
    induction x using TensorProduct.inductionWithZero with
    | zero => simp
    | add _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
    | tmul s t => rw [tensorMul_tmul]; exact mul_mem s.property t.property
  · intro a ha
    obtain ⟨D,h,k,hl⟩ := ((eventually_valid hW.allowed).and
      ((eventually_valid hV.allowed).and (T.eventually_level ha))).exists
    have he := T.ofLevel_levelSection hl
    have hm := T.levelSection_mem D (W+V) a
    rw [ofLevel, T.levelLine_add h.2 k.2] at he
    rw [T.levelLine_add h.2 k.2] at hm
    obtain ⟨x,hx⟩ := (T.E.kunneth_width kbI color
      (on_scale hW.on D) (on_scale hV.on D) hd).2 ⟨_,hm⟩
    refine ⟨_, (diagram h k x).trans ((congrArg
      (fun v => T.ofSection D (T.levelLine D W + T.levelLine D V) (Subtype.val v))
      hx).trans he)⟩

lemma basic [CubeLaw] : T.BasicLaws where
  pts_ext := Seeds.pts_ext
  H_zero := h_zero
  mul_mem := mul_mem
  allowed := allowed
  pull_mem := pull_mem
  pull_pts := Seeds.pull_pts
  pull_pull := Seeds.pull_pull
  pull_diagId := pull_diag
  sx_mem i := T.level_le _ _ (sx_one T i).1
  sy_mem i := T.level_le _ _ (sy_one T i).1
  sz_mem i := T.level_le _ _ (sz_one T i).1
  sx_bpf i := sx_bpf T i
  sy_bpf i := sy_bpf T i
  s_equation i := equation T i
  pull_coords := pull_coords
  tensorMul_range := range_eq
  tensorMul_injective := injective

end Conjectures.Bsd.SeedEcTower.Tower.Construction

end

end


/- Adapted from EC/Tower/Build/FullBridge.lean -/

section

namespace Conjectures.Bsd.SeedEcTower.Tower.Construction

open CategoryTheory AG AG.Space

variable {T : Tower} {D : ℕ} {W : HMat ℕ} {I : Finset ℕ} {σ : ℕ → ℕ}
  {Y : Space KB} {f g : Y ⟶ T.X}

private noncomputable def reindex (T : Tower) (I : Finset ℕ) (σ : ℕ → ℕ) : T.X ⟶ T.X :=
  T.E.lin kbI color color (.selectOn I σ)

private lemma axis (T : Tower) {i} (hi : i ∈ I) (σ : ℕ → ℕ) :
    reindex T I σ ≫ T.E.axis KB color i = T.E.axisAt KB (color i) color (σ i) :=
  T.E.lin_axis_selectOn kbI color color σ hi

private lemma reindex_comp
    (h : ∀ i ∈ I, ∀ c, f ≫ T.E.axisAt KB c color i = g ≫ T.E.axisAt KB c color (σ i)) :
    ∀ i ∈ I, (g ≫ reindex T I σ) ≫ T.E.axis KB color i = f ≫ T.E.axis KB color i := by
  intro i hi
  rw [Category.assoc, axis T hi, ← h i hi, Curve.axisAt_self]

private lemma scale_ren (D : ℕ) (W : HMat ℕ) (σ : ℕ → ℕ) :
    D^2 • (W.ren σ) = (D^2 • W).ren σ := by
  simp only [← Nat.cast_smul_eq_nsmul ℝ, HMat.ren_smul]

private lemma line_ren (T : Tower) (D) (hon : W.On I)
    (hc : ∀ i ∈ I, color (σ i) = color i) (hi : Set.InjOn σ I) :
    (T.levelLine D W).pull (reindex T I σ) = T.levelLine D (W.ren σ) := by
  unfold levelLine
  rw [scale_ren]
  exact T.E.pull_width_rename kbI (on_scale hon D) hi hc fun _ h => axis T h σ

private lemma line_comp (D) (hon : W.On I)
    (hc : ∀ i ∈ I, color (σ i) = color i) (hi : Set.InjOn σ I)
    (h : ∀ i ∈ I, ∀ c, f ≫ T.E.axisAt KB c color i = g ≫ T.E.axisAt KB c color (σ i)) :
    (T.levelLine D (W.ren σ)).pull g = (T.levelLine D W).pull f := by
  rw [← line_ren T D hon hc hi, ← Line.pull_comp]
  exact T.E.width_pull_eq kbI color (on_scale hon D) (reindex_comp h)

variable [core : T.CoreBridge] [Seeds T] [T.Levels] [T.BasicLaws]

private lemma sect_ren {a} (hon : W.On I)
    (hc : ∀ i ∈ I, color (σ i) = color i) (hi : Set.InjOn σ I)
    (ha : a ∈ T.level D W) :
    T.ren σ a ∈ T.level D (W.ren σ) ∧
    T.levelSection D (W.ren σ) (T.ren σ a) = (reindex T I σ).comap (T.levelSection D W a) := by
  obtain rfl | h0 := eq_or_ne a 0
  · simp
  have h := Seeds.valid ha h0
  have hr : Valid D (W.ren σ) :=
    ⟨h.1, by rw [scale_ren]; exact h.2.ren_on (on_scale hon D) hc⟩
  rw [T.ren_eq (T.level_le D W ha) hon hc]
  exact pull_plain h hr (.selectOn hc) (line_ren T D hon hc hi) ha

lemma full_bridge [CubeLaw] : Nonempty T.Bridge :=
  ⟨{
    toCoreBridge := core
    levelSection_transition hn ha := (transition hn ha).2
    pull_level hd hw hb e ha := (pull_level hd hw hb e ha).1
    levelSection_pull hd hw hb e ha := (pull_level hd hw hb e ha).2
    sx_level hd i := T.level_mono hd (one_dvd _) _ (sx_one T i).1
    levelSection_sx i := (sx_one T i).2
    sy_level hd i := T.level_mono hd (one_dvd _) _ (sy_one T i).1
    levelSection_sy i := (sy_one T i).2
    sz_level hd i := T.level_mono hd (one_dvd _) _ (sz_one T i).1
    levelSection_sz i := (sz_one T i).2
    levelSection_congr hon e _ := congr_level hon e _ _
    levelLine_ren hon _ := line_comp _ hon
    ren_level hon hc hi ha := (sect_ren hon hc hi ha).1
    levelSection_ren hon hc hi h ha := by
      rw [(sect_ren hon hc hi ha).2, ← comp_comap]
      exact congr_level hon (reindex_comp h) _ _
  }⟩

end Conjectures.Bsd.SeedEcTower.Tower.Construction

end


/- Adapted from EC/Tower/Build/Finish.lean -/

section

namespace Conjectures.Bsd.SeedEcTower.Tower.Construction

theorem existence [CubeLaw] [UnaryCover] [Curve.WidthRank] :
    Tower.Existence := by
  constructor
  intro E
  obtain ⟨T,hE,c,s⟩ := Raw.exists_seeds E
  have hl : T.Levels := levels
  have : T.BasicLaws := basic
  exact ⟨T,hE,laws,hl,full_bridge⟩

end Conjectures.Bsd.SeedEcTower.Tower.Construction

end
