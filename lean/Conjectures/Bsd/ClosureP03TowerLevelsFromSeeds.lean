import Mathlib
import Conjectures.Bsd.ClosureRadcomCubeLaw
import Conjectures.Bsd.ClosureP03CoreLevelMulStandard
import Conjectures.Bsd.ClosureP03CoreLevelRealizeCanon
import Conjectures.Bsd.ClosureP03CoreZeroLevel

set_option maxHeartbeats 1150000 in
theorem Conjectures.Bsd.ClosureP03TowerLevelsFromSeeds : (∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.CoreBridge] [T.X.ProperConnected],
  (∀ (D : ℕ) (W : Conjectures.Bsd.SeedEcTower.HMat ℕ) (a : T.A),
    a ∈ T.level D W → a ≠ 0 → 0 < D ∧
      (D ^ 2 • W).Standard True Conjectures.Bsd.SeedEcTower.color) →
  (∀ (W : Conjectures.Bsd.SeedEcTower.HMat ℕ) (a : T.A),
    a ∈ T.H W ↔ Filter.Eventually
      (fun D : ℕ => a ∈ T.level D W) Conjectures.Bsd.SeedEcTower.divFilter) →
  (∀ (D : ℕ) (W : Conjectures.Bsd.SeedEcTower.HMat ℕ),
    0 < D → (D ^ 2 • W).Standard True Conjectures.Bsd.SeedEcTower.color →
      FiniteDimensional Conjectures.Bsd.SeedEcTower.KB (T.levelLine D W).sects) →
  T.Levels ∧
  (∀ (D n : ℕ) (W : Conjectures.Bsd.SeedEcTower.HMat ℕ) (a : T.A),
    0 < n → a ∈ T.level D W →
    a ∈ T.level (D * n) W ∧
    T.levelSection (D * n) W a =
      T.E.widthPullN Conjectures.Bsd.SeedEcTower.kbI Conjectures.Bsd.SeedEcTower.color
        (D ^ 2 • W) n (T.levelSection D W a)) ∧
  (∀ (W V : Conjectures.Bsd.SeedEcTower.HMat ℕ) (a b : T.A),
    a ∈ T.H W → b ∈ T.H V → a * b ∈ T.H (W + V)) ∧
  T.H (0 : Conjectures.Bsd.SeedEcTower.HMat ℕ) = (1 : Submodule Conjectures.Bsd.SeedEcTower.KB T.A) ∧
  (∀ (W : Conjectures.Bsd.SeedEcTower.HMat ℕ) (a : T.A), a ∈ T.H W → a ≠ 0 → W.Allowed)) := by
  classical
  open CategoryTheory Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.AG Conjectures.Bsd.SeedEcTower.AG.Space in
    intro T inst pc hstd hev hfin
    have : CubeLaw := Conjectures.Bsd.ClosureRadcomCubeLaw
    let pullPic (k : ℕ) : Line T.X →+ T.X.Pic :=
      Line.pic.comp (Line.pullAdd (k • 𝟙 T.X))
    let diff (k : ℕ) : Line T.X →+ T.X.Pic := pullPic (k+1) - (pullPic k + Line.pic)
    have quad (k : ℕ) (W : HMat ℕ) :
        diff k (T.E.width kbI color W) = k • (diff 1 (T.E.width kbI color W)) := by
      let G : AddSubgroup (Line T.X) := (diff k - k • diff 1).ker
      have inG (L : Line T.X) : L ∈ G ↔ diff k L = k • (diff 1 L) := by
        change (diff k - k • diff 1) L = 0 ↔ _
        simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, sub_eq_zero]
      have theta (E : Curve) [E.Smooth KB] (x : T.X ⟶ E.X KB) (hx : x.Additive) :
          (E.theta KB).pull x ∈ G := by
        have comp (j : ℕ) : (j • 𝟙 T.X) ≫ x = j • x := by
          apply Hom.ext
          intro R z
          exact hx.map_nsmul j z
        have e (j : ℕ) : diff j ((E.theta KB).pull x) = (E.poincare (j • x) x).pic := by
          change (((E.theta KB).pull x).pull ((j+1) • 𝟙 T.X)).pic -
            ((((E.theta KB).pull x).pull (j • 𝟙 T.X)).pic + ((E.theta KB).pull x).pic) = _
          rw [← Line.pull_comp, ← Line.pull_comp, comp, comp, succ_nsmul,
            Curve.poincare, map_sub, map_add]
        apply (inG _).mpr
        rw [e, e, one_smul]
        let D : (T.X ⟶ E.X KB) →+ T.X.Pic :=
          .mk' (fun y => (E.poincare y x).pic) (fun y z => E.pic_poincare_add_left y z x)
        exact map_nsmul D k x
      have cross (E : Curve) [E.Smooth KB] (x y : T.X ⟶ E.X KB) (hx : x.Additive)
          (hy : y.Additive) : E.poincare x y ∈ G :=
        G.sub_mem (theta E _ (hx.add hy)) (G.add_mem (theta E x hx) (theta E y hy))
      have fs (f : ℕ → Line T.X) (hf : ∀ i, f i ∈ G) : (∑ᶠ i, f i) ∈ G := by
        rw [finsum_def]
        split
        · exact G.sum_mem (fun i _ => hf i)
        · exact G.zero_mem
      apply (inG _).mp
      unfold Curve.width
      refine fs _ fun i => fs _ fun j => ?_
      have ax (b : ℕ) : (T.E.axis KB color b).Additive := Hom.Additive.proj
      unfold Curve.widthTerm
      split
      · exact G.zsmul_mem (theta _ _ (ax i)) _
      · have hid (a b : Color) : (T.E.colorId KB a b).Additive := by
          unfold Curve.colorId
          split
          · subst b
            exact Hom.Additive.id
          · exact Hom.Additive.zero
        have hi (a : Color) : (T.E.colorI kbI a).Additive := by
          cases a with
          | E => exact Hom.Additive.zero
          | M =>
            change Hom.Additive (@dite (Curve.aux.X KB ⟶ Curve.aux.X KB) kbI.isSome
              (Classical.propDecidable _) (fun h => (kbI.get h).hom) (fun _ => 0))
            rw [dite_eq_left (show kbI.isSome from True.intro)]
            intro R x y
            exact (kbRootI.map (algebraMap KB R)).proj_add x y
        unfold Curve.cross
        have hy := (ax j).comp (hid (color i) (color j))
        exact G.add_mem (G.zsmul_mem (cross _ _ _ (ax i) hy) _)
          (G.zsmul_mem (cross _ _ _ (ax i) (hy.comp (hi (color i)))) _)
    have std (W : HMat ℕ) (hW : W.Standard True color) (n : ℕ) :
        (n • W).Standard True color := by
      induction n with
      | zero =>
        rw [zero_smul]
        exact ⟨HMat.Graded.zero, by intro i j hij; simp⟩
      | succ n ih =>
        rw [succ_nsmul]
        refine ⟨HMat.Graded.add ih.integral hW.integral, ?_⟩
        intro i j hij
        change (2 : ℝ)⁻¹ • ((n • W) i j + W i j) ∈ Color.intCoeff True (color i)
        rw [smul_add]
        exact add_mem (ih.offdiag hij) (hW.offdiag hij)
    have lin (W : HMat ℕ) (hW : W.Standard True color) (n : ℕ) :
        T.E.width kbI color (n • W) = n • T.E.width kbI color W := by
      have e (k : ℕ) : T.levelLine 1 (k • W) = k • T.levelLine 1 W := by
        induction k with
        | zero => rw [zero_smul, zero_smul, T.levelLine_zero]
        | succ k ih =>
          rw [succ_nsmul, T.levelLine_add (by simpa using std W hW k) (by simpa using hW),
            ih, succ_nsmul]
      simpa only [Tower.levelLine, one_pow, one_smul] using e n
    have picScale (D : ℕ) (W : HMat ℕ) (hW : (D^2 • W).Standard True color) (n : ℕ)
        (hn : 0 < n) : pullPic n (T.levelLine D W) = n^2 • (T.levelLine D W).pic := by
      let L := T.levelLine D W
      have one : pullPic 1 L = L.pic := by
        change (L.pull ((1 : ℕ) • 𝟙 T.X)).pic = L.pic
        rw [one_smul, Line.pull_id]
      have two : pullPic 2 L = (4:ℕ) • L.pic := by
        have h := (T.levelLine_strictWidth hW).double
        rw [lin _ hW, map_nsmul] at h
        exact h
      have base : diff 1 L = (2:ℕ) • L.pic := by
        change pullPic 2 L - (pullPic 1 L + L.pic) = _
        rw [one,two]
        abel
      induction n, hn using Nat.le_induction with
      | base =>
        change pullPic 1 L = (1:ℕ)^2 • L.pic
        rw [one_pow,one_smul,one]
      | succ k hk ih =>
        have e : diff k L = k • diff 1 L := quad k _
        rw [base, smul_smul] at e
        change pullPic (k+1) L - (pullPic k L + L.pic) = _ at e
        change pullPic k L = k^2 • L.pic at ih
        change pullPic (k+1) L = (k+1)^2 • L.pic
        rw [sub_eq_iff_eq_add.mp e, ih, show (k+1)^2 = k*2 + (k^2+1) by ring]
        rw [add_smul, add_smul, one_smul]
    have trans (D n : ℕ) (W : HMat ℕ) (a : T.A) (hn : 0 < n) (ha : a ∈ T.level D W) :
        a ∈ T.level (D*n) W ∧ T.levelSection (D*n) W a =
          T.E.widthPullN kbI color (D^2 • W) n (T.levelSection D W a) := by
      by_cases az : a = 0
      · subst a
        simp only [Submodule.zero_mem, map_zero, and_self]
      obtain ⟨hd,hw⟩ := hstd D W a ha az
      let L := T.levelLine D W
      let M := T.levelLine (D*n) W
      let f := n • 𝟙 T.X
      have eq : (D*n)^2 • W = n^2 • (D^2 • W) := by rw [mul_pow,mul_comm, mul_smul]
      have hs : ((D*n)^2 • W).Standard True color := eq.symm ▸ std _ hw (n^2)
      have hM := T.levelLine_strictWidth hs
      have hL := T.levelLine_strictWidth hw
      have pp : (L.pull f).pic = M.pic := by
        unfold M Tower.levelLine
        rw [eq,lin _ hw, map_nsmul]
        exact picScale D W hw n hn
      have rigid : (L.pull f).pull (0 : pt KB ⟶ T.X) = 0 := by
        have zz : (0 : pt KB ⟶ T.X) ≫ f = 0 := by
          apply Hom.ext
          intro R z
          exact smul_zero n
        rw [← Line.pull_comp,zz]
        exact hL.rigidified
      have strict : T.Strict (L.pull f) := by
        refine ⟨(D*n)^2 • W, hM.integral, rigid, ?_⟩
        rw [Line.pic_pull,pp,← Line.pic_pull]
        exact hM.double
      have ready : (M - L.pull f).Ready 0 :=
        Line.ready_sub.mpr ⟨rigid.trans hM.rigidified.symm,pp⟩
      have ss := T.levelSection_mem D W a
      have htr := T.ofSection_transition hd hn (show T.Strict L from ⟨_,hL⟩) ss
      have h := Conjectures.Bsd.ClosureP03CoreLevelRealizeCanon T (D*n) W (L.pull f)
        (f.comap (T.levelSection D W a)) a (Nat.mul_pos hd hn) hs strict ready
        (L.comap_mem f ss) (htr.trans (Tower.CoreBridge.ofSection_levelSection ha))
      refine ⟨h.1, ?_⟩
      rw [h.2]
      unfold Tower.levelLine
      rw [eq]
      rfl
    have mul (D : ℕ) (W V : HMat ℕ) (a b : T.A) (ha : a ∈ T.level D W)
        (hb : b ∈ T.level D V) : a * b ∈ T.level D (W+V) := by
      by_cases ea : a = 0
      · simp [ea]
      by_cases eb : b = 0
      · simp [eb]
      obtain ⟨hd, hw⟩ := hstd _ _ _ ha ea
      exact Conjectures.Bsd.ClosureP03CoreLevelMulStandard T D W V a b hd hw
        (hstd _ _ _ hb eb).2 ha hb
    have zero (D : ℕ) (hd : 0 < D) : T.level D 0 = 1 :=
      Conjectures.Bsd.ClosureP03CoreZeroLevel T D hd
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,trans,?_,?_,?_⟩
    · intro D W a ha
      by_cases az : a = 0
      · rw [az]
        exact Submodule.zero_mem _
      obtain ⟨hd,hw⟩ := hstd D W a ha az
      rw [← Tower.CoreBridge.ofSection_levelSection ha]
      exact T.ofSection_mem hd (T.levelLine_strictWidth hw) _
    · intro W a ha
      exact (hev W a).mp ha
    · intro D W
      by_cases hz : T.level D W = ⊥
      · rw [hz]
        infer_instance
      obtain ⟨a,ha,az⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
      obtain ⟨hd,hw⟩ := hstd D W a ha az
      have := hfin D W hd hw
      let f : T.level D W →ₗ[KB] (T.levelLine D W).sects :=
        { toFun := fun x => ⟨T.levelSection D W x.val, T.levelSection_mem D W x.val⟩
          map_add' := fun x y => Subtype.ext (map_add (T.levelSection D W) x.val y.val)
          map_smul' := fun r x => Subtype.ext (map_smul (T.levelSection D W) r x.val) }
      apply FiniteDimensional.of_injective f
      intro x y h
      have e : T.levelSection D W x = T.levelSection D W y := congrArg Subtype.val h
      apply Subtype.ext
      rw [← Tower.CoreBridge.ofSection_levelSection x.property,e,
        Tower.CoreBridge.ofSection_levelSection y.property]
    · exact fun {_ _ _ _ _} => mul _ _ _ _ _
    · exact fun {D} hd => zero D hd
    · intro D D' hd h W a ha
      obtain ⟨n,rfl⟩ := h
      exact (trans D n W a (Nat.pos_of_mul_pos_left hd) ha).1
    · exact fun {_ _ _} => hstd _ _ _
    · intro W V a b ha hb
      apply (hev _ _).mpr
      exact (((hev W a).mp ha).and ((hev V b).mp hb)).mono (fun D h => mul D W V a b h.1 h.2)
    · ext a
      rw [hev]
      constructor
      · intro h
        obtain ⟨D,hd,ha⟩ := (divFilter.eventually_pos.and h).exists
        rwa [zero D hd] at ha
      · intro ha
        exact divFilter.eventually_pos.mono (fun D hd => by rwa [zero D hd])
    · intro W a ha az
      obtain ⟨D,hd,h⟩ := (divFilter.eventually_pos.and ((hev W a).mp ha)).exists
      have hw := HMat.Graded.coeff (hstd D W a h az).2.integral
      have y := HMat.Graded.rat_smul hw ((D^2 : ℕ) : ℚ)⁻¹
      rw [← Nat.cast_smul_eq_nsmul ℚ (D^2),inv_smul_smul₀ (by positivity)] at y
      exact y
