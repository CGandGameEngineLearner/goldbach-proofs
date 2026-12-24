import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.RankInputs

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/Tower/Build/Pencil.lean -/

section

namespace Conjectures.Bsd.SeedEcTower.Tower.Construction

open Filter Module

variable {T : Tower} {W V : HMat ℕ} {D : ℕ} {s t a b : T.A}

private lemma rat_twice_sq (q : ℚ) (hq : 0 < q) :
    ∃ (n : ℕ) (d : ℚ), q = 2 * n * d^2 := by
  obtain ⟨u,v,hv,rfl⟩ : ∃ u v : ℕ, 0 < v ∧ q = u / (v : ℚ) :=
    ⟨q.num.toNat, q.den, q.den_pos, by rw [← Int.cast_natCast, Int.toNat_of_nonneg
      (Rat.num_pos.mpr hq).le, Rat.num_div_den]⟩
  refine ⟨2*u*v, (2*v : ℚ)⁻¹, ?_⟩
  push_cast
  field_simp

lemma exists_pencil [T.BasicLaws] (h : W.Step) : ∃ s t, T.Pencil W s t := by
  obtain ⟨c,row,q,hrow,hq,rfl⟩ := h
  obtain ⟨n,d,rfl⟩ := rat_twice_sq q hq
  let i := c.axis 0
  have hr : row.Ray (color i) := by simpa [i] using hrow
  let P := (QMat.unitRow i).adj * (d • row)
  have hP : P.Allowed := (QMat.Graded.unitRow i).adj.mul (hr.rat_smul d)
  have e : (2 * n * d^2 : ℚ) • row.sq = (n • (2:ℕ) • HMat.diagId {i}).pull P := by
    have hu : QMat.unitRow i * P = d • row := by
      simp [P, ← QMat.mul_assoc]
    rw [← QMat.sq_unitRow, ← Nat.cast_smul_eq_nsmul ℝ n,
      ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul, HMat.smul_pull, ← QMat.sq_mul, hu,
      ← Rat.cast_smul_eq_qsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ d, QMat.sq_smul, smul_smul]
    rw [mul_comm (n:ℝ)]
    push_cast; rfl
  rw [e]
  exact ⟨_,_,((T.sx_pencil i).pow n).pull hP⟩

variable [T.CoreBridge]

private lemma ofLevel_mul_sub (hD : 0 < D)
    (hW : (D^2 • W).Standard True color) (hR : (D^2 • (V-W)).Standard True color)
    (hs : s ∈ T.level D W) {x} (hx : x ∈ (T.levelLine D (V-W)).sects) :
    T.ofLevel D V (T.levelSection D W s * x) = s * T.ofLevel D (V-W) x := by
  simpa only [add_sub_cancel, T.ofLevel_levelSection hs] using
    T.ofLevel_mul hD hW hR (T.levelSection_mem D W s) hx

variable [T.Levels] [T.BasicLaws]

private lemma kernel_level (hs : s ∈ T.level D W) (ht : t ∈ T.level D W) (h : T.Bpf s t)
    (ha : a ∈ T.level D V) (hb : b ∈ T.level D V) (he : s*b = t*a) :
    ∃ u ∈ T.level D (V-W), a = s*u ∧ b = t*u := by
  by_cases hz : a = 0 ∧ b = 0
  · exact ⟨0,zero_mem _, by simp [hz.1,hz.2]⟩
  have nz : a ≠ 0 ∨ b ≠ 0 := not_and_or.mp hz
  obtain ⟨hD,hV⟩ := nz.elim (T.level_standard ha) (T.level_standard hb)
  obtain ⟨-,hW⟩ := h.ne.elim (T.level_standard hs) (T.level_standard ht)
  have hR : (D^2 • (V-W)).Standard True color := by rw [smul_sub]; exact hV.sub hW
  have hm (z : T.A) : T.levelSection D V z ∈ (T.levelLine D W + T.levelLine D (V-W)).sects := by
    rw [T.levelLine_sub hV hW, add_sub_cancel]
    exact T.levelSection_mem ..
  obtain ⟨x,hx,ea,eb⟩ := ((T.levelSection_bpf hs ht).mpr h).kernel
    (T.levelSection_mem ..) (T.levelSection_mem ..) (hm a) (hm b)
    (by rw [← T.levelSection_mul ht ha, ← T.levelSection_mul hs hb, he])
  refine ⟨_,T.ofLevel_mem hD hR x,?_,?_⟩
  · rw [← ofLevel_mul_sub hD hW hR hs hx, ← ea, T.ofLevel_levelSection ha]
  · rw [← ofLevel_mul_sub hD hW hR ht hx, ← eb, T.ofLevel_levelSection hb]

lemma pencil_kernel (h : T.Pencil W s t) (ha : a ∈ T.H V) (hb : b ∈ T.H V)
    (he : s*b = t*a) : ∃ u ∈ T.H (V-W), a = s*u ∧ b = t*u := by
  obtain ⟨D,⟨⟨hs,ht⟩,ha'⟩,hb'⟩ := ((((T.eventually_level h.left).and
    (T.eventually_level h.right)).and (T.eventually_level ha)).and (T.eventually_level hb)).exists
  obtain ⟨x,hx,e⟩ := kernel_level hs ht h.bpf ha' hb' he
  exact ⟨x,T.level_le D _ hx,e⟩

omit [T.BasicLaws] in

private lemma finite_levelLine (hD : 0 < D) (hW : (D^2 • W).Standard True color) :
    Module.Finite KB (T.levelLine D W).sects := by
  have := T.finite_level D W
  exact Module.Finite.equiv (T.levelEquiv hD hW)

private lemma lift_level (hs : s ∈ T.level D W) (ht : t ∈ T.level D W) (h : T.Bpf s t)
    (ha : a ∈ T.level D V)
    (hfin : finrank KB (T.level D V) + finrank KB (T.level D (V-W-W)) =
      2 * finrank KB (T.level D (V-W))) :
    ∃ u ∈ T.level D (V-W), ∃ v ∈ T.level D (V-W), a = s*u + t*v := by
  obtain rfl | ha0 := eq_or_ne a 0
  · exact ⟨0,zero_mem _,0,zero_mem _,by simp⟩
  obtain ⟨hD,hV⟩ := T.level_standard ha ha0
  obtain ⟨-,hW⟩ := h.ne.elim (T.level_standard hs) (T.level_standard ht)
  have hR : (D^2 • (V-W)).Standard True color := by rw [smul_sub]; exact hV.sub hW
  have hS : (D^2 • (V-W-W)).Standard True color := by rw [smul_sub]; exact hR.sub hW
  have eR := T.levelLine_sub hV hW
  have eS := T.levelLine_sub hR hW
  rw [eR] at eS
  have := finite_levelLine (T := T) hD hV
  have := eR ▸ finite_levelLine (T := T) hD hR
  have := eS ▸ finite_levelLine (T := T) hD hS
  rw [(T.levelEquiv hD hV).finrank_eq, (T.levelEquiv hD hS).finrank_eq,
    (T.levelEquiv hD hR).finrank_eq, eS, eR, two_mul] at hfin
  obtain ⟨x,hx,y,hy,ea⟩ := ((T.levelSection_bpf hs ht).mpr h).split_dim
    (T.levelSection_mem ..) (T.levelSection_mem ..) hfin (T.levelSection_mem D V a)
  rw [← eR] at hx hy
  refine ⟨_,T.ofLevel_mem hD hR x,_,T.ofLevel_mem hD hR y,?_⟩
  rw [← ofLevel_mul_sub hD hW hR hs hx, ← ofLevel_mul_sub hD hW hR ht hy,
    ← map_add, ← ea, T.ofLevel_levelSection ha]

lemma pencil_lift_dim (h : T.Pencil W s t) (ha : a ∈ T.H V)
    (hfin : ∀ᶠ D in divFilter,
      finrank KB (T.level D V) + finrank KB (T.level D (V-W-W)) =
      2 * finrank KB (T.level D (V-W))) :
    ∃ u ∈ T.H (V-W), ∃ v ∈ T.H (V-W), a = s*u + t*v := by
  obtain ⟨D,⟨⟨hs,ht⟩,ha'⟩,hfin'⟩ := ((((T.eventually_level h.left).and
    (T.eventually_level h.right)).and (T.eventually_level ha)).and hfin).exists
  obtain ⟨x,hx,y,hy,e⟩ := lift_level hs ht h.bpf ha' hfin'
  exact ⟨x,T.level_le D _ hx,y,T.level_le D _ hy,e⟩

end Conjectures.Bsd.SeedEcTower.Tower.Construction

end


/- Adapted from EC/Tower/Build/Unary.lean -/

section

namespace Conjectures.Bsd.SeedEcTower.Tower.Construction

open Filter Module HMat

variable {T : Tower} {i : ℕ} {q : ℚ} {s t a : T.A}

section Opposite

variable [T.BasicLaws] {W : HMat ℕ}

private lemma unit_aux (hs : s ∈ T.H (-W)) (ht : t ∈ T.H W)
    (hn : ¬IsUnit s) : t*s = 0 := by
  have := T.mul_mem ht hs
  rw [add_neg_cancel, T.mem_H_zero] at this
  obtain ⟨x,hx⟩ := this
  obtain rfl | h := eq_or_ne x 0
  · rw [← hx, map_zero]
  · have hu := (isUnit_iff_ne_zero.mpr h).map (algebraMap KB T.A)
    rw [hx] at hu
    exact (hn (isUnit_of_mul_isUnit_right hu)).elim

private lemma unit (h : W.Step) (ha : a ∈ T.H (-W)) (hne : a ≠ 0) :
    IsUnit a := by
  by_contra hn
  obtain ⟨s,t,hp⟩ := exists_pencil (T := T) h
  exact hne (hp.bpf.cancel (by rw [mul_zero]; exact unit_aux ha hp.left hn)
    (by rw [mul_zero]; exact unit_aux ha hp.right hn))

private lemma rank_le [T.Levels] (h : W.Step) (ha : a ∈ T.H (-W)) (hne : a ≠ 0) (D : ℕ) :
    finrank KB (T.level D W) ≤ 1 := by
  obtain ⟨p,hp⟩ := T.pts_nonempty
  let f := p.toLinearMap.comp (T.level D W).subtype
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    change p x = 0 at hx
    have := T.mul_mem ha (T.level_le D W x.property)
    rw [neg_add_cancel, T.mem_H_zero] at this
    obtain ⟨c,hc⟩ := this
    have : c = 0 := by simpa [hx] using congrArg p hc
    apply Subtype.ext
    change x.val = 0
    apply (unit h ha hne).mul_right_inj.mp
    rw [← hc, this, map_zero, mul_zero]
  simpa using LinearMap.finrank_le_finrank_of_injective hf

end Opposite

variable [Curve.WidthRank] [T.CoreBridge]

private lemma rank (T : Tower) [T.CoreBridge] (i : ℕ) (hq : 0 < q) :
    ∀ᶠ D in divFilter, (finrank KB (T.level D (q • diagId {i})) : ℝ) = D^2 * (q : ℝ) := by
  have h : (q • diagId {i}).Allowed := (Graded.diagId _).rat_smul _
  filter_upwards [divFilter.eventually_pos,h.eventually_doubled_sq] with D hD hd
  rw [(T.levelEquiv hD hd.standard).finrank_eq, levelLine,
    Curve.WidthRank.finrank T.E kbI (s := {i}) hd.standard]
  all_goals
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Rat.cast_smul_eq_qsmul ℝ, smul_smul, Nat.cast_pow]
  · rw [smul_restr, restr_diagId, det_smul, abs_of_pos (by positivity)]
    simp
  · exact (on_diagId _).smul _
  · exact (posDefOn_diagId _).smul (by positivity)

variable [T.BasicLaws] [T.Levels]

lemma nonneg_unary (ha : a ∈ T.H (q • diagId {i})) (hne : a ≠ 0) :
    0 ≤ q := by
  by_contra! hq
  have h : 0 < -q := neg_pos.mpr hq
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / ((-q : ℚ) : ℝ))
  have ev : ∀ᶠ D in divFilter, n ≤ D := (eventually_ge_atTop n).filter_mono divFilter.le_atTop
  obtain ⟨D,hD,he⟩ := (ev.and (rank T i h)).exists
  have gt : 1 < (D : ℝ)^2 * ((-q : ℚ) : ℝ) := by
    rw [← div_lt_iff₀ (by exact_mod_cast h : 0 < ((-q : ℚ) : ℝ))]
    exact hn.trans_le (by exact_mod_cast hD.trans (Nat.le_self_pow (by decide) D))
  rw [← he] at gt
  apply gt.not_ge
  exact_mod_cast rank_le ((Step.axis i).rat_smul h.le)
    (by rw [neg_smul, neg_neg]; exact ha) hne D

lemma pencil_lift_unary {v : ℚ} (h : T.Pencil (q • diagId {i}) s t) (hq : 0 ≤ q)
    (ha : a ∈ T.H (v • diagId {i})) (hv : 2*q < v) :
    ∃ u ∈ T.H (v • diagId {i} - q • diagId {i}),
      ∃ w ∈ T.H (v • diagId {i} - q • diagId {i}), a = s*u + t*w := by
  refine pencil_lift_dim h ha ?_
  filter_upwards [rank T i (show 0 < v by linarith), rank T i (show 0 < v-q by linarith),
    rank T i (show 0 < v-q-q by linarith)] with D h₀ h₁ h₂
  rw [← sub_smul, ← sub_smul]
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_add, Nat.cast_mul, h₀, h₁, h₂]
  push_cast; ring

end Conjectures.Bsd.SeedEcTower.Tower.Construction

end


/- Adapted from EC/Tower/Build/Laws.lean -/

section

namespace Conjectures.Bsd.SeedEcTower.Tower.Construction

open HMat

variable {T : Tower} {W V : HMat ℕ} {I : Finset ℕ} {s t a : T.A} {P Q : QMat ℕ ℕ}

private lemma diag_split (hd : W.Diagonal) (hW : W.Allowed) (i : ℕ) :
    ∃ (q : ℚ) (B : HMat ℕ) (J : Finset ℕ), (q : ℝ) = W.diagonal i ∧
      B.Width J ∧ Disjoint {i} J ∧ W = q • diagId {i} + B := by
  choose q hq using hW.rat_diagonal
  obtain ⟨I,hI⟩ := W.exists_on
  let f (j : ℕ) := q j • diagId {j}
  let J := (insert i I).erase i
  refine ⟨q i, ∑ j ∈ J, f j, J,hq i,.sum (fun j hj =>
    ((Width.diagId _).rat_smul _).mono (Finset.singleton_subset_iff.mpr hj)), by simp [J], ?_⟩
  rw [show q i • diagId {i} = f i from rfl, Finset.add_sum_erase _ _ (Finset.mem_insert_self ..)]
  simp only [f, ← Rat.cast_smul_eq_qsmul ℝ,hq]
  exact hd.eq_sum (hI.mono (Finset.subset_insert ..))

private lemma diag_support (hd : W.Diagonal) :
    ∃ I, W.On I ∧ ∀ i ∈ I, W i i ≠ 0 := by
  classical
  obtain ⟨I,hI⟩ := W.exists_on
  refine ⟨I.filter (fun i => W i i ≠ 0),⟨?_,?_⟩,fun _ hi => (Finset.mem_filter.mp hi).2⟩
  all_goals
    intro i j nz
    have : i = j := by_contra fun h => nz (hd h)
    subst j
    exact Finset.mem_filter.mpr ⟨hI.1 nz,nz⟩

variable [T.BasicLaws]

private lemma back (hP : P.Allowed) (hQ : Q.Allowed) (e : P*Q = QMat.diagId I)
    (hI : W.On I) (hs : s ∈ T.H W) :
    T.pull Q (T.pull P s) = s := by
  rw [T.pull_pull hQ hP, e, T.pull_diagId hI hs]

private lemma pull_congr_diag (hd : W.Diagonal)
    (hP : P.Allowed) (hQ : Q.Allowed) (hs : s ∈ T.H W)
    (e : W.mat * P = W.mat * Q) : T.pull P s = T.pull Q s := by
  obtain ⟨I,hI,hn⟩ := diag_support hd
  have he : QMat.diagId I * P = QMat.diagId I * Q := by
    apply QMat.ext
    intro i j
    rw [QMat.diagId_mul_apply, QMat.diagId_mul_apply]
    split
    · next hi =>
      apply mul_left_cancel₀ (hn i hi)
      rw [← hd.mul_apply, ← hd.mul_apply, e]
    · rfl
  rw [← T.pull_diagId hI hs, T.pull_pull hP (.diagId I), T.pull_pull hQ (.diagId I), he]

private lemma pull_congr
    (hP : P.Allowed) (hQ : Q.Allowed) (hs : s ∈ T.H W)
    (e : W.mat * P = W.mat * Q) : T.pull P s = T.pull Q s := by
  obtain rfl | hne := eq_or_ne s 0
  · simp
  obtain ⟨I,hI⟩ := W.exists_on
  obtain ⟨F,hF,d⟩ := (T.allowed hs hne).exists_diag I
  obtain ⟨G,hG,hFG,-⟩ := hF.symm
  rw [← back hF.graded hG.graded hFG hI hs, T.pull_pull hP hG.graded, T.pull_pull hQ hG.graded]
  apply pull_congr_diag d (hG.graded.mul hP) (hG.graded.mul hQ) (T.pull_mem hF.graded hs)
  have he : (W.pull F).mat * G = F.adj * W.mat := by
    rw [mat_pull, QMat.mul_assoc, hFG, QMat.mul_assoc, hI.2.mul_diagId]
  rw [← QMat.mul_assoc _ G P, ← QMat.mul_assoc _ G Q, he, QMat.mul_assoc,
    QMat.mul_assoc, e]

variable [Curve.WidthRank] [T.CoreBridge] [T.Levels]

private lemma nonneg_diag (hd : W.Diagonal) (ha : a ∈ T.H W) (hne : a ≠ 0) :
    0 ≤ W := by
  have h (i : ℕ) : 0 ≤ W.diagonal i := by
    obtain ⟨q,B,J,hq,hB,hJ,e⟩ := diag_split hd (T.allowed ha hne) i
    rw [e] at ha
    rw [← hq]
    by_contra hn
    apply hne
    refine T.kunneth_induction (motive := fun z _ => z = 0) ((Width.diagId _).rat_smul _) hB hJ ha ?_ ?_
    · intro x y hx _
      obtain rfl | hx0 := eq_or_ne x 0
      · exact zero_mul _
      · exact (hn (by exact_mod_cast nonneg_unary hx hx0)).elim
    · intro x y _ _ hx hy
      rw [hx,hy,add_zero]
  obtain ⟨I,hI⟩ := W.exists_on
  rw [hd.eq_sum hI]
  exact Finset.sum_nonneg fun i _ => smul_nonneg (h i) (diagId_nonneg _)

private lemma nonneg (ha : a ∈ T.H W) (hne : a ≠ 0) : 0 ≤ W := by
  obtain ⟨I,hI⟩ := W.exists_on
  obtain ⟨F,hF,d⟩ := (T.allowed ha hne).exists_diag I
  obtain ⟨G,hG,hFG,-⟩ := hF.symm
  have hn : T.pull F a ≠ 0 := by
    intro hz; apply hne
    rw [← back hF.graded hG.graded hFG hI ha, hz, map_zero]
  have := pull_nonneg (nonneg_diag d (T.pull_mem hF.graded ha) hn) G
  rwa [← pull_mul, hFG, hI.pull_diagId] at this

private lemma lift_diag {r : ℝ}
    (h : T.Pencil W s t) (i : ℕ) (q : ℚ) (hq : 0 < q) (e : W = q • diagId {i})
    (hd : V.Diagonal) (hV : V.Allowed) (ha : a ∈ T.H V)
    (hr : 2 < r) (hle : r • W ≤ V) :
    ∃ x ∈ T.H (V-W), ∃ y ∈ T.H (V-W), a = s*x + t*y := by
  subst W
  obtain ⟨v,B,J,hv,hB,hJ,e⟩ := diag_split hd hV i
  have hvq : 2*q < v := by
    have := diagonal_mono hle i
    rw [← Rat.cast_smul_eq_qsmul ℝ, smul_smul, diagonal_smul, diagonal_diagId,
      ite_eq_left (Finset.mem_singleton_self i), mul_one, ← hv] at this
    exact_mod_cast (mul_lt_mul_of_pos_right hr (by positivity)).trans_le this
  subst V
  rw [add_sub_right_comm]
  refine T.kunneth_induction (motive := fun z _ =>
    ∃ x ∈ T.H (v • diagId {i} - q • diagId {i} + B),
      ∃ y ∈ T.H (v • diagId {i} - q • diagId {i} + B), z = s*x + t*y) ((Width.diagId _).rat_smul _) hB hJ ha ?_ ?_
  · intro u b hu hb
    obtain ⟨x,hx,y,hy,rfl⟩ := pencil_lift_unary h hq.le hu hvq
    exact ⟨_,T.mul_mem hx hb,_,T.mul_mem hy hb,by ring⟩
  · rintro a₁ a₂ _ _ ⟨x,hx,y,hy,rfl⟩ ⟨u,hu,v,hv,rfl⟩
    exact ⟨_,add_mem hx hu,_,add_mem hy hv,by ring⟩

private lemma pencil_lift (h : T.Pencil W s t) (hw : W.Step) (ha : a ∈ T.H V)
    (hr : ∃ r : ℝ, 2 < r ∧ r • W ≤ V) :
    ∃ x ∈ T.H (V-W), ∃ y ∈ T.H (V-W), a = s*x + t*y := by
  obtain rfl | hW := eq_or_ne W 0
  · exact pencil_lift_dim h ha (Filter.Eventually.of_forall (by
      intro D; rw [sub_zero, sub_zero, two_mul]))
  obtain rfl | ha0 := eq_or_ne a 0
  · exact ⟨0,zero_mem _,0,zero_mem _,by simp⟩
  obtain ⟨r,hr,hle⟩ := hr
  have hV := T.allowed ha ha0
  obtain ⟨I,hI⟩ := W.exists_on
  obtain ⟨J,hJ⟩ := V.exists_on
  have hIW : W.On (I ∪ J) := hI.mono Finset.subset_union_left
  have hIV : V.On (I ∪ J) := hJ.mono Finset.subset_union_right
  obtain ⟨F,hF,d,i,-,q,hq,e⟩ := hV.exists_diag_step (nonneg ha ha0) hw hIW hW
  obtain ⟨G,hG,hFG,-⟩ := hF.symm
  obtain ⟨x,hx,y,hy,he⟩ := lift_diag (h.pull hF.graded) i q hq e d
    (hV.pull hF.graded) (T.pull_mem hF.graded ha) hr
    (by rw [← smul_pull]; exact pull_mono F hle)
  have hx' := T.pull_mem hG.graded hx
  have hy' := T.pull_mem hG.graded hy
  rw [← sub_pull, ← pull_mul, hFG, (hIV.sub hIW).pull_diagId] at hx' hy'
  refine ⟨_,hx',_,hy',?_⟩
  rw [← back hF.graded hG.graded hFG hIV ha, he, map_add, map_mul, map_mul,
    back hF.graded hG.graded hFG hIW h.left, back hF.graded hG.graded hFG hIW h.right]

theorem laws : T.Laws where
  nonneg := nonneg
  pull_congr := pull_congr
  exists_pencil := exists_pencil
  pencil_kernel := pencil_kernel
  pencil_lift := pencil_lift

end Conjectures.Bsd.SeedEcTower.Tower.Construction

end
