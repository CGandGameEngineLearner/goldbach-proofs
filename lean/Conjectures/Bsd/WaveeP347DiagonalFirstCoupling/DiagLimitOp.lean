import Mathlib
import Conjectures.Bsd.WaveeP347DiagonalFirstCoupling.DiagFreeze

noncomputable section

namespace Conjectures.Bsd.DiagFirst

open Filter
open scoped Quaternion Classical Topology BigOperators
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC04 (Wall WallDom WallRep TensorWalls qRat RatReal)
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC06.Diagonal
open Conjectures.Bsd.RadcomMegaC07C08
open Conjectures.Bsd.LowerWaveEV1

/-! ## 1. Continuity of `HMat.detP` under entrywise convergence -/

section DetPContinuity

variable {p : Finset ℕ}

private lemma qre_sum {α : Type*} (s : Finset α) (f : α → ℍ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma cont_finset_sum {α X : Type*} [TopologicalSpace X] (s : Finset α)
    (f : α → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tend_finset_sum {α : Type*} (s : Finset α) (f : α → ℕ → ℝ) (L : α → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (L i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, L i)) := by
  induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma qmat_tr_col_prod (A : QMat p p) (x y : QCol p) :
    (x.adj * A * y).tr = ∑ i : p, ∑ j : p, (star (x i ()) * A i j * y j ()).re := by
  have h1 : x.adj * A * y = QMat.scalar (∑ i : p, ∑ j : p, star (x i ()) * A i j * y j ()) := by
    apply QMat.ext
    rintro ⟨⟩ ⟨⟩
    change (x.adj * A * y) () () = _
    rw [QMat.mul_apply_fintype]
    have hstep (j : p) : (x.adj * A) () j * y j () = ∑ i : p, star (x i ()) * A i j * y j () := by
      rw [QMat.mul_apply_fintype, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [QMat.adj_apply]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    rfl
  rw [h1, QMat.tr_scalar, qre_sum]
  refine Finset.sum_congr rfl fun i _ => qre_sum _ _

private lemma hmat_quad_sum (A : HMat p) (x : QCol p) :
    A.quad x = ∑ i : p, ∑ j : p, (star (x i ()) * A i j * x j ()).re :=
  qmat_tr_col_prod A.mat x x

private lemma hmat_quad_add_smul (A : HMat p) (x y : QCol p) (t : ℝ) :
    A.quad (x + t • y) = A.quad x + 2 * t * (x.adj * A.mat * y).tr + t ^ 2 * A.quad y := by
  unfold HMat.quad
  have h1 : (x + t • y).adj * A.mat * (x + t • y) =
      x.adj * A.mat * x + t • (x.adj * A.mat * y + y.adj * A.mat * x) +
      (t ^ 2) • (y.adj * A.mat * y) := by
    rw [QMat.adj_add, QMat.adj_smul, QMat.add_mul, QMat.mul_add, QMat.add_mul, QMat.add_mul,
      QMat.smul_mul, QMat.smul_mul, QMat.smul_mul, QMat.mul_smul, QMat.mul_smul,
      smul_add, smul_smul, sq]
    abel
  have htr_sym : (y.adj * A.mat * x).tr = (x.adj * A.mat * y).tr := by
    have hadj : (x.adj * A.mat * y).adj = y.adj * A.mat * x := by
      rw [QMat.adj_mul, QMat.adj_mul, QMat.adj_adj, A.adj_mat, QMat.mul_assoc]
    rw [← hadj, QMat.tr_adj]
  rw [h1, QMat.tr_add, QMat.tr_add, QMat.tr_smul, QMat.tr_smul, QMat.tr_add, htr_sym]
  ring

private lemma col_sq_tr_eq_zero_iff (v : QCol p) :
    (v.adj * v).tr = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h1 : (v.adj * v).tr = ∑ i : p, (star (v i ()) * v i ()).re := by
      have h2 : v.adj * v = QMat.scalar (∑ i : p, star (v i ()) * v i ()) := by
        apply QMat.ext; rintro ⟨⟩ ⟨⟩
        change (v.adj * v) () () = _
        rw [QMat.mul_apply_fintype]
        refine Finset.sum_congr rfl fun i _ => by rw [QMat.adj_apply]
      rw [h2, QMat.tr_scalar, qre_sum]
    have h2 : ∑ i : p, ((v i ()).re ^ 2 + (v i ()).imI ^ 2 +
        (v i ()).imJ ^ 2 + (v i ()).imK ^ 2) = ∑ i : p, (star (v i ()) * v i ()).re :=
      Finset.sum_congr rfl fun i _ => by simp [sq]
    have hsum : ∑ i : p, ((v i ()).re ^ 2 + (v i ()).imI ^ 2 +
        (v i ()).imJ ^ 2 + (v i ()).imK ^ 2) = 0 := h2.trans (h1.symm.trans h)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).mp hsum
    apply QMat.ext
    intro i u; cases u
    have hi := hall i (Finset.mem_univ i)
    have s1 := sq_nonneg (v i ()).re
    have s2 := sq_nonneg (v i ()).imI
    have s3 := sq_nonneg (v i ()).imJ
    have s4 := sq_nonneg (v i ()).imK
    change v i () = 0
    ext
    · exact sq_eq_zero_iff.mp (by linarith)
    · exact sq_eq_zero_iff.mp (by linarith)
    · exact sq_eq_zero_iff.mp (by linarith)
    · exact sq_eq_zero_iff.mp (by linarith)
  · rintro rfl
    rw [QMat.mul_zero, QMat.tr_zero]

private lemma hmat_det_eq_zero_of_psd_not_posDef {L : HMat p}
    (hpsd : ∀ x : QCol p, 0 ≤ L.quad x) (hnot : ¬ L.PosDef) : L.det = 0 := by
  have hex : ∃ x : QCol p, x ≠ 0 ∧ L.quad x = 0 := by
    by_contra hall
    push Not at hall
    apply hnot
    intro x hx
    exact lt_of_le_of_ne (hpsd x) (Ne.symm (hall x hx))
  obtain ⟨x, hxne, hqx⟩ := hex
  have htr0 : ∀ y : QCol p, (x.adj * L.mat * y).tr = 0 := by
    intro y
    set b : ℝ := (x.adj * L.mat * y).tr
    set c : ℝ := L.quad y
    by_contra hb
    have hnn (t : ℝ) : 0 ≤ 2 * t * b + t ^ 2 * c := by
      have := hpsd (x + t • y)
      rwa [hmat_quad_add_smul, hqx, zero_add] at this
    have hc : 0 ≤ c := hpsd y
    have hbad := hnn (-b / (c + 1))
    have hden : 0 < c + 1 := by linarith
    have hmul : 0 ≤ (c + 1) ^ 2 * (2 * (-b / (c + 1)) * b + (-b / (c + 1)) ^ 2 * c) :=
      mul_nonneg (sq_nonneg _) hbad
    have hsimp : (c + 1) ^ 2 * (2 * (-b / (c + 1)) * b + (-b / (c + 1)) ^ 2 * c) =
        -(b ^ 2 * (c + 2)) := by
      field_simp
      ring
    rw [hsimp] at hmul
    have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
    have hc2 : 0 < c + 2 := by linarith
    nlinarith
  have hLx : L.mat * x = 0 := by
    apply (col_sq_tr_eq_zero_iff (L.mat * x)).mp
    have heq : (L.mat * x).adj * (L.mat * x) = x.adj * L.mat * (L.mat * x) := by
      rw [QMat.adj_mul, L.adj_mat, QMat.mul_assoc]
    rw [heq]
    exact htr0 (L.mat * x)
  have hdet0 : LinearMap.det (QMat.colMap L.mat) = 0 := by
    by_contra hne
    have hu : IsUnit (LinearMap.det (QMat.colMap L.mat)) := isUnit_iff_ne_zero.mpr hne
    have hbij : Function.Bijective (QMat.colMap L.mat) :=
      (Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr hu)
    have hx0 : x = 0 := hbij.1 (by
      change L.mat * x = L.mat * (0 : QCol p)
      rw [hLx, QMat.mul_zero])
    exact hxne hx0
  unfold HMat.det QMat.gdet
  rw [hdet0, abs_zero, Real.sqrt_zero, Real.sqrt_zero]

private lemma continuous_mat_gdet :
    Continuous (fun M : p → p → ℍ => (QMat.ofMatrix (Matrix.of M)).gdet) := by
  let b := Module.Basis.ofVectorSpace ℝ (QMat p Unit)
  let Φ : (p → p → ℍ) →ₗ[ℝ] Matrix (Module.Basis.ofVectorSpaceIndex ℝ (QMat p Unit))
      (Module.Basis.ofVectorSpaceIndex ℝ (QMat p Unit)) ℝ :=
    { toFun := fun M => LinearMap.toMatrix b b (QMat.colMap (QMat.ofMatrix (Matrix.of M)))
      map_add' := fun M N => by
        have h1 : QMat.ofMatrix (Matrix.of (M + N)) =
            QMat.ofMatrix (Matrix.of M) + QMat.ofMatrix (Matrix.of N) := rfl
        rw [h1]
        change LinearMap.toMatrix b b
          (QMat.mulLinear (QMat.ofMatrix (Matrix.of M) + QMat.ofMatrix (Matrix.of N))) = _
        rw [map_add, map_add]
        rfl
      map_smul' := fun r M => by
        have h1 : QMat.ofMatrix (Matrix.of (r • M)) = r • QMat.ofMatrix (Matrix.of M) := rfl
        rw [h1]
        change LinearMap.toMatrix b b
          (QMat.mulLinear (r • QMat.ofMatrix (Matrix.of M))) = _
        rw [map_smul, map_smul]; rfl }
  have hΦ : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have hdet : Continuous (fun M : p → p → ℍ => (Φ M).det) := Continuous.matrix_det hΦ
  have heq : (fun M : p → p → ℍ => (QMat.ofMatrix (Matrix.of M)).gdet) =
      fun M => Real.sqrt (Real.sqrt |(Φ M).det|) := by
    funext M
    unfold QMat.gdet
    rw [← LinearMap.det_toMatrix b]
    rfl
  rw [heq]
  exact Real.continuous_sqrt.comp (Real.continuous_sqrt.comp (continuous_abs.comp hdet))

private lemma tendsto_hmat_det {F : ℕ → HMat p} {L : HMat p}
    (hF : ∀ i j : p, Tendsto (fun n => F n i j) atTop (𝓝 (L i j))) :
    Tendsto (fun n => (F n).det) atTop (𝓝 L.det) := by
  have hmat : Tendsto (fun n (i j : p) => F n i j) atTop (𝓝 (fun i j : p => L i j)) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    exact hF i j
  have hc := (continuous_mat_gdet (p := p)).tendsto (fun i j : p => L i j)
  exact hc.comp hmat

private def vecToCol (v : p → ℍ) : QCol p := QMat.ofMatrix (Matrix.of fun i _ => v i)

private lemma hmat_quad_vecToCol (A : HMat p) (v : p → ℍ) :
    A.quad (vecToCol v) = ∑ i : p, ∑ j : p, (star (v i) * A i j * v j).re :=
  hmat_quad_sum A (vecToCol v)

private lemma hmat_quad_sub_bound (A B : HMat p) (v : p → ℍ) (hv : ‖v‖ ≤ 1) :
    |A.quad (vecToCol v) - B.quad (vecToCol v)| ≤
      ∑ i : p, ∑ j : p, ‖A i j - B i j‖ := by
  rw [hmat_quad_vecToCol, hmat_quad_vecToCol, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hsub : (star (v i) * A i j * v j).re - (star (v i) * B i j * v j).re =
      (star (v i) * (A i j - B i j) * v j).re := by
    rw [← Quaternion.re_sub, mul_sub, sub_mul]
  rw [hsub]
  have hre_le : ∀ q : ℍ, |q.re| ≤ ‖q‖ := fun q => by
    have hadd : q + star q = (2 * q.re) • (1 : ℍ) := by
      ext <;> simp <;> ring
    have htri : ‖(2 * q.re) • (1 : ℍ)‖ ≤ ‖q‖ + ‖star q‖ := by
      rw [← hadd]; exact norm_add_le q (star q)
    rw [norm_smul, Real.norm_eq_abs, norm_one, mul_one, norm_star, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    linarith
  have hvi : ‖v i‖ ≤ 1 := (norm_le_pi_norm v i).trans hv
  have hvj : ‖v j‖ ≤ 1 := (norm_le_pi_norm v j).trans hv
  refine (hre_le _).trans ?_
  rw [norm_mul, norm_mul, norm_star]
  have h1 : ‖v i‖ * ‖A i j - B i j‖ ≤ 1 * ‖A i j - B i j‖ :=
    mul_le_mul_of_nonneg_right hvi (norm_nonneg _)
  have h2 : ‖v i‖ * ‖A i j - B i j‖ * ‖v j‖ ≤ (1 * ‖A i j - B i j‖) * 1 :=
    mul_le_mul h1 hvj (norm_nonneg _) (by positivity)
  simpa using h2

private lemma continuous_quad_vec (L : HMat p) :
    Continuous (fun v : p → ℍ => L.quad (vecToCol v)) := by
  have heq : (fun v : p → ℍ => L.quad (vecToCol v)) =
      fun v => ∑ i : p, ∑ j : p, (star (v i) * L i j * v j).re :=
    funext fun v => hmat_quad_vecToCol L v
  rw [heq]
  refine cont_finset_sum _ _ fun i _ => cont_finset_sum _ _ fun j _ => ?_
  exact Quaternion.continuous_re.comp
    (((continuous_star.comp (continuous_apply i)).mul continuous_const).mul (continuous_apply j))

private lemma eventually_posDef_of_tendsto {F : ℕ → HMat p} {L : HMat p}
    (hF : ∀ i j : p, Tendsto (fun n => F n i j) atTop (𝓝 (L i j))) (hL : L.PosDef) :
    ∀ᶠ n in atTop, (F n).PosDef := by
  by_cases hp : Nonempty p
  · let S : Set (p → ℍ) := Metric.sphere 0 1
    have hS_ne : S.Nonempty := by
      obtain ⟨i₀⟩ := hp
      let e : p → ℍ := fun i => if i = i₀ then 1 else 0
      refine ⟨e, ?_⟩
      change dist e 0 = 1
      rw [dist_zero_right]
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        by_cases h : i = i₀ <;> simp [e, h]
      · have h1 : ‖e i₀‖ ≤ ‖e‖ := norm_le_pi_norm e i₀
        simpa [e] using h1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    obtain ⟨v₀, hv₀S, hv₀min⟩ := hS_comp.exists_isMinOn hS_ne (continuous_quad_vec L).continuousOn
    have hv₀ne : vecToCol v₀ ≠ 0 := by
      intro h0
      have hv0 : v₀ = 0 := funext fun i => congrFun (congrFun (congrArg QMat.toMatrix h0) i) ()
      have h1 : ‖v₀‖ = 1 := by simpa [S, dist_zero_right] using hv₀S
      rw [hv0, norm_zero] at h1
      norm_num at h1
    set m : ℝ := L.quad (vecToCol v₀)
    have hm : 0 < m := hL hv₀ne
    have hsum_tend : Tendsto (fun n => ∑ i : p, ∑ j : p, ‖F n i j - L i j‖) atTop (𝓝 0) := by
      have hts := tend_finset_sum Finset.univ
        (fun i n => ∑ j : p, ‖F n i j - L i j‖) (fun _ => 0) fun i _ => by
          have hi := tend_finset_sum Finset.univ
            (fun j n => ‖F n i j - L i j‖) (fun _ => 0) fun j _ => by
              have := (hF i j).sub (tendsto_const_nhds (x := L i j))
              rw [sub_self] at this
              simpa using this.norm
          simpa using hi
      simpa using hts
    filter_upwards [hsum_tend.eventually (gt_mem_nhds (half_pos hm))] with n hn
    intro x hx
    set v : p → ℍ := fun i => x i ()
    have hv_ne : v ≠ 0 := by
      intro h0; apply hx; apply QMat.ext; intro i u; cases u
      exact congrFun h0 i
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    let w : p → ℍ := (‖v‖⁻¹) • v
    have hwS : w ∈ S := by
      change dist w 0 = 1
      rw [dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
    have hwn : ‖w‖ ≤ 1 := by
      have : ‖w‖ = 1 := by simpa [S, dist_zero_right] using hwS
      exact this.le
    have hLw : m ≤ L.quad (vecToCol w) := hv₀min hwS
    have hdiff := hmat_quad_sub_bound (F n) L w hwn
    have hFw_pos : 0 < (F n).quad (vecToCol w) := by
      have := abs_sub_le_iff.mp hdiff
      linarith
    have hscale : (F n).quad (vecToCol w) = (‖v‖⁻¹) ^ 2 * (F n).quad x := by
      have hx_eq : vecToCol w = (‖v‖⁻¹) • x := by
        apply QMat.ext; intro i u; cases u; rfl
      rw [hx_eq]
      unfold HMat.quad
      rw [QMat.adj_smul, QMat.smul_mul, QMat.smul_mul, QMat.mul_smul, smul_smul, QMat.tr_smul, sq]
    rw [hscale] at hFw_pos
    exact pos_of_mul_pos_right hFw_pos (sq_nonneg _)
  · refine Eventually.of_forall fun n x hx => ?_
    exfalso
    apply hx
    apply QMat.ext
    intro i _
    exact (hp ⟨i⟩).elim

theorem tendsto_hmat_detP {F : ℕ → HMat p} {L : HMat p}
    (hF : ∀ i j : p, Tendsto (fun n => F n i j) atTop (𝓝 (L i j))) :
    Tendsto (fun n => (F n).detP) atTop (𝓝 L.detP) := by
  by_cases hL : L.PosDef
  · rw [hL.detP_eq]
    refine (tendsto_hmat_det hF).congr' ?_
    filter_upwards [eventually_posDef_of_tendsto hF hL] with n hn
    exact hn.detP_eq.symm
  · rw [HMat.detP_of_not_posDef hL]
    by_cases hpsd : ∀ x : QCol p, 0 ≤ L.quad x
    · have hL0 : L.det = 0 := hmat_det_eq_zero_of_psd_not_posDef hpsd hL
      have hdet := tendsto_hmat_det hF
      rw [hL0] at hdet
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdet
        (fun n => HMat.detP_nonneg (F n)) (fun n => ?_)
      unfold HMat.detP
      split_ifs
      · exact le_rfl
      · exact (F n).det_nonneg
    · push Not at hpsd
      obtain ⟨x, hx⟩ := hpsd
      have hqt : Tendsto (fun n => (F n).quad x) atTop (𝓝 (L.quad x)) := by
        simp_rw [hmat_quad_sum]
        refine tend_finset_sum Finset.univ _ _ fun i _ => tend_finset_sum Finset.univ _ _ fun j _ => ?_
        exact Quaternion.continuous_re.continuousAt.tendsto.comp
          ((tendsto_const_nhds.mul (hF i j)).mul tendsto_const_nhds)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hqt.eventually (gt_mem_nhds hx)] with n hn
      have hnot : ¬ (F n).PosDef := by
        intro hpd
        have hnn := HMat.quad_nonneg_of_posDef hpd x
        linarith
      exact (HMat.detP_of_not_posDef hnot).symm

end DetPContinuity

/-! ## 2. Frozen limit at admissible arrays (`C06/Diagonal/Limit.lean`) -/

def fixed (A : HMat ℕ) : Widths := fun _ => A

theorem fixed_add (A H : HMat ℕ) : fixed (A + H) = fixed A + fixed H := rfl

def ChartGoes (g : Chart) (X : Widths) (A : HMat ℕ) : Prop :=
  ∀ j k : ℕ, Tendsto (fun i => ((X i).pull g.fold).mat j k) atTop (𝓝 (A.mat j k))

lemma ChartGoes.add {g : Chart} {X Y : Widths} {A H : HMat ℕ}
    (h : ChartGoes g X A) (h' : ChartGoes g Y H) : ChartGoes g (X + Y) (A + H) := by
  intro j k
  have h1 := (h j k).add (h' j k)
  simpa only [Pi.add_apply, hmat_add_pull, HMat.mat_add, QMat.add_apply] using h1

lemma ChartGoes.neg {g : Chart} {X : Widths} {A : HMat ℕ}
    (h : ChartGoes g X A) : ChartGoes g (-X) (-A) := by
  intro j k
  have hneg (i : ℕ) : ((-X i).pull g.fold).mat j k = -(((X i).pull g.fold).mat j k) := by
    change (g.fold.adj * (-X i).mat * g.fold) j k = -((g.fold.adj * (X i).mat * g.fold) j k)
    have : g.fold.adj * (-(X i).mat) * g.fold = -(g.fold.adj * (X i).mat * g.fold) := by
      rw [QMat.mul_neg, QMat.neg_mul]
    exact congrFun (congrFun (congrArg QMat.toMatrix this) j) k
  have hnegA : (-A).mat j k = -(A.mat j k) := rfl
  rw [hnegA]
  simpa only [Pi.neg_apply, hneg] using (h j k).neg

structure ChartGood (g : Chart) (p : Finset ℕ) (X : Widths) : Prop where
  ok (i : ℕ) : (g.dom p).Valid (X i)
  converges : ∃ A, ChartGoes g X A

lemma ChartGood.mono {g : Chart} {p p' : Finset ℕ} {X : Widths}
    (h : ChartGood g p X) (hp : p ⊆ p') : ChartGood g p' X :=
  ⟨fun i => WallDom.valid_mono (Finset.union_subset_union_right hp) (h.ok i), h.converges⟩

lemma ChartGood.add {g : Chart} {p : Finset ℕ} {X Y : Widths}
    (h : ChartGood g p X) (h' : ChartGood g p Y) : ChartGood g p (X + Y) :=
  let ⟨_, e⟩ := h.converges
  let ⟨_, e'⟩ := h'.converges
  ⟨fun i => WallDom.valid_add (h.ok i) (h'.ok i), _, e.add e'⟩

lemma ChartGood.neg {g : Chart} {p : Finset ℕ} {X : Widths}
    (h : ChartGood g p X) : ChartGood g p (-X) :=
  let ⟨_, e⟩ := h.converges
  ⟨fun i => WallDom.valid_neg (h.ok i), _, e.neg⟩

lemma ChartGood.fixed {g : Chart} {p : Finset ℕ} {A : HMat ℕ}
    (h : (g.dom p).Valid A) : ChartGood g p (fixed A) :=
  ⟨fun _ => h, A.pull g.fold, fun _ _ => tendsto_const_nhds⟩

lemma ChartGood.zero {g : Chart} {p : Finset ℕ} : ChartGood g p 0 :=
  ChartGood.fixed (WallDom.valid_zero _)

private lemma eps_lim : Tendsto eps atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

lemma scope_strip_goes {g : Chart} {p : Finset ℕ} {A : HMat ℕ}
    (hp : g.Scope p) (ha : (WallDom.rat p).Valid A) : ChartGoes g (chartStrip g A) A := by
  intro j k
  have h0 : Tendsto (fun i => (eps i : ℝ) • ((HMat.diagId g.l).pull g.fold).mat j k)
      atTop (𝓝 (0 : ℍ)) := by
    simpa only [zero_smul] using
      eps_lim.smul (tendsto_const_nhds (x := ((HMat.diagId g.l).pull g.fold).mat j k))
  have h1 := h0.add (tendsto_const_nhds (x := A.mat j k))
  rw [zero_add] at h1
  refine h1.congr fun i => ?_
  dsimp only [chartStrip, thin]
  rw [hmat_add_pull, HMat.smul_pull, g.pull_fold (WallDom.valid_mono hp.upper ha).1]
  rfl

lemma scope_strip_good {g : Chart} {p : Finset ℕ} {A : HMat ℕ}
    (hp : g.Scope p) (ha : (WallDom.rat p).Valid A) : ChartGood g p (chartStrip g A) :=
  ⟨chartStrip_valid g ha, _, scope_strip_goes hp ha⟩

lemma chartStrip_add (g : Chart) (A H : HMat ℕ) :
    chartStrip g (A + H) = chartStrip g A + fixed H :=
  funext fun _ => (add_assoc ..).symm

lemma chartStrip_left (g : Chart) (A H : HMat ℕ) :
    chartStrip g (H + A) = fixed H + chartStrip g A :=
  funext fun _ => add_left_comm _ H A

lemma Leg.goes {g : Chart} (a : Leg g) (t : ℚ) : ChartGoes g (a.degree t) 0 := by
  intro j k
  have h1 : Tendsto (fun i => ((t : ℝ) * eps i) • ((QMat.unitRow a.k).sq).mat j k)
      atTop (𝓝 (((t : ℝ) * 0) • ((QMat.unitRow a.k).sq).mat j k)) :=
    (eps_lim.const_mul (t : ℝ)).smul tendsto_const_nhds
  rw [mul_zero, zero_smul] at h1
  refine h1.congr fun i => ?_
  rw [a.degree_fold]
  rfl

lemma Leg.good {g : Chart} {p : Finset ℕ} (a : Leg g) (hp : g.Scope p) (t : ℚ) :
    ChartGood g p (a.degree t) := by
  refine ⟨fun i => ?_, _, a.goes t⟩
  rw [a.degree_apply]
  exact WallDom.valid_smul
    (WallDom.valid_mono (Finset.union_subset_union_right hp.lower) (WallDom.ray_sq_valid (a.ray i)))
    ((RatReal.cast t).mul (eps_rat i))

namespace Batch

variable {C : Sheet} [C.Length] {g : Chart} {p : Finset ℕ} {W : ℕ → WallRep C ℤ}
  (B : Batch g p W) (U : Ultrafilter ℕ) {X : Widths} {A H : HMat ℕ}

include B in
theorem strip_const (ha : (WallDom.rat p).Valid A) :
    Tendsto (fun i => ((W i).X (chartStrip g A i)).rk) U
      (𝓝 (B.c * ((B.b + A).restr p).detP)) := by
  simp only [fun i => B.strip_rank i ha]
  exact tendsto_const_nhds

include B in
theorem strip_fit (ha : (WallDom.rat p).Valid A) :
    UP.Fits (C := fun _ => C) U (fun i => (W i).X (chartStrip g A i)) :=
  fits_of_tendsto (B.strip_const U ha)

theorem tendsto [FreeUl U] (hx : ChartGood g p X) (e : ChartGoes g X A) :
    Tendsto (fun i => ((B.D i).X (X i)).rk) U (𝓝 (B.c * ((B.b + A).restr p).detP)) := by
  have hF : ∀ j k : p, Tendsto (fun i => ((B.b + (X i).pull g.fold).restr p) j k)
      atTop (𝓝 (((B.b + A).restr p) j k)) := by
    intro j k
    have hval (M : HMat ℕ) : (M.restr p) j k = M j.1 k.1 := by
      change (QMat.pick p * M.mat * (QMat.pick p).adj) j k = M j.1 k.1
      have h1 : QMat.unitRow j * QMat.pick p = QMat.unitRow (j : ℕ) := by
        apply QMat.ext; intro u m
        rw [QMat.unitRow_mul_apply]
        simp [QMat.pick, QMat.select_apply, QMat.unitRow_apply, eq_comm]
      have h2 : (QMat.pick p).adj * QMat.unitCol k = QMat.unitCol (k : ℕ) := by
        rw [← QMat.adj_unitRow k, ← QMat.adj_unitRow (k : ℕ), ← QMat.adj_mul]
        exact congrArg QMat.adj (by
          apply QMat.ext; intro u m
          rw [QMat.unitRow_mul_apply]
          simp [QMat.pick, QMat.select_apply, QMat.unitRow_apply, eq_comm])
      have h3 : (QMat.unitRow j * (QMat.pick p * M.mat * (QMat.pick p).adj) * QMat.unitCol k) () () =
          (QMat.pick p * M.mat * (QMat.pick p).adj) j k := by
        rw [QMat.mul_unitCol_apply, QMat.unitRow_mul_apply]
      rw [← h3]
      have h4 : QMat.unitRow j * (QMat.pick p * M.mat * (QMat.pick p).adj) * QMat.unitCol k =
          QMat.unitRow (j : ℕ) * M.mat * QMat.unitCol (k : ℕ) := by
        rw [← h1, ← h2]
        simp only [QMat.mul_assoc]
      rw [h4, QMat.mul_unitCol_apply, QMat.unitRow_mul_apply]
    simp_rw [hval]
    exact tendsto_const_nhds.add (e j.1 k.1)
  have hdet := (tendsto_hmat_detP hF).const_mul B.c
  simp only [fun i => B.rank i (hx.ok i)]
  exact hdet.mono_left (freeUl_le_atTop U)

theorem fits [FreeUl U] (hx : ChartGood g p X) :
    UP.Fits (C := fun _ => C) U (fun i => (B.D i).X (X i)) :=
  let ⟨_, e⟩ := hx.converges
  fits_of_tendsto (B.tendsto U hx e)

section WithUP

variable [UPTheory]

def obj (X : Widths) : (SheetU U C).Ob :=
  uob (C := fun _ => C) U (fun i => (B.D i).X (X i))

theorem rank_obj [FreeUl U] (hx : ChartGood g p X) (e : ChartGoes g X A) :
    (B.obj U X).rk = B.c * ((B.b + A).restr p).detP :=
  tendsto_nhds_unique (uob_rk (B.fits U hx)) (B.tendsto U hx e)

def proj (A : HMat ℕ) : (SheetU U C).Arr :=
  uarr (C := fun _ => C) U (fun i => B.q i (chartStrip g A i))

theorem proj_on (ha : (WallDom.rat p).Valid A) :
    (B.proj U A).On ((diagNarrow U g.l W).X A) (B.obj U (chartStrip g A)) :=
  uarr_on (Eventually.of_forall fun i => (B.frozen i).hom.on (chartStrip_valid g ha i))

private lemma d_on {V : ℕ → WallRep C ℤ} (t : ∀ i, WallTyped (V i) (g.dom p))
    {w : Wall ℤ} (ha : (WallDom.rat p).Valid A) (hw : (WallDom.rat p).Step w) (i : ℕ) :
    ((V i).d w (chartStrip g A i)).On
      ((V i).X (chartStrip g A i)) ((V i).X (chartStrip g (A + w.wt) i)) := by
  rw [chartStrip_add]
  exact t i (chartStrip_valid g ha i)
    (WallDom.step_mono_finset Finset.subset_union_right hw)

private lemma narrow_typed {V : ℕ → WallRep C ℤ} (t : ∀ i, WallTyped (V i) (g.dom p)) :
    WallTyped (diagNarrow U g.l V) (WallDom.rat p) :=
  fun {_ _} ha hw => uarr_on (Eventually.of_forall (d_on t ha hw))

include B in
theorem typed : WallTyped (diagNarrow U g.l W) (WallDom.rat p) :=
  narrow_typed U fun i => WallLaws.typed (B.std i).laws

theorem frozen_typed : WallTyped (diagNarrow U g.l B.D) (WallDom.rat p) :=
  narrow_typed U fun i => WallLaws.typed (B.frozen i).laws

theorem fits_q [FreeUl U] (ha : (WallDom.rat p).Valid A) :
    UP.FitsArr (C := fun _ => C) U (fun i => B.q i (chartStrip g A i)) :=
  fitsArr_of_on (B.strip_fit U ha) (B.fits U (scope_strip_good B.scope ha))
    (Eventually.of_forall fun i => (B.frozen i).hom.on (chartStrip_valid g ha i))

theorem proj_iso [FreeUl U] (ha : (WallDom.rat p).Valid A) : (B.proj U A).Iso := by
  have hm : (B.proj U A).Mono :=
    uarr_mono (B.fits_q U ha) (Eventually.of_forall fun i => (B.frozen i).mono ha)
  apply mono_iso_of_le hm
  rw [(B.proj_on U ha).src, (B.proj_on U ha).tgt,
    B.rank_obj U (scope_strip_good B.scope ha) (scope_strip_goes B.scope ha)]
  exact le_of_eq (tendsto_nhds_unique (B.strip_const U ha) (uob_rk (B.strip_fit U ha)))

theorem iso [FreeUl U] :
    (diagNarrow U g.l W).Iso (WallDom.rat p) (diagNarrow U g.l B.D) (B.proj U) where
  on := B.proj_on U
  iso := B.proj_iso U
  comm {A w} ha hw := by
    have hs := (WallDom.rat_closed p).step ha hw
    have fw : UP.FitsArr (C := fun _ => C) U (fun i => (W i).d w (chartStrip g A i)) :=
      fitsArr_of_on (B.strip_fit U ha) (B.strip_fit U hs)
        (Eventually.of_forall (d_on (fun i => WallLaws.typed (B.std i).laws) ha hw))
    have fd : UP.FitsArr (C := fun _ => C) U (fun i => (B.D i).d w (chartStrip g A i)) :=
      fitsArr_of_on (B.fits U (scope_strip_good B.scope ha))
        (B.fits U (scope_strip_good B.scope hs))
        (Eventually.of_forall (d_on (fun i => WallLaws.typed (B.frozen i).laws) ha hw))
    refine (uarr_comp (B.fits_q U hs) fw).symm.trans
      ((uarr_congr (Eventually.of_forall fun i => ?_)).trans (uarr_comp fd (B.fits_q U ha)))
    rw [chartStrip_add]
    exact (B.frozen i).hom.comm (chartStrip_valid g ha i)
      (WallDom.step_mono_finset Finset.subset_union_right hw)

/-! ## 3. Operators on the frozen limit (`C06/Diagonal/Operator.lean`) -/

structure Op where
  degree : Widths
  ok : ChartGood g p degree
  run : Widths → (SheetU U C).Arr
  on {X : Widths} : ChartGood g p X → (run X).On (B.obj U X) (B.obj U (X + degree))
  null {X : Widths} : ¬ ChartGood g p X → run X = (0 : (SheetU U C).Ob).id

namespace Op

variable {B U}

def build (d : Widths) (ok : ChartGood g p d) (f : Widths → (SheetU U C).Arr)
    (on : ∀ ⦃X⦄, ChartGood g p X → (f X).On (B.obj U X) (B.obj U (X + d))) :
    B.Op U where
  degree := d
  ok := ok
  run X := if ChartGood g p X then f X else (0 : (SheetU U C).Ob).id
  on hx := by rw [if_pos hx]; exact on hx
  null hx := if_neg hx

theorem run_build {d ok f on} {X : Widths} (hx : ChartGood g p X) :
    (build d ok f on : B.Op U).run X = f X := if_pos hx

theorem ext {a b : B.Op U} (hd : a.degree = b.degree)
    (h : ∀ ⦃X⦄, ChartGood g p X → a.run X = b.run X) : a = b := by
  have hr : a.run = b.run := by
    funext X
    by_cases hx : ChartGood g p X
    · exact h hx
    · rw [a.null hx, b.null hx]
  cases a; cases b; cases hd; cases hr; rfl

instance : One (B.Op U) :=
  ⟨build 0 ChartGood.zero (fun X => (B.obj U X).id)
    (fun _ _ => by rw [add_zero]; exact ⟨rfl, rfl⟩)⟩

@[simp] theorem degree_one : (1 : B.Op U).degree = 0 := rfl

theorem run_one {X : Widths} (hx : ChartGood g p X) :
    (1 : B.Op U).run X = (B.obj U X).id := run_build hx

instance : Mul (B.Op U) where
  mul a b :=
    { degree := b.degree + a.degree
      ok := b.ok.add a.ok
      run := fun X => (a.run (X + b.degree)).comp (b.run X)
      on := fun hx => by
        rw [← add_assoc]
        exact (a.on (hx.add b.ok)).comp (b.on hx)
      null := fun {X} hx => by
        have h : ¬ ChartGood g p (X + b.degree) := fun h =>
          hx (by simpa using h.add b.ok.neg)
        rw [a.null h, b.null hx]
        exact Arr.comp_id rfl }

theorem degree_mul (a b : B.Op U) : (a * b).degree = a.degree + b.degree := add_comm ..

theorem run_mul (a b : B.Op U) (X : Widths) :
    (a * b).run X = (a.run (X + b.degree)).comp (b.run X) := rfl

instance : Monoid (B.Op U) where
  one_mul a := ext (add_zero _) fun _ hx => by
    rw [run_mul, run_one (hx.add a.ok), arr_id_comp (a.on hx).tgt]
  mul_one a := ext (zero_add _) fun _ hx => by
    rw [run_mul, degree_one, add_zero, run_one hx, Arr.comp_id (a.on hx).src]
  mul_assoc a b c := ext (add_assoc c.degree b.degree a.degree).symm fun X _ => by
    simp only [run_mul]
    rw [degree_mul, add_comm b.degree c.degree, Arr.comp_assoc, add_assoc]

def toUnit (a : B.Op U) (h : ∀ ⦃X⦄, ChartGood g p X → (a.run X).Iso) : (B.Op U)ˣ := by
  let f (X : Widths) := arrInv (a.run (X + -a.degree))
  let b : B.Op U := build (-a.degree) a.ok.neg f (by
    intro X hx
    have t := a.on (hx.add a.ok.neg)
    rw [neg_add_cancel_right] at t
    exact ⟨by rw [arrInv_src, t.tgt], by rw [arrInv_tgt, t.src]⟩)
  have r {X : Widths} (hx : ChartGood g p X) : b.run X = arrInv (a.run (X + -a.degree)) :=
    run_build hx
  have d : b.degree = -a.degree := rfl
  refine ⟨a, b, ext (neg_add_cancel a.degree) (fun X hx => ?_),
    ext (add_neg_cancel a.degree) (fun X hx => ?_)⟩
  · have hv := hx.add a.ok.neg
    rw [run_mul, r hx, d, iso_comp_inv (h hv), (a.on hv).tgt, run_one hx, neg_add_cancel_right]
  · rw [run_mul, r (hx.add a.ok), add_neg_cancel_right, iso_inv_comp (h hx), (a.on hx).src,
      run_one hx]

theorem degree_inv (a : (B.Op U)ˣ) :
    ((a⁻¹ : (B.Op U)ˣ) : B.Op U).degree = -(a : B.Op U).degree :=
  eq_neg_of_add_eq_zero_left (by rw [← degree_mul, Units.inv_mul, degree_one])

theorem post_inv (a : (B.Op U)ˣ) {X : Widths} (hx : ChartGood g p X) :
    (((a⁻¹ : (B.Op U)ˣ) : B.Op U).run (X + (a : B.Op U).degree)).comp ((a : B.Op U).run X) =
      (B.obj U X).id := by
  rw [← run_mul, Units.inv_mul, run_one hx]

theorem unit_run (a : (B.Op U)ˣ) {X : Widths} (hx : ChartGood g p X) :
    ((a : B.Op U).run X).Iso := by
  have e := post_inv (a⁻¹) (hx.add (a : B.Op U).ok)
  rw [degree_inv, add_neg_cancel_right, inv_inv] at e
  have t := (a : B.Op U).on hx
  exact ⟨mono_of_left_inv (by rw [t.src]; exact post_inv a hx),
    epi_of_right_inv (by rw [t.tgt]; exact e)⟩

end Op

def stepWidth (v : ℕ → Wall ℤ) : Widths := fun i => (v i).wt

structure Admitted (g : Chart) (p : Finset ℕ) (v : ℕ → Wall ℤ) : Prop where
  step (i : ℕ) : (g.dom p).Step (v i)
  good : ChartGood g p (stepWidth v)

theorem Admitted.mono {p' : Finset ℕ} {v : ℕ → Wall ℤ} (hv : Admitted g p v) (h : p ⊆ p') :
    Admitted g p' v :=
  ⟨fun i => WallDom.step_mono_finset (Finset.union_subset_union_right h) (hv.step i),
    hv.good.mono h⟩

def wall {v : ℕ → Wall ℤ} (hv : Admitted g p v) : B.Op U :=
  Op.build (stepWidth v) hv.good
    (fun X => uarr (C := fun _ => C) U fun i => (B.D i).d (v i) (X i))
    fun _ hx => uarr_on (Eventually.of_forall fun i =>
      (B.frozen i).laws.on (hx.ok i) (hv.step i))

theorem degree_wall {v : ℕ → Wall ℤ} (hv : Admitted g p v) :
    (B.wall U hv).degree = stepWidth v := rfl

theorem run_wall {v : ℕ → Wall ℤ} (hv : Admitted g p v) (hx : ChartGood g p X) :
    (B.wall U hv).run X = uarr (C := fun _ => C) U (fun i => (B.D i).d (v i) (X i)) :=
  Op.run_build hx

theorem fits_wall [FreeUl U] {v : ℕ → Wall ℤ} (hv : Admitted g p v) (hx : ChartGood g p X) :
    UP.FitsArr (C := fun _ => C) U (fun i => (B.D i).d (v i) (X i)) :=
  fitsArr_of_on (B.fits U hx) (B.fits U (hx.add hv.good))
    (Eventually.of_forall fun i => (B.frozen i).laws.on (hx.ok i) (hv.step i))

theorem commute_wall [FreeUl U] {v w : ℕ → Wall ℤ}
    (hv : Admitted g p v) (hw : Admitted g p w) :
    Commute (B.wall U hv) (B.wall U hw) := by
  apply Op.ext
  · rw [Op.degree_mul, Op.degree_mul, add_comm]
  intro X hx
  have l := hx.add hw.good
  have r := hx.add hv.good
  rw [Op.run_mul, Op.run_mul, degree_wall, degree_wall,
    B.run_wall U hv l, B.run_wall U hw hx, B.run_wall U hw r, B.run_wall U hv hx,
    ← uarr_comp (B.fits_wall U hv l) (B.fits_wall U hw hx),
    ← uarr_comp (B.fits_wall U hw r) (B.fits_wall U hv hx)]
  exact uarr_congr (Eventually.of_forall fun i =>
    (B.frozen i).laws.comm (hx.ok i) (hw.step i) (hv.step i))

include B in
theorem admitted_leg (a : Leg g) {t : ℚ} (ht : 0 ≤ t) :
    Admitted g p (a.wall t) :=
  ⟨a.step B.scope ht, a.good B.scope t⟩

section Correction

variable [FreeUl U] [C.Ranked]

def positive (a : Leg g) (t : ℚ) (ht : 0 ≤ t) : (B.Op U)ˣ :=
  (B.wall U (B.admitted_leg a ht)).toUnit (by
    intro X hx
    have hv := B.admitted_leg a ht
    have hm : ((B.wall U hv).run X).Mono := by
      rw [B.run_wall U hv hx]
      exact uarr_mono (B.fits_wall U hv hx)
        (Eventually.of_forall fun i => B.mono a ht i (hx.ok i))
    apply mono_iso_of_le hm
    have hon := (B.wall U hv).on hx
    obtain ⟨A₀, e⟩ := hx.converges
    have d := e.add (a.goes t)
    rw [add_zero] at d
    rw [hon.src, hon.tgt, degree_wall,
      B.rank_obj U (hx.add hv.good) d, B.rank_obj U hx e])

theorem val_positive (a : Leg g) (t : ℚ) (ht : 0 ≤ t) :
    ((B.positive U a t ht : (B.Op U)ˣ) : B.Op U) = B.wall U (B.admitted_leg a ht) := rfl

theorem positive_sum (a : Leg g) {t u s : ℚ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hs : 0 ≤ s) (e : t + u = s) :
    B.positive U a t ht * B.positive U a u hu = B.positive U a s hs := by
  apply Units.ext
  simp only [Units.val_mul, val_positive]
  apply Op.ext
  · rw [Op.degree_mul]
    exact (map_add a.degree t u).symm.trans (congrArg a.degree e)
  intro X hx
  have tv := B.admitted_leg a ht
  have uv := B.admitted_leg a hu
  have l := hx.add uv.good
  rw [Op.run_mul, degree_wall, B.run_wall U tv l, B.run_wall U uv hx,
    B.run_wall U _ hx, ← uarr_comp (B.fits_wall U tv l) (B.fits_wall U uv hx)]
  refine uarr_congr (Eventually.of_forall fun i => ?_)
  rw [← e, add_comm t u, a.wall_add]
  exact ((B.frozen i).laws.add (hx.ok i) (uv.step i) (tv.step i) (a.same u t i)).symm

def signed (a : Leg g) (t : ℚ) : (B.Op U)ˣ :=
  B.positive U a t⁺ (posPart_nonneg _) * (B.positive U a t⁻ (negPart_nonneg _))⁻¹

theorem degree_signed (a : Leg g) (t : ℚ) :
    ((B.signed U a t : (B.Op U)ˣ) : B.Op U).degree = a.degree t := by
  rw [signed, Units.val_mul, Op.degree_mul, Op.degree_inv]
  change a.degree t⁺ + -a.degree t⁻ = a.degree t
  rw [← sub_eq_add_neg, ← map_sub, posPart_sub_negPart]

theorem positive_commute (a : Leg g) {t u : ℚ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    Commute (B.positive U a t ht) (B.positive U a u hu) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, val_positive, val_positive]
  exact (B.commute_wall U _ _).eq

theorem signed_eq (a : Leg g) {t u s : ℚ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (e : s = t - u) :
    B.signed U a s = B.positive U a t ht * (B.positive U a u hu)⁻¹ := by
  have hp := posPart_nonneg s
  have hn := negPart_nonneg s
  apply (mul_left_inj (B.positive U a u hu)).mp
  rw [signed, mul_assoc, mul_assoc, inv_mul_cancel, mul_one,
    (B.positive_commute U a hn hu).inv_left.eq, ← mul_assoc, mul_inv_eq_iff_eq_mul]
  have h : s⁺ + u = t + s⁻ := by linarith [posPart_sub_negPart s]
  rw [B.positive_sum U a hp hu (add_nonneg ht hn) h,
    B.positive_sum U a ht hn (add_nonneg ht hn) rfl]

theorem signed_add (a : Leg g) (t u : ℚ) :
    B.signed U a (t + u) = B.signed U a t * B.signed U a u := by
  have htp := posPart_nonneg t
  have hup := posPart_nonneg u
  have htn := negPart_nonneg t
  have hun := negPart_nonneg u
  rw [signed_eq B U a (add_nonneg htp hup) (add_nonneg hun htn)
      (by linarith [posPart_sub_negPart t, posPart_sub_negPart u] :
        t + u = t⁺ + u⁺ - (u⁻ + t⁻)),
    ← B.positive_sum U a htp hup _ rfl, ← B.positive_sum U a hun htn _ rfl,
    mul_inv_rev, signed, signed]
  exact (B.positive_commute U a hup htn).inv_right.mul_mul_mul_comm _ _

theorem signed_zero (a : Leg g) : B.signed U a 0 = 1 :=
  (B.signed_eq U a le_rfl le_rfl (sub_self (0 : ℚ)).symm).trans (mul_inv_cancel _)

def Central (o : B.Op U) : Prop :=
  ∀ ⦃v⦄ (hv : Admitted g p v), Commute o (B.wall U hv)

theorem commute_signed {o : B.Op U} (h : B.Central U o) (a : Leg g) (t : ℚ) :
    Commute o ((B.signed U a t : (B.Op U)ˣ) : B.Op U) := by
  rw [signed, Units.val_mul]
  apply Commute.mul_right
  · rw [val_positive]; exact h _
  · apply Commute.units_inv_right
    rw [val_positive]; exact h _

def evalList (l : List (Leg g)) (H : HMat ℕ) : (B.Op U)ˣ :=
  (l.map fun a => B.signed U a (a.fee H)).prod

@[simp] theorem eval_nil (H : HMat ℕ) : B.evalList U [] H = 1 := rfl

theorem eval_cons (a : Leg g) (l : List (Leg g)) (H : HMat ℕ) :
    B.evalList U (a :: l) H = B.signed U a (a.fee H) * B.evalList U l H := by
  simp [evalList]

theorem degree_eval (l : List (Leg g)) (H : HMat ℕ) :
    ((B.evalList U l H : (B.Op U)ˣ) : B.Op U).degree = weight l H := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [eval_cons, Units.val_mul, Op.degree_mul, degree_signed, ih, weight_cons]

theorem commute_eval {o : B.Op U} (h : B.Central U o) (l : List (Leg g)) (H : HMat ℕ) :
    Commute o ((B.evalList U l H : (B.Op U)ˣ) : B.Op U) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [eval_cons, Units.val_mul]
    exact (B.commute_signed U h a _).mul_right ih

theorem central_eval (l : List (Leg g)) (H : HMat ℕ) :
    B.Central U ((B.evalList U l H : (B.Op U)ˣ) : B.Op U) :=
  fun _ hv => (B.commute_eval U (fun _ => B.commute_wall U hv) _ _).symm

theorem eval_zero (l : List (Leg g)) : B.evalList U l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [eval_cons, ih, mul_one, map_zero, signed_zero]

theorem eval_add (l : List (Leg g)) (H K : HMat ℕ) :
    B.evalList U l (H + K) = B.evalList U l H * B.evalList U l K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    apply Units.ext
    simp only [eval_cons, ih, map_add, signed_add, Units.val_mul]
    exact (B.commute_signed U (B.central_eval U l H) a _).symm.mul_mul_mul_comm _ _

def correct (H : HMat ℕ) : B.Op U := B.evalList U (chartProgram g) H

theorem correct_degree {H : HMat ℕ} (h : (WallDom.rat g.r).Valid H) :
    (B.correct U H).degree = fixed H - fixed (H.pull g.P) :=
  (B.degree_eval U _ _).trans (chartProgram_weight g h)

theorem correct_add (H K : HMat ℕ) :
    B.correct U (H + K) = B.correct U H * B.correct U K := by
  simp only [correct, eval_add, Units.val_mul]

theorem correct_zero : B.correct U 0 = 1 := by
  simp [correct, eval_zero]

theorem commute_correct {o : B.Op U} (h : B.Central U o) (H : HMat ℕ) :
    Commute o (B.correct U H) :=
  B.commute_eval U h _ _

theorem central_correct (H : HMat ℕ) : B.Central U (B.correct U H) :=
  B.central_eval U _ _

theorem correct_iso (H : HMat ℕ) (hx : ChartGood g p X) : ((B.correct U H).run X).Iso :=
  Op.unit_run (B.evalList U _ _) hx

abbrev chartLeft (g : Chart) (H : HMat ℕ) : Widths := fixed (H.pull g.P)

theorem chart_good_left (g : Chart) (p : Finset ℕ) {H : HMat ℕ} (h : (WallDom.rat g.r).Valid H) :
    ChartGood g p (chartLeft g H) :=
  ChartGood.fixed (WallDom.valid_mono Finset.subset_union_left (g.p_valid h))

theorem correct_on (ha : (WallDom.rat p).Valid A) (h : (WallDom.rat g.r).Valid H) :
    ((B.correct U H).run (chartStrip g A + chartLeft g H)).On
      (B.obj U (chartStrip g A + chartLeft g H)) (B.obj U (chartStrip g (A + H))) := by
  have h1 := (B.correct U H).on ((scope_strip_good B.scope ha).add (chart_good_left g p h))
  rw [B.correct_degree U h, add_assoc, add_comm (chartLeft g H), sub_add_cancel,
    ← chartStrip_add g A H] at h1
  exact h1

end Correction

end WithUP

end Batch

end Conjectures.Bsd.DiagFirst
