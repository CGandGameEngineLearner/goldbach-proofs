import Mathlib
import Conjectures.Bsd.WaveeP347DiagonalFirstCoupling.UPFubini
import Conjectures.Bsd.WaveeP347DiagonalChartRefl

noncomputable section

namespace Conjectures.Bsd.DiagFirst

open scoped Quaternion Classical BigOperators
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC04 (Wall WallDom WallRep TensorWalls qRat RatReal)
open Conjectures.Bsd.SeedC06 Conjectures.Bsd.SeedC06.Diagonal
open Conjectures.Bsd.LowerWaveEV1

/-! ## 1. Thin-width determinant factorization & Wall/QMat helpers -/

lemma WallDom.ray_unitRow {s : Finset ℕ} {k : ℕ} (hk : k ∈ s) :
    (WallDom.rat s).Ray (QMat.unitRow k) := by
  refine ⟨QMat.cols_unitRow hk, fun _ j => ?_, fun hz => ?_⟩
  · rw [QMat.unitRow_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · have h := congrFun (congrFun (congrArg QMat.toMatrix hz) ()) k
    simp [QMat.unitRow_apply] at h

lemma WallDom.valid_thin (l : Finset ℕ) (i : ℕ) : (WallDom.rat l).Valid (thin l i) :=
  WallDom.valid_smul (WallDom.valid_diagId l) (eps_rat i)

lemma WallDom.ray_sq_valid {s : Finset ℕ} {v : QRow ℕ} (hv : (WallDom.rat s).Ray v) :
    (WallDom.rat s).Valid v.sq := by
  have h1 := (WallDom.rat_closed s).step' (WallDom.valid_zero s) hv (RatReal.cast (1 : ℚ))
  simpa only [Rat.cast_one, one_smul, zero_add] using h1

lemma wall_wt_zero {J : Type} {p : Wall J} (h : p.t = 0) : p.wt = 0 := by
  unfold Wall.wt
  rw [h, zero_smul]

lemma wall_wt_add {J : Type} {p q : Wall J} (hv : p.v = q.v) :
    (p + q).wt = p.wt + q.wt := by
  unfold Wall.wt
  change (p.t + q.t) • p.v.sq = p.t • p.v.sq + q.t • q.v.sq
  rw [hv, add_smul]

lemma HMat.smul_pull {ι κ : Type} (t : ℝ) (A : HMat ι) (M : QMat ι κ) :
    (t • A).pull M = t • A.pull M := by
  apply HMat.ext
  change M.adj * (t • A.mat) * M = t • (M.adj * A.mat * M)
  rw [QMat.mul_smul, QMat.smul_mul]

lemma QMat.sq_mul {ι κ : Type} (v : QRow ι) (M : QMat ι κ) :
    (v * M).sq = v.sq.pull M := by
  apply HMat.ext
  change (v * M).adj * (v * M) = M.adj * (v.adj * v) * M
  rw [QMat.adj_mul]; simp only [QMat.mul_assoc]

lemma hmat_on_mono {A : HMat ℕ} {s t : Finset ℕ} (st : s ⊆ t) (hA : A.On s) : A.On t :=
  ⟨fun _ _ h => st (hA.1 h), fun _ _ h => st (hA.2 h)⟩

lemma hmat_on_add {A B : HMat ℕ} {s : Finset ℕ} (hA : A.On s) (hB : B.On s) : (A + B).On s := by
  refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
  · change A i j + B i j ≠ 0 at hij
    by_cases h1 : A i j = 0
    · rw [h1, zero_add] at hij; exact hB.1 hij
    · exact hA.1 h1
  · change A i j + B i j ≠ 0 at hij
    by_cases h1 : A i j = 0
    · rw [h1, zero_add] at hij; exact hB.2 hij
    · exact hA.2 h1

lemma HMat.posDef_detP_pos {ι : Type} [Finite ι] {A : HMat ι} (h : A.PosDef) :
    0 < A.detP := by
  rw [h.detP_eq]
  unfold HMat.det QMat.gdet
  apply Real.sqrt_pos.mpr
  apply Real.sqrt_pos.mpr
  apply abs_pos.mpr
  intro hdet
  have hker : LinearMap.ker (QMat.colMap A.mat) ≠ ⊥ := by
    intro hb
    have hinj : Function.Injective (QMat.colMap A.mat) := LinearMap.ker_eq_bot.mp hb
    have hbij : Function.Bijective (QMat.colMap A.mat) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hu : IsUnit (LinearMap.det (QMat.colMap A.mat)) :=
      (LinearMap.isUnit_iff_isUnit_det _).mp
        ((Module.End.isUnit_iff _).mpr hbij)
    exact hu.ne_zero hdet
  obtain ⟨x, hxker, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hAx : A.mat * x = 0 := LinearMap.mem_ker.mp hxker
  have hq : A.quad x = 0 := by
    unfold HMat.quad
    rw [QMat.mul_assoc, hAx, QMat.mul_zero, QMat.tr_zero]
  exact (h hxne).ne' hq

lemma HMat.diagId_insert {s : Finset ℕ} {j : ℕ} (hj : j ∉ s) :
    HMat.diagId (insert j s) = HMat.diagId s + (QMat.unitRow j).sq := by
  apply HMat.ext
  apply QMat.ext
  intro a b
  change QMat.diagId (insert j s) a b = QMat.diagId s a b + ((QMat.unitRow j).adj * QMat.unitRow j) a b
  rw [QMat.diagId_apply, QMat.diagId_apply, QMat.mul_apply_fintype, Fintype.sum_unique,
    QMat.adj_apply, QMat.unitRow_apply, QMat.unitRow_apply]
  by_cases hab : a = b
  · subst hab
    by_cases haj : a = j
    · subst haj; simp [hj]
    · by_cases has : a ∈ s <;> simp [haj, has, Ne.symm haj]
  · simp [hab, Ne.symm hab]
    by_cases h1 : a = j
    · subst h1; simp [Ne.symm hab]
    · simp [h1]

lemma HMat.thin_insert {s : Finset ℕ} {j : ℕ} (hj : j ∉ s) (i : ℕ) :
    thin (insert j s) i = thin s i + eps i • (QMat.unitRow j).sq := by
  unfold thin
  rw [HMat.diagId_insert hj, smul_add]

lemma HMat.quad_nonneg_of_posDef {ι : Type} [Finite ι] {A : HMat ι} (h : A.PosDef) (x : QCol ι) :
    0 ≤ A.quad x := by
  by_cases hx : x = 0
  · subst hx; unfold HMat.quad; rw [QMat.mul_zero, QMat.tr_zero]
  · exact (h hx).le

private lemma quad_unitRow_sq {j : ℕ} (w : QCol ℕ) :
    ((QMat.unitRow j).sq).quad w = ((star (w j ()) * w j ()).re) := by
  unfold HMat.quad
  have h1 : w.adj * ((QMat.unitRow j).adj * QMat.unitRow j) * w =
      (QMat.unitRow j * w).adj * (QMat.unitRow j * w) := by
    rw [← QMat.mul_assoc w.adj, ← QMat.adj_mul, QMat.mul_assoc]
  rw [HMat.mat_sq, h1]
  have h2 : (QMat.unitRow j * w) () () = w j () := by
    rw [QMat.unitRow_mul_apply]
  have h3 : (QMat.unitRow j * w).adj * (QMat.unitRow j * w) =
      QMat.scalar (star (w j ()) * w j ()) := by
    apply QMat.ext
    rintro ⟨⟩ ⟨⟩
    rw [QMat.mul_apply_fintype, Fintype.sum_unique, QMat.adj_apply, h2]
    rfl
  rw [h3, QMat.tr_scalar]

private lemma quad_restr_eq_sum {s : Finset ℕ} (M : HMat ℕ) (v : QCol s) :
    (M.restr s).quad v = M.quad ((QMat.pick s).adj * v) := by
  unfold HMat.quad
  rw [HMat.restr_eq, HMat.mat_push, QMat.adj_mul, QMat.adj_adj]
  simp only [QMat.mul_assoc]

private lemma quad_eq_of_on {M : HMat ℕ} {s : Finset ℕ} (hM : M.On s) (w₁ w₂ : QCol ℕ)
    (heq : ∀ k ∈ s, w₁ k () = w₂ k ()) : M.quad w₁ = M.quad w₂ := by
  have hprod : QMat.diagId s * w₁ = QMat.diagId s * w₂ := by
    apply QMat.ext
    intro k u
    cases u
    change ∑ᶠ m : ℕ, QMat.diagId s k m * w₁ m () = ∑ᶠ m : ℕ, QMat.diagId s k m * w₂ m ()
    refine finsum_congr fun m => ?_
    rw [QMat.diagId_apply]
    by_cases hkm : k ∈ s ∧ k = m
    · rcases hkm with ⟨hks, rfl⟩
      rw [if_pos ⟨hks, rfl⟩, heq k hks]
    · rw [if_neg hkm, zero_mul, zero_mul]
  unfold HMat.quad
  have hM' : M.mat = (QMat.diagId s).adj * M.mat * QMat.diagId s := by
    rw [QMat.adj_diagId, hM.1.diagId_mul, hM.2.mul_diagId]
  rw [hM']
  have hlhs : w₁.adj * ((QMat.diagId s).adj * M.mat * QMat.diagId s) * w₁ =
      (QMat.diagId s * w₁).adj * M.mat * (QMat.diagId s * w₁) := by
    rw [QMat.adj_mul]; simp only [QMat.mul_assoc]
  have hrhs : w₂.adj * ((QMat.diagId s).adj * M.mat * QMat.diagId s) * w₂ =
      (QMat.diagId s * w₂).adj * M.mat * (QMat.diagId s * w₂) := by
    rw [QMat.adj_mul]; simp only [QMat.mul_assoc]
  rw [hlhs, hrhs, hprod]

private lemma detP_thin_add_on {l p : Finset ℕ} (hlp : Disjoint l p) {B : HMat ℕ}
    (hB : B.On p) (i : ℕ) :
    ((thin l i + B).restr (l ∪ p)).detP = (eps i) ^ l.card * (B.restr p).detP := by
  induction l using Finset.induction with
  | empty =>
    have h0 : thin ∅ i = 0 := by
      unfold thin
      have : HMat.diagId (∅ : Finset ℕ) = 0 := by
        apply HMat.ext; apply QMat.ext; intro a b; simp [QMat.diagId_apply]
      rw [this, smul_zero]
    rw [h0, zero_add, Finset.empty_union, Finset.card_empty, pow_zero, one_mul]
  | insert j s hjs ih =>
    have hjp : j ∉ p := Finset.disjoint_left.mp hlp (Finset.mem_insert_self j s)
    have hsp : Disjoint s p := hlp.mono_left (Finset.subset_insert j s)
    have hih := ih hsp
    let M : HMat ℕ := thin s i + B
    let sp : Finset ℕ := s ∪ p
    let S : Finset ℕ := insert j s ∪ p
    have hjS : j ∈ S := Finset.mem_union_left p (Finset.mem_insert_self j s)
    have hSerase : S.erase j = sp := by
      ext k
      simp only [S, sp, Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
      by_cases hkj : k = j
      · subst hkj; simp [hjs, hjp]
      · simp [hkj]
    have hthin_eq : thin (insert j s) i + B = M + eps i • (QMat.unitRow j).sq := by
      rw [HMat.thin_insert hjs i]; dsimp only [M]; abel
    rw [hthin_eq, Finset.card_insert_of_notMem hjs, pow_succ]
    obtain ⟨a, ha⟩ := Conjectures.Bsd.WaveeP347DiagonalChartRefl.coord_profile_det hjS M
    change ((M + eps i • (QMat.unitRow j).sq).restr S).detP = _
    rw [ha (eps i), hSerase]
    by_cases hM0 : (M.restr sp).detP = 0
    · rw [hM0, zero_mul]
      rw [hM0] at hih
      have hB0 : (B.restr p).detP = 0 := by
        rcases mul_eq_zero.mp hih.symm with hpow | hB0
        · exact ((pow_pos (eps_pos i) s.card).ne' hpow).elim
        · exact hB0
      rw [hB0, mul_zero]
    · have hMpos : 0 < (M.restr sp).detP := lt_of_le_of_ne (HMat.detP_nonneg _) (Ne.symm hM0)
      have hMpd : (M.restr sp).PosDef := by
        by_contra hnot
        exact hM0 (HMat.detP_of_not_posDef hnot)
      have hM_on : M.On sp :=
        hmat_on_add (hmat_on_mono Finset.subset_union_left (WallDom.valid_thin s i).1)
          (hmat_on_mono Finset.subset_union_right hB)
      have ha_le : a ≤ 0 := by
        have hnot_pd : ¬ (M.restr S).PosDef := by
          intro hpd
          let ej : QCol S := QMat.unitCol ⟨j, hjS⟩
          have hej : ej ≠ 0 := by
            intro h0
            have := congrFun (congrFun (congrArg QMat.toMatrix h0) ⟨j, hjS⟩) ()
            simp [ej, QMat.unitCol_apply] at this
          have hq := hpd hej
          rw [quad_restr_eq_sum] at hq
          have hpick : ∀ k ∈ sp, ((QMat.pick S).adj * ej) k () = (0 : QCol ℕ) k () := by
            intro k hk
            have hkj : k ≠ j := fun h => by
              subst h; rcases Finset.mem_union.mp hk with h1 | h1
              · exact hjs h1
              · exact hjp h1
            rw [QMat.mul_apply_fintype]
            refine Finset.sum_eq_zero fun m _ => ?_
            change star (QMat.pick S m k) * ej m () = 0
            by_cases hm : m = ⟨j, hjS⟩
            · subst hm
              have : QMat.pick S ⟨j, hjS⟩ k = 0 := by
                simp [QMat.pick, QMat.select_apply, hkj.symm]
              rw [this, star_zero, zero_mul]
            · simp [ej, QMat.unitCol_apply, hm]
          rw [quad_eq_of_on hM_on _ 0 hpick] at hq
          unfold HMat.quad at hq
          rw [QMat.mul_zero, QMat.tr_zero] at hq
          exact lt_irrefl 0 hq
        have hdet0 := HMat.detP_of_not_posDef hnot_pd
        have h0 := ha 0
        rw [zero_smul, add_zero, hSerase, hdet0, add_zero] at h0
        have hm0 : max a 0 = 0 := by
          rcases mul_eq_zero.mp h0.symm with h1 | h2
          · exact (hMpos.ne' h1).elim
          · exact h2
        exact le_max_left a 0 |>.trans hm0.le
      have ha_ge : 0 ≤ a := by
        by_contra hlt
        push_neg at hlt
        let t : ℝ := -a / 2
        have ht : 0 < t := by dsimp only [t]; linarith
        have hpd_t : ((M + t • (QMat.unitRow j).sq).restr S).PosDef := by
          intro v hv
          rw [quad_restr_eq_sum, HMat.add_quad, HMat.smul_quad]
          let w : QCol ℕ := (QMat.pick S).adj * v
          have hw_val : ∀ k (hk : k ∈ S), w k () = v ⟨k, hk⟩ () := by
            intro k hk
            change ((QMat.pick S).adj * v) k () = v ⟨k, hk⟩ ()
            rw [QMat.mul_apply_fintype]
            rw [Finset.sum_eq_single ⟨k, hk⟩]
            · simp [QMat.adj_apply, QMat.pick, QMat.select_apply]
            · intro m _ hm
              have hmk : (m : ℕ) ≠ k := fun h => hm (Subtype.ext h)
              simp [QMat.adj_apply, QMat.pick, QMat.select_apply, hmk]
            · intro h; exact (h (Finset.mem_univ _)).elim
          let v' : QCol sp := QMat.ofMatrix (Matrix.of fun k _ =>
            v ⟨k.1, Finset.mem_union.mpr (by
              rcases Finset.mem_union.mp k.2 with h1 | h1
              · exact Or.inl (Finset.mem_insert_of_mem h1)
              · exact Or.inr h1)⟩ ())
          have hMq : M.quad w = (M.restr sp).quad v' := by
            rw [quad_restr_eq_sum]
            apply quad_eq_of_on hM_on
            intro k hk
            have hkS : k ∈ S := by
              rcases Finset.mem_union.mp hk with h1 | h1
              · exact Finset.mem_union_left p (Finset.mem_insert_of_mem h1)
              · exact Finset.mem_union_right _ h1
            rw [hw_val k hkS]
            change v ⟨k, hkS⟩ () = ((QMat.pick sp).adj * v') k ()
            rw [QMat.mul_apply_fintype, Finset.sum_eq_single ⟨k, hk⟩]
            · simp [QMat.adj_apply, QMat.pick, QMat.select_apply, v']
            · intro m _ hm
              have hmk : (m : ℕ) ≠ k := fun h => hm (Subtype.ext h)
              simp [QMat.adj_apply, QMat.pick, QMat.select_apply, hmk]
            · intro h; exact (h (Finset.mem_univ _)).elim
          have hqM_nn : 0 ≤ M.quad w := by
            rw [hMq]; exact HMat.quad_nonneg_of_posDef hMpd v'
          let q0 : ℍ := v ⟨j, hjS⟩ ()
          have hsq_eq : ((QMat.unitRow j).sq).quad w =
              q0.re ^ 2 + q0.imI ^ 2 + q0.imJ ^ 2 + q0.imK ^ 2 := by
            rw [quad_unitRow_sq, hw_val j hjS]
            change (star q0 * q0).re = _
            simp [Quaternion.re_mul, sq]
          have hsq_nn : 0 ≤ ((QMat.unitRow j).sq).quad w := by
            rw [hsq_eq]; positivity
          by_cases hvj : q0 = 0
          · have hv' : v' ≠ 0 := by
              intro h0
              apply hv
              apply QMat.ext
              intro k u
              cases u
              by_cases hkj : k.1 = j
              · have hk_eq : k = ⟨j, hjS⟩ := Subtype.ext hkj
                rw [hk_eq]; exact hvj
              · have hksp : k.1 ∈ sp := by
                  rw [← hSerase]; exact Finset.mem_erase.mpr ⟨hkj, k.2⟩
                have := congrFun (congrFun (congrArg QMat.toMatrix h0) ⟨k.1, hksp⟩) ()
                simpa [v'] using this
            have hMpos' : 0 < M.quad w := by rw [hMq]; exact hMpd hv'
            nlinarith
          · have hsq_pos : 0 < ((QMat.unitRow j).sq).quad w := by
              rw [hsq_eq]
              have hne : ¬ (q0.re = 0 ∧ q0.imI = 0 ∧ q0.imJ = 0 ∧ q0.imK = 0) := by
                rintro ⟨h1, h2, h3, h4⟩
                apply hvj
                ext <;> assumption
              by_contra hle
              push_neg at hle
              have s1 := sq_nonneg q0.re
              have s2 := sq_nonneg q0.imI
              have s3 := sq_nonneg q0.imJ
              have s4 := sq_nonneg q0.imK
              have h1 : q0.re ^ 2 = 0 := by linarith
              have h2 : q0.imI ^ 2 = 0 := by linarith
              have h3 : q0.imJ ^ 2 = 0 := by linarith
              have h4 : q0.imK ^ 2 = 0 := by linarith
              exact hne ⟨sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2,
                sq_eq_zero_iff.mp h3, sq_eq_zero_iff.mp h4⟩
            nlinarith
        have hpos_t := HMat.posDef_detP_pos hpd_t
        rw [ha t, hSerase] at hpos_t
        have hmax_pos : 0 < max (a + t) 0 := pos_of_mul_pos_right hpos_t hMpos.le
        have : a + t ≤ 0 := by dsimp only [t]; linarith
        rw [max_eq_right this] at hmax_pos
        exact lt_irrefl 0 hmax_pos
      have ha0 : a = 0 := le_antisymm ha_le ha_ge
      rw [ha0, zero_add, max_eq_left (eps_pos i).le, hih]
      ring

lemma scale_mul_detP_thin_add {l p : Finset ℕ} (hlp : Disjoint l p) {B : HMat ℕ}
    (hB : B.On p) (i : ℕ) :
    scale l i * ((thin l i + B).restr (l ∪ p)).detP = (B.restr p).detP := by
  rw [detP_thin_add_on hlp hB i, scale, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero l.card (eps_pos i).ne'), one_mul]

/-! ## 2. Cheap-wall directions (`C06/Diagonal/Cheap.lean`) -/

abbrev Widths := ℕ → HMat ℕ

structure Leg (g : Chart) where
  v : ℕ → QRow ℕ
  k : ℕ
  mem : k ∈ g.r
  ray (i) : (WallDom.rat (g.l ∪ g.r)).Ray (v i)
  collapse (i) : v i * g.fold = QMat.unitRow k
  fee : HMat ℕ →+ ℚ

namespace Leg

variable {g : Chart} {p : Finset ℕ} (a : Leg g) {t : ℚ}

def wall (t : ℚ) (i : ℕ) : Wall ℤ := ⟨a.v i, 0, (t : ℝ) * eps i⟩

theorem step (hp : g.Scope p) (ht : 0 ≤ t) (i : ℕ) :
    (WallDom.rat (g.l ∪ p)).Step (a.wall t i) :=
  ⟨WallDom.ray_mono (Finset.union_subset_union_right hp.lower) (a.ray i),
    (RatReal.cast t).mul (eps_rat i), mul_nonneg (by exact_mod_cast ht) (eps_pos i).le⟩

theorem same (t u : ℚ) (i : ℕ) : (a.wall t i).Same (a.wall u i) := ⟨rfl, rfl⟩

theorem wall_add (t u : ℚ) (i : ℕ) : a.wall (t + u) i = a.wall t i + a.wall u i := by
  change (⟨a.v i, 0, ((t + u : ℚ) : ℝ) * eps i⟩ : Wall ℤ) =
    ⟨a.v i, 0, (t : ℝ) * eps i + (u : ℝ) * eps i⟩
  simp [add_mul]

theorem wall_zero (i : ℕ) : (a.wall 0 i).t = 0 := by simp [wall]

def degree : ℚ →+ Widths where
  toFun t i := (a.wall t i).wt
  map_zero' := funext fun i => wall_wt_zero (a.wall_zero i)
  map_add' t u := funext fun i => by rw [wall_add]; exact wall_wt_add rfl

theorem degree_apply (t : ℚ) (i : ℕ) :
    a.degree t i = ((t : ℝ) * eps i) • (a.v i).sq := rfl

theorem degree_fold (t : ℚ) (i : ℕ) :
    (a.degree t i).pull g.fold = ((t : ℝ) * eps i) • (QMat.unitRow a.k).sq := by
  rw [degree_apply, HMat.smul_pull, ← QMat.sq_mul, collapse]

end Leg

def weight {g : Chart} (l : List (Leg g)) (H : HMat ℕ) : Widths :=
  (l.map fun a => a.degree (a.fee H)).sum

@[simp] theorem weight_nil {g : Chart} (H : HMat ℕ) : weight ([] : List (Leg g)) H = 0 := rfl

@[simp] theorem weight_cons {g : Chart} (a : Leg g) (l : List (Leg g)) (H : HMat ℕ) :
    weight (a :: l) H = a.degree (a.fee H) + weight l H := by simp [weight]

@[simp] theorem weight_append {g : Chart} (l m : List (Leg g)) (H : HMat ℕ) :
    weight (l ++ m) H = weight l H + weight m H := by simp [weight]

section ChartProgram

variable {g : Chart}

private def chartHalf (g : Chart) : QMat ℕ ℕ := (2 : ℝ)⁻¹ • (QMat.diagId g.r + g.P)

private def chartDiff (g : Chart) : QMat ℕ ℕ := QMat.diagId g.r - g.P

private def chartCross (g : Chart) (A : QMat ℕ ℕ) : QMat ℕ ℕ :=
  let M := (chartHalf g).adj * A * chartDiff g
  M + M.adj

private def Paid (g : Chart) (M : HMat ℕ → QMat ℕ ℕ) : Prop :=
  ∃ l : List (Leg g), ∀ ⦃H⦄, (WallDom.rat g.r).Valid H → ∀ i, (weight l H i).mat = chartCross g (M H)

private lemma Paid.zero : Paid g (fun _ => 0) :=
  ⟨[], fun _ _ _ => by simp [chartCross]⟩

private lemma Paid.add {M N : HMat ℕ → QMat ℕ ℕ}
    (h : Paid g M) (k : Paid g N) : Paid g (fun H => M H + N H) := by
  obtain ⟨l, h⟩ := h
  obtain ⟨m, k⟩ := k
  refine ⟨l ++ m, fun H hv i => ?_⟩
  rw [weight_append, Pi.add_apply, HMat.mat_add, h hv, k hv]
  dsimp only [chartCross]
  rw [QMat.mul_add, QMat.add_mul, QMat.adj_add]
  abel

private lemma Paid.sum {s : Finset ℕ} {M : ℕ → HMat ℕ → QMat ℕ ℕ}
    (h : ∀ i ∈ s, Paid g (M i)) : Paid g (fun H => ∑ i ∈ s, M i H) := by
  induction s using Finset.induction with
  | empty => simpa using Paid.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma diagFee (j k : ℕ) :
    ∃ f : HMat ℕ →+ ℚ, ∀ ⦃H⦄, (WallDom.rat g.r).Valid H →
      QMat.unitRow j * H.mat * (QMat.unitRow k).adj = (f H : ℝ) • (1 : QMat Unit Unit) := by
  let coe := Algebra.linearMap ℚ ℍ
  have c (q : ℚ) : coe q = (q : ℍ) := by simp [coe]
  obtain ⟨π, hπ⟩ := coe.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot_of_injective (by intro q t; simp [c]))
  refine ⟨⟨⟨fun H => π (H j k), by simp⟩, fun H K => map_add π _ _⟩, ?_⟩
  intro H hv
  obtain ⟨q, hq⟩ := SeedC04.mem_qRat.mp (hv.2 j k)
  change _ = (π (H j k) : ℝ) • _
  apply QMat.ext; rintro ⟨⟩ ⟨⟩
  simp only [QMat.adj_unitRow, QMat.mul_unitCol_apply, QMat.unitRow_mul_apply, QMat.smul_apply,
    QMat.one_apply, ↓reduceIte]
  rw [← hq, ← c, ← LinearMap.comp_apply, hπ, c]
  simp [Algebra.smul_def]

private lemma entriesIn_diagId_qRat (s : Finset ℕ) : (QMat.diagId s).EntriesIn qRat := by
  intro a b
  rw [QMat.diagId_apply]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

private lemma entriesIn_sub_qRat {ι κ : Type} {A B : QMat ι κ}
    (hA : A.EntriesIn qRat) (hB : B.EntriesIn qRat) : (A - B).EntriesIn qRat :=
  fun i j => sub_mem (hA i j) (hB i j)

private lemma entriesIn_add_qRat {ι κ : Type} {A B : QMat ι κ}
    (hA : A.EntriesIn qRat) (hB : B.EntriesIn qRat) : (A + B).EntriesIn qRat :=
  fun i j => add_mem (hA i j) (hB i j)

private lemma entriesIn_smul_qRat {ι κ : Type} {A : QMat ι κ} {t : ℝ}
    (hA : A.EntriesIn qRat) (ht : RatReal t) : (t • A).EntriesIn qRat := by
  obtain ⟨r, rfl⟩ := ht
  intro i j
  change (r : ℝ) • A i j ∈ qRat
  rw [← Quaternion.coe_mul_eq_smul]
  exact mul_mem (qrat_of_rat r) (hA i j)

private lemma cols_add_finset {ι κ : Type} {s : Finset κ} {A B : QMat ι κ}
    (hA : A.Cols s) (hB : B.Cols s) : (A + B).Cols s := by
  intro i j hij
  change A i j + B i j ≠ 0 at hij
  by_cases h1 : A i j = 0
  · rw [h1, zero_add] at hij; exact hB hij
  · exact hA h1

private lemma cols_sub_finset {ι κ : Type} {s : Finset κ} {A B : QMat ι κ}
    (hA : A.Cols s) (hB : B.Cols s) : (A - B).Cols s := by
  intro i j hij
  change A i j - B i j ≠ 0 at hij
  by_cases h1 : A i j = 0
  · rw [h1, zero_sub] at hij; exact hB (neg_ne_zero.mp hij)
  · exact hA h1

private lemma cols_smul_finset {ι κ : Type} {s : Finset κ} {A : QMat ι κ} (t : ℝ)
    (hA : A.Cols s) : (t • A).Cols s := by
  intro i j hij
  change t • A i j ≠ 0 at hij
  exact hA fun h0 => hij (by rw [h0, smul_zero])

private lemma mkLeg {j k : ℕ} (hj : j ∈ g.r) (hk : k ∈ g.r)
    (f : HMat ℕ →+ ℚ) (t : ℕ → ℝ) (ht : ∀ i, RatReal (t i)) :
    ∃ a : Leg g, a.fee = f ∧
      ∀ i, a.v i = QMat.unitRow j * chartHalf g + t i • (QMat.unitRow k * chartDiff g) := by
  let v : ℕ → QRow ℕ := fun i => QMat.unitRow j * chartHalf g + t i • (QMat.unitRow k * chartDiff g)
  have d := QMat.cols_diagId g.r
  have r := WallDom.ray_unitRow hj
  have cl (i : ℕ) : v i * g.fold = QMat.unitRow j := by
    dsimp only [v, chartHalf, chartDiff]
    have h1 : QMat.diagId g.r * g.fold = QMat.diagId g.r := g.mul_fold (d.mono g.sub)
    have h2 : g.P * g.fold = QMat.diagId g.r := g.p_mul_fold
    have h3 : (QMat.unitRow j * ((2 : ℝ)⁻¹ • (QMat.diagId g.r + g.P))) * g.fold = QMat.unitRow j := by
      rw [QMat.mul_smul, QMat.smul_mul, QMat.mul_assoc, QMat.add_mul, h1, h2,
        QMat.mul_add, r.1.mul_diagId, ← two_smul ℝ (QMat.unitRow j), smul_smul]
      norm_num
    have h4 : (QMat.unitRow k * (QMat.diagId g.r - g.P)) * g.fold = 0 := by
      rw [QMat.mul_assoc, QMat.sub_mul, h1, h2, sub_self, QMat.mul_zero]
    rw [QMat.add_mul, QMat.smul_mul, h3, h4, smul_zero, add_zero]
  refine ⟨⟨v, j, hj, fun i => ⟨?_, ?_, ?_⟩, cl, f⟩, rfl, fun _ => rfl⟩
  · have h := g.cols.mono (Finset.subset_union_left (s₂ := g.r))
    have d' := d.mono (Finset.subset_union_right (s₁ := g.l))
    exact cols_add_finset ((cols_smul_finset _ (cols_add_finset d' h)).mul _)
      (cols_smul_finset _ ((cols_sub_finset d' h).mul _))
  · have e := entriesIn_diagId_qRat g.r
    have hhalf : (2 : ℝ)⁻¹ = ((2⁻¹ : ℚ) : ℝ) := by norm_num
    have hrat2 : RatReal (2 : ℝ)⁻¹ := ⟨2⁻¹, hhalf.symm⟩
    exact entriesIn_add_qRat
      (r.2.1.mul (entriesIn_smul_qRat (entriesIn_add_qRat e g.rat) hrat2))
      (entriesIn_smul_qRat ((WallDom.ray_unitRow hk).2.1.mul (entriesIn_sub_qRat e g.rat)) (ht i))
  · exact fun hz => r.2.2 (by rw [← cl i, hz, QMat.zero_mul])

private lemma corner {j k : ℕ} (hj : j ∈ g.r) (hk : k ∈ g.r) :
    Paid g (fun H => ((QMat.unitRow j).adj * QMat.unitRow j) * H.mat *
      ((QMat.unitRow k).adj * QMat.unitRow k)) := by
  obtain ⟨f, hf⟩ := diagFee (g := g) j k
  have hrat_t (i : ℕ) : RatReal ((2 : ℝ)⁻¹ * (eps i)⁻¹) := by
    have h2 : RatReal (2 : ℝ)⁻¹ := ⟨2⁻¹, by norm_num⟩
    have he : RatReal (eps i)⁻¹ := by
      unfold eps; rw [inv_inv]
      exact ⟨(i + 1 : ℚ), by push_cast; rfl⟩
    exact h2.mul he
  obtain ⟨a, ea, ha⟩ := mkLeg hj hk f (fun i => (2 : ℝ)⁻¹ * (eps i)⁻¹) hrat_t
  obtain ⟨b, eb, hb⟩ := mkLeg hj hk (-f) (fun i => -((2 : ℝ)⁻¹ * (eps i)⁻¹))
    (fun i => (hrat_t i).neg)
  refine ⟨[a, b], fun H hv i => ?_⟩
  simp only [weight_cons, weight_nil, add_zero, Pi.add_apply, Leg.degree_apply, ea, eb, ha, hb,
    AddMonoidHom.neg_apply, Rat.cast_neg, chartCross, HMat.mat_add, HMat.mat_smul, HMat.mat_sq]
  set u : QRow ℕ := QMat.unitRow j * chartHalf g
  set w : QRow ℕ := QMat.unitRow k * chartDiff g
  set t : ℝ := (2 : ℝ)⁻¹ * (eps i)⁻¹
  set c : ℝ := (f H : ℝ)
  have hsq1 : (u + t • w).adj * (u + t • w) =
      u.adj * u + t • (u.adj * w + w.adj * u) + (t * t) • (w.adj * w) := by
    rw [QMat.adj_add, QMat.adj_smul, QMat.add_mul, QMat.mul_add, QMat.mul_add,
      QMat.mul_smul, QMat.smul_mul, QMat.smul_mul, QMat.mul_smul, smul_add, smul_smul]
    abel
  have hsq2 : (u + (-t) • w).adj * (u + (-t) • w) =
      u.adj * u + (-t) • (u.adj * w + w.adj * u) + (t * t) • (w.adj * w) := by
    rw [QMat.adj_add, QMat.adj_smul, QMat.add_mul, QMat.mul_add, QMat.mul_add,
      QMat.mul_smul, QMat.smul_mul, QMat.smul_mul, QMat.mul_smul, smul_add, smul_smul,
      neg_mul_neg]
    abel
  have hlhs : (c * eps i) • ((u + t • w).adj * (u + t • w)) +
      (-c * eps i) • ((u + (-t) • w).adj * (u + (-t) • w)) = c • (u.adj * w + w.adj * u) := by
    rw [hsq1, hsq2, neg_mul, neg_smul, ← sub_eq_add_neg, ← smul_sub]
    have hsub : (u.adj * u + t • (u.adj * w + w.adj * u) + (t * t) • (w.adj * w)) -
        (u.adj * u + (-t) • (u.adj * w + w.adj * u) + (t * t) • (w.adj * w)) =
        (2 * t) • (u.adj * w + w.adj * u) := by
      rw [neg_smul, two_mul, add_smul]; abel
    rw [hsub, smul_smul]
    have hcoeff : c * eps i * (2 * t) = c := by
      dsimp only [t]
      have he : eps i ≠ 0 := (eps_pos i).ne'
      field_simp
    rw [hcoeff]
  have hrhs_M : (chartHalf g).adj * (((QMat.unitRow j).adj * QMat.unitRow j) * H.mat *
      ((QMat.unitRow k).adj * QMat.unitRow k)) * chartDiff g = c • (u.adj * w) := by
    have h1 : (chartHalf g).adj * (((QMat.unitRow j).adj * QMat.unitRow j) * H.mat *
        ((QMat.unitRow k).adj * QMat.unitRow k)) * chartDiff g =
        u.adj * (QMat.unitRow j * H.mat * (QMat.unitRow k).adj) * w := by
      dsimp only [u, w]
      rw [QMat.adj_mul]
      simp only [QMat.mul_assoc]
    rw [h1, hf hv, QMat.mul_smul, QMat.smul_mul, QMat.mul_one]
  rw [hlhs, hrhs_M, QMat.adj_smul, QMat.adj_mul u.adj w, QMat.adj_adj, smul_add]

private lemma qmat_sum_mul {ι κ γ α : Type} (s : Finset α) (f : α → QMat ι κ) (B : QMat κ γ) :
    (∑ a ∈ s, f a) * B = ∑ a ∈ s, f a * B := by
  induction s using Finset.induction with
  | empty => simp [QMat.zero_mul]
  | insert a s ha ih => simp only [Finset.sum_insert ha, QMat.add_mul, ih]

private lemma qmat_mul_sum {ι κ γ α : Type} (A : QMat ι κ) (s : Finset α) (f : α → QMat κ γ) :
    A * (∑ a ∈ s, f a) = ∑ a ∈ s, A * f a := by
  induction s using Finset.induction with
  | empty => simp [QMat.mul_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, QMat.mul_add, ih]

private lemma qmat_diagId_eq_sum (s : Finset ℕ) :
    QMat.diagId s = ∑ i ∈ s, (QMat.unitRow i).adj * QMat.unitRow i := by
  apply QMat.ext
  intro a b
  rw [QMat.diagId_apply, QMat.sum_apply]
  by_cases hab : a = b
  · subst hab
    by_cases has : a ∈ s
    · rw [if_pos ⟨has, rfl⟩, Finset.sum_eq_single a]
      · simp [QMat.mul_apply_fintype, QMat.unitCol_apply, QMat.unitRow_apply]
      · intro k _ hka
        simp [QMat.mul_apply_fintype, QMat.adj_apply, QMat.unitRow_apply, hka, Ne.symm hka]
      · intro h; exact (h has).elim
    · rw [if_neg (by simp [has])]
      refine (Finset.sum_eq_zero fun k hk => ?_).symm
      have hka : k ≠ a := fun h => has (h ▸ hk)
      simp [QMat.mul_apply_fintype, QMat.adj_apply, QMat.unitRow_apply, hka, Ne.symm hka]
  · rw [if_neg (by simp [hab])]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    simp only [QMat.mul_apply_fintype, Fintype.sum_unique, QMat.adj_apply, QMat.unitRow_apply]
    by_cases h1 : a = k
    · subst h1; simp [hab, Ne.symm hab]
    · simp [h1]

theorem chart_exists_list (g : Chart) :
    ∃ l : List (Leg g), ∀ ⦃H⦄, (WallDom.rat g.r).Valid H → ∀ i, weight l H i = H - H.pull g.P := by
  have h : Paid g (fun H => QMat.diagId g.r * H.mat * QMat.diagId g.r) := by
    have heq : (fun H : HMat ℕ => QMat.diagId g.r * H.mat * QMat.diagId g.r) =
        fun H => ∑ k ∈ g.r, ∑ j ∈ g.r,
          ((QMat.unitRow j).adj * QMat.unitRow j) * H.mat *
            ((QMat.unitRow k).adj * QMat.unitRow k) := by
      funext H
      conv_lhs => rw [qmat_diagId_eq_sum g.r]
      rw [qmat_sum_mul, qmat_mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [qmat_sum_mul]
    rw [heq]
    exact Paid.sum fun k hk => Paid.sum fun j hj => corner hj hk
  obtain ⟨l, hl⟩ := h
  refine ⟨l, fun H hv i => HMat.ext ?_⟩
  have dr : QMat.diagId g.r * H.mat = H.mat := hv.1.1.diagId_mul
  have dc : H.mat * QMat.diagId g.r = H.mat := hv.1.2.mul_diagId
  rw [hl hv i]
  dsimp only
  rw [dr, dc, HMat.mat_sub, HMat.mat_pull]
  dsimp only [chartCross, chartHalf, chartDiff]
  have hM : ((2 : ℝ)⁻¹ • (QMat.diagId g.r + g.P)).adj * H.mat * (QMat.diagId g.r - g.P) =
      (2 : ℝ)⁻¹ • (H.mat - H.mat * g.P + g.P.adj * H.mat - g.P.adj * H.mat * g.P) := by
    rw [QMat.adj_smul, QMat.adj_add, QMat.adj_diagId, QMat.smul_mul, QMat.smul_mul,
      QMat.add_mul, dr, QMat.add_mul, QMat.mul_sub, dc, QMat.mul_sub,
      QMat.mul_assoc g.P.adj, dc, QMat.mul_assoc g.P.adj]
    abel
  have hMadj : (((2 : ℝ)⁻¹ • (QMat.diagId g.r + g.P)).adj * H.mat * (QMat.diagId g.r - g.P)).adj =
      (2 : ℝ)⁻¹ • (H.mat - g.P.adj * H.mat + H.mat * g.P - g.P.adj * H.mat * g.P) := by
    rw [hM, QMat.adj_smul, QMat.adj_sub, QMat.adj_add, QMat.adj_sub,
      QMat.adj_mul, QMat.adj_mul, QMat.adj_mul, QMat.adj_mul, QMat.adj_adj, H.adj_mat,
      QMat.mul_assoc g.P.adj]
  rw [hMadj, hM, ← smul_add]
  have hsum : (H.mat - H.mat * g.P + g.P.adj * H.mat - g.P.adj * H.mat * g.P) +
      (H.mat - g.P.adj * H.mat + H.mat * g.P - g.P.adj * H.mat * g.P) =
      (2 : ℝ) • (H.mat - g.P.adj * H.mat * g.P) := by
    rw [smul_sub, two_smul, two_smul]; abel
  rw [hsum, smul_smul]
  norm_num

def chartProgram (g : Chart) : List (Leg g) := (chart_exists_list g).choose

theorem chartProgram_weight (g : Chart) {H : HMat ℕ} (hv : (WallDom.rat g.r).Valid H) :
    weight (chartProgram g) H = fun _ => H - H.pull g.P :=
  funext ((chart_exists_list g).choose_spec hv)

end ChartProgram

end Conjectures.Bsd.DiagFirst
