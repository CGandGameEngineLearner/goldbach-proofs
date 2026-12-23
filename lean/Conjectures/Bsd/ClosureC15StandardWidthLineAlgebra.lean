import Conjectures.Bsd.ClosureExportTowerBridge.GeoB

noncomputable section
open Conjectures.Bsd.SeedEcTower Conjectures.Bsd.SeedEcTower.AG
open scoped Quaternion
open Finset
namespace WidthLineAlgebra

private lemma integralCoords {q : ℍ} {g : Prop} {a : Color} (h : q ∈ Color.intCoeff g a) :
    (∃ m : ℤ, (m:ℝ)=q.re) ∧ (∃ n : ℤ, (n:ℝ)=q.imI) := by
  have h' := Color.intCoeff_mono (h := True) (fun _ => trivial) a h
  have hq : q ∈ qIntI := by
    cases a
    · exact qInt_le qIntI h'
    · simpa using h'
  exact ⟨(mem_qIntI_iff.mp hq).1, (mem_qIntI_iff.mp hq).2.1⟩

private lemma reAdd {q r : ℍ} (h : ∃ m : ℤ, (m:ℝ)=r.re) :
    gaussRe (q+r) = gaussRe q + gaussRe r := by
  obtain ⟨m,hm⟩ := h
  simp only [gaussRe, Quaternion.re_add, ← hm, Int.floor_add_intCast, Int.floor_intCast]

private lemma imAdd {q r : ℍ} (h : ∃ m : ℤ, (m:ℝ)=r.imI) :
    gaussIm (q+r) = gaussIm q + gaussIm r := by
  obtain ⟨m,hm⟩ := h
  simp only [gaussIm, Quaternion.imI_add, ← hm, Int.floor_add_intCast, Int.floor_intCast]

private lemma reSub {q r : ℍ} (h : ∃ m : ℤ, (m:ℝ)=r.re) :
    gaussRe (q-r) = gaussRe q - gaussRe r := by
  obtain ⟨m,hm⟩ := h
  simp only [gaussRe, Quaternion.re_sub, ← hm, Int.floor_sub_intCast, Int.floor_intCast]

private lemma imSub {q r : ℍ} (h : ∃ m : ℤ, (m:ℝ)=r.imI) :
    gaussIm (q-r) = gaussIm q - gaussIm r := by
  obtain ⟨m,hm⟩ := h
  simp only [gaussIm, Quaternion.imI_sub, ← hm, Int.floor_sub_intCast, Int.floor_intCast]

section
variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A] (I : OptI A)
variable {ι : Type} (c : ι → Color)

private lemma zero_term {W : HMat ι} {i j : ι} (h : W i j = 0) :
    E.widthTerm I c W i j = 0 := by
  classical
  simp [Curve.widthTerm,Curve.cross,gaussRe,gaussIm,h]

private lemma term_add (W V : HMat ι) {g : Prop} (h : V.Standard g c) (i j : ι) :
    E.widthTerm I c (W+V) i j = E.widthTerm I c W i j + E.widthTerm I c V i j := by
  classical
  have hA : (W+V) i j = W i j + V i j := rfl
  by_cases e : i=j
  · simp only [Curve.widthTerm, ite_eq_left e, hA, reAdd (integralCoords (h.integral.mem i j)).1, add_zsmul]
  · have hh := integralCoords (h.offdiag e)
    simp only [Curve.widthTerm, ite_eq_right e, hA, smul_add, Curve.cross, reAdd hh.1, imAdd hh.2, add_zsmul]
    abel

private lemma term_sub (W V : HMat ι) {g : Prop} (h : V.Standard g c) (i j : ι) :
    E.widthTerm I c (W-V) i j = E.widthTerm I c W i j - E.widthTerm I c V i j := by
  classical
  have hA : (W-V) i j = W i j - V i j := rfl
  by_cases e : i=j
  · simp only [Curve.widthTerm, ite_eq_left e, hA, reSub (integralCoords (h.integral.mem i j)).1, sub_zsmul]; abel
  · have hh := integralCoords (h.offdiag e)
    simp only [Curve.widthTerm, ite_eq_right e, hA, smul_sub, Curve.cross, reSub hh.1, imSub hh.2, sub_zsmul]
    abel

private lemma width_on (W : HMat ι) (s : Finset ι) (h : W.On s) :
    E.width I c W = ∑ i ∈ s, ∑ j ∈ s, E.widthTerm I c W i j := by
  classical
  have hcol (i : ι) : ∑ᶠ j, E.widthTerm I c W i j =
      ∑ j ∈ s, E.widthTerm I c W i j := by
    apply finsum_eq_sum_of_support_subset
    intro j hj
    by_contra hn
    exact hj (zero_term E I c (by by_contra hz; exact hn (h.2 hz)))
  unfold Curve.width
  simp_rw [hcol]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra hn
  apply hi
  apply sum_eq_zero
  intro j _
  exact zero_term E I c (by by_contra hz; exact hn (h.1 hz))

private lemma width_zero : E.width I c (0 : HMat ι) = 0 := by
  have h : (0 : HMat ι).On ∅ := ⟨fun _ _ hz => (hz rfl).elim, fun _ _ hz => (hz rfl).elim⟩
  rw [width_on E I c _ _ h, Finset.sum_empty]

private lemma support_union (W V : HMat ι) :
    ∃ s : Finset ι, W.On s ∧ V.On s ∧ (W+V).On s ∧ (W-V).On s := by
  classical
  obtain ⟨s,hs⟩ := W.mat.exists_on
  obtain ⟨t,ht⟩ := V.mat.exists_on
  let u := s ∪ t
  have hw : W.On u := ⟨fun _ _ hz => mem_union_left _ (hs.1 hz), fun _ _ hz => mem_union_left _ (hs.2 hz)⟩
  have hv : V.On u := ⟨fun _ _ hz => mem_union_right _ (ht.1 hz), fun _ _ hz => mem_union_right _ (ht.2 hz)⟩
  refine ⟨u,hw,hv,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i j hnz; by_contra hi; apply hnz
    change W i j + V i j = 0
    have e1 : W i j = 0 := by by_contra hz; exact hi (hw.1 hz)
    have e2 : V i j = 0 := by by_contra hz; exact hi (hv.1 hz)
    simp [e1,e2]
  · intro i j hnz; by_contra hj; apply hnz
    change W i j + V i j = 0
    have e1 : W i j = 0 := by by_contra hz; exact hj (hw.2 hz)
    have e2 : V i j = 0 := by by_contra hz; exact hj (hv.2 hz)
    simp [e1,e2]
  · intro i j hnz; by_contra hi; apply hnz
    change W i j - V i j = 0
    have e1 : W i j = 0 := by by_contra hz; exact hi (hw.1 hz)
    have e2 : V i j = 0 := by by_contra hz; exact hi (hv.1 hz)
    simp [e1,e2]
  · intro i j hnz; by_contra hj; apply hnz
    change W i j - V i j = 0
    have e1 : W i j = 0 := by by_contra hz; exact hj (hw.2 hz)
    have e2 : V i j = 0 := by by_contra hz; exact hj (hv.2 hz)
    simp [e1,e2]

private lemma width_add (W V : HMat ι) {g : Prop} (h : V.Standard g c) :
    E.width I c (W+V) = E.width I c W + E.width I c V := by
  obtain ⟨s,hw,hv,ha,hs⟩ := support_union W V
  rw [width_on E I c _ _ ha, width_on E I c _ _ hw, width_on E I c _ _ hv]
  simp_rw [term_add E I c W V h, sum_add_distrib]

private lemma width_sub (W V : HMat ι) {g : Prop} (h : V.Standard g c) :
    E.width I c (W-V) = E.width I c W - E.width I c V := by
  obtain ⟨s,hw,hv,ha,hs⟩ := support_union W V
  rw [width_on E I c _ _ hs, width_on E I c _ _ hw, width_on E I c _ _ hv]
  simp_rw [term_sub E I c W V h, sum_sub_distrib]

private lemma width_nsmul (W : HMat ι) {g : Prop} (h : W.Standard g c) (n : ℕ) :
    E.width I c (n • W) = n • E.width I c W := by
  induction n with
  | zero => simp [width_zero E I c]
  | succ n ih => rw [succ_nsmul, width_add E I c _ _ h, ih, succ_nsmul]

private lemma width_zsmul (W : HMat ι) {g : Prop} (h : W.Standard g c) (n : ℤ) :
    E.width I c (n • W) = n • E.width I c W := by
  have hneg (k : ℕ) : E.width I c (-(k • W)) = -(k • E.width I c W) := by
    induction k with
    | zero => simp [width_zero E I c]
    | succ k ih =>
      rw [succ_nsmul, neg_add_rev, add_comm (-W), ← sub_eq_add_neg,
        width_sub E I c _ _ h, ih, succ_nsmul]
      abel
  cases n with
  | ofNat k => exact width_nsmul E I c W h k
  | negSucc k => exact hneg (k+1)
end
end WidthLineAlgebra
open WidthLineAlgebra

theorem Conjectures.Bsd.ClosureC15StandardWidthLineAlgebra : ∀ (E : Conjectures.Bsd.SeedEcTower.Curve) (A : Type) [CommRing A] [E.Smooth A] (I : Conjectures.Bsd.SeedEcTower.OptI A) (ι : Type) (c : ι → Conjectures.Bsd.SeedEcTower.Color), Conjectures.Bsd.SeedEcTower.Curve.width E I c (0 : Conjectures.Bsd.SeedEcTower.HMat ι) = 0 ∧ (∀ (W : Conjectures.Bsd.SeedEcTower.HMat ι) (s : Finset ι), W.On s → Conjectures.Bsd.SeedEcTower.Curve.width E I c W = s.sum (fun i => s.sum (fun j => Conjectures.Bsd.SeedEcTower.Curve.widthTerm E I c W i j))) ∧ (∀ (W V : Conjectures.Bsd.SeedEcTower.HMat ι) (g : Prop), V.Standard g c → Conjectures.Bsd.SeedEcTower.Curve.width E I c (W + V) = Conjectures.Bsd.SeedEcTower.Curve.width E I c W + Conjectures.Bsd.SeedEcTower.Curve.width E I c V) ∧ (∀ (W V : Conjectures.Bsd.SeedEcTower.HMat ι) (g : Prop), V.Standard g c → Conjectures.Bsd.SeedEcTower.Curve.width E I c (W - V) = Conjectures.Bsd.SeedEcTower.Curve.width E I c W - Conjectures.Bsd.SeedEcTower.Curve.width E I c V) ∧ (∀ (W : Conjectures.Bsd.SeedEcTower.HMat ι) (g : Prop) (n : ℕ), W.Standard g c → Conjectures.Bsd.SeedEcTower.Curve.width E I c (n • W) = n • Conjectures.Bsd.SeedEcTower.Curve.width E I c W) ∧ (∀ (W : Conjectures.Bsd.SeedEcTower.HMat ι) (g : Prop) (n : ℤ), W.Standard g c → Conjectures.Bsd.SeedEcTower.Curve.width E I c (n • W) = n • Conjectures.Bsd.SeedEcTower.Curve.width E I c W) := by
  intro E A _ _ I ι c
  exact ⟨width_zero E I c, width_on E I c, fun W V g => width_add E I c W V,
    fun W V g => width_sub E I c W V, fun W g n h => width_nsmul E I c W h n,
    fun W g n h => width_zsmul E I c W h n⟩
