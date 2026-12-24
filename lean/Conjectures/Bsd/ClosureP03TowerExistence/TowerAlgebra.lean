import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.FirstTower
import Conjectures.Bsd.ClosureP03TowerExistence.Supports

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


private theorem scalarB_one_mul {R : Type} [Monoid R] (x : R) : 1 * x = x := one_mul x
private theorem scalarB_mul_one {R : Type} [Monoid R] (x : R) : x * 1 = x := mul_one x
private theorem scalarB_neg_mul {R : Type} [Ring R] (x y : R) : -x * y = -(x * y) := neg_mul x y
private theorem scalarB_mul_add {R : Type} [Ring R] (x y z : R) : x * (y+z) = x*y+x*z := mul_add x y z
private theorem scalarB_norm_one : ‖(1 : ℂ)‖ = 1 := norm_one
/- Adapted from EC/Tower/WidthBasic.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

namespace QMat

variable {ι κ : Type}

lemma cov_unitCol (i : ι) : (unitCol i).cov = HMat.diagId {i} := by
  rw [HMat.diagId_eq_sum, Finset.sum_singleton]

lemma sq_unitRow (i : ι) : (unitRow i).sq = HMat.diagId {i} := by
  rw [← cov_unitCol, ← sq_adj, adj_unitCol]

lemma cols_of_on_sq {M : QMat ι κ} {s} (h : M.sq.On s) : M.Cols s := by
  intro i j nz
  by_contra hj
  have hz := h.diagonal_eq_zero hj
  rw [← HMat.quad_unitCol, sq_quad] at hz
  have e : M * unitCol j = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  exact nz (by simpa using congrArg (fun A : QMat ι Unit => A i ()) e)

end QMat

namespace HMat

variable {A B : HMat ℕ} {s t : Finset ℕ}

namespace Width

lemma mono (h : A.Width s) (hst : s ⊆ t) : A.Width t :=
  ⟨h.allowed,h.on.mono hst⟩

lemma zero : (0 : HMat ℕ).Width s := ⟨.zero, on_zero _⟩

lemma add (ha : A.Width s) (hb : B.Width s) : (A+B).Width s :=
  ⟨ha.allowed.add hb.allowed, ha.on.add hb.on⟩

lemma neg (h : A.Width s) : (-A).Width s :=
  ⟨h.allowed.neg,h.on.neg⟩

lemma sub (ha : A.Width s) (hb : B.Width s) : (A-B).Width s :=
  ⟨ha.allowed.sub hb.allowed, ha.on.sub hb.on⟩

lemma rat_smul (h : A.Width s) (q : ℚ) : (q • A).Width s :=
  ⟨h.allowed.rat_smul q, h.on.rat_smul q⟩

def submodule (s : Finset ℕ) : Submodule ℚ (HMat ℕ) :=
  { carrier := {A | A.Width s}, zero_mem' := zero, add_mem' := add, smul_mem' q _ h := rat_smul h q }

lemma nsmul (h : A.Width s) (n : ℕ) : (n • A).Width s :=
  (submodule s).nsmul_mem h n

lemma zsmul (h : A.Width s) (n : ℤ) : (n • A).Width s :=
  (submodule s).toAddSubgroup.zsmul_mem h n

lemma sum {α : Type*} {u : Finset α} {f : α → HMat ℕ}
    (h : ∀ i ∈ u, (f i).Width s) : (∑ i ∈ u, f i).Width s :=
  (submodule s).sum_mem h

lemma diagId (s : Finset ℕ) : (diagId s).Width s :=
  ⟨.diagId _, on_diagId _⟩

end Width

lemma Graded.exists_width (h : A.Allowed) : ∃ s, A.Width s :=
  let ⟨s,hs⟩ := exists_on A; ⟨s,h,hs⟩

open Filter in

lemma Graded.eventually_width (h : A.Allowed) :
    ∀ᶠ s in atTop, A.Width s :=
  A.eventually_on.mono fun _ hs => ⟨h,hs⟩

lemma Graded.pull_width (h : A.Allowed)
    {P : QMat ℕ ℕ} (hp : P.Allowed) (hps : P.Cols s) :
    (A.pull P).Width s :=
  ⟨h.pull hp, on_pull A hps⟩

namespace Step

lemma allowed (h : A.Step) : A.Allowed := by
  obtain ⟨c,u,q,hu,-,rfl⟩ := h
  exact hu.sq.rat_smul _

lemma nonneg (h : A.Step) : 0 ≤ A := by
  obtain ⟨c,u,q,-,hq,rfl⟩ := h
  exact smul_nonneg hq.le u.sq_nonneg

lemma width (h : A.Step) (hs : A.On s) : A.Width s :=
  ⟨h.allowed,hs⟩

lemma sq {c : Color} {u : QRow ℕ} (h : u.Ray c) : u.sq.Step :=
  ⟨c,u,1,h,one_pos,(one_smul _ _).symm⟩

lemma zero : (0 : HMat ℕ).Step := by
  simpa using sq (u := 0) (c := .E) .zero

lemma axis (i : ℕ) : (diagId {i}).Step := by
  rw [← QMat.sq_unitRow]
  exact sq (.unitRow i)

lemma rat_smul (h : A.Step) {r : ℚ} (hr : 0 ≤ r) : (r • A).Step := by
  rcases hr.eq_or_lt with e|hr
  · rw [← e, zero_smul]; exact zero
  obtain ⟨c,u,q,hu,hq,rfl⟩ := h
  exact ⟨c,u,r*q,hu,mul_pos hr hq,smul_smul ..⟩

lemma nsmul (h : A.Step) (n : ℕ) : (n • A).Step := by
  simpa only [Nat.cast_smul_eq_nsmul] using h.rat_smul (show 0 ≤ (n:ℚ) by positivity)

lemma pull (h : A.Step) {P : QMat ℕ ℕ} (hp : P.Allowed) :
    (A.pull P).Step := by
  obtain ⟨c,u,q,hu,hq,rfl⟩ := h
  refine ⟨c,u*P,q,hu.mul hp,hq,?_⟩
  rw [QMat.sq_mul]
  simp only [← Rat.cast_smul_eq_qsmul ℝ, smul_pull]

lemma exists_ray (h : A.Step) (hs : A.On s) :
    ∃ (c : Color) (u : QRow ℕ) (q : ℚ), u.Ray c ∧ u.Cols s ∧ 0 < q ∧ A = q • u.sq := by
  obtain ⟨c,u,q,hu,hq,rfl⟩ := h
  refine ⟨c,u,q,hu,QMat.cols_of_on_sq ?_,hq,rfl⟩
  simpa only [inv_smul_smul₀ hq.ne'] using hs.rat_smul q⁻¹

end Step

end HMat

lemma QMat.Graded.step {c : Color} {u : QRow ℕ} (h : u.Ray c) :
    u.sq.Step := .sq h

lemma QMat.Graded.width {c : Color} {u : QRow ℕ} {s} (h : u.Ray c) (hs : u.Cols s) :
    u.sq.Width s := ⟨h.sq,hs.sq⟩

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from EC/Tower/Elimination.lean -/

section

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower

variable {ι κ C S : Type} [SetLike S ℍ] {s : Finset ι}

namespace QMat

structure IsFrame (P : QMat ι ι) (K : C → S) (c : ι → C) (s : Finset ι) : Prop where
  graded : P.Graded K c c
  supportedOn : P.On s
  inverse : ∃ R : QMat ι ι, R.Graded K c c ∧ R.On s ∧ P * R = diagId s ∧ R * P = diagId s

namespace IsFrame

variable {P Q : QMat ι ι} {K : C → S} {c : ι → C}

lemma symm (h : P.IsFrame K c s) :
    ∃ R : QMat ι ι, R.IsFrame K c s ∧ P * R = diagId s ∧ R * P = diagId s := by
  obtain ⟨R,g,t,r,l⟩ := h.inverse
  exact ⟨R,⟨g,t,P,h.graded,h.supportedOn,l,r⟩,r,l⟩

variable [SubringClass S ℍ]

lemma mul (hp : P.IsFrame K c s) (hq : Q.IsFrame K c s) : (P*Q).IsFrame K c s := by
  obtain ⟨R,gR,tR,rR,lR⟩ := hp.inverse
  obtain ⟨T,gT,tT,rT,lT⟩ := hq.inverse
  refine ⟨hp.graded.mul hq.graded, hp.supportedOn.mul hq.supportedOn, T*R, gT.mul gR, tT.mul tR, ?_, ?_⟩
  · rw [mul_assoc,← mul_assoc Q,rT,tR.1.diagId_mul,rR]
  · rw [mul_assoc,← mul_assoc R,lR,hq.supportedOn.1.diagId_mul,lT]

lemma diagId (s : Finset ι) : (diagId s).IsFrame K c s :=
  ⟨.diagId _, on_diagId _, _, .diagId _, on_diagId _, diagId_self _, diagId_self _⟩

end IsFrame

def shear (s : Finset ι) (i : ι) (v : QRow ι) : QMat ι ι :=
  diagId s + unitCol i * v

variable {i : ι} {v w : QRow ι}

lemma on_shear (hi : i ∈ s) (hv : v.Cols s) : (shear s i v).On s :=
  (on_diagId s).add ⟨(rows_unitCol hi).mul _, hv.mul _⟩

lemma mul_shear_apply {A : QMat κ ι} (h : A.Cols s) (i : ι) (v : QRow ι) (k j) :
    (A * shear s i v) k j = A k j + A k i * v () j := by
  rw [shear,mul_add,h.mul_diagId,← mul_assoc,add_apply,col_mul_row_apply,mul_unitCol_apply]

lemma adj_shear_mul_apply {A : QMat ι κ} (h : A.Rows s) (i : ι) (v : QRow ι) (k j) :
    ((shear s i v).adj * A) k j = A k j + star (v () k) * A i j := by
  rw [shear,adj_add,adj_diagId,adj_mul,adj_unitCol,add_mul,h.diagId_mul,mul_assoc,add_apply,
    col_mul_row_apply,unitRow_mul_apply,adj_apply]

lemma unitRow_mul_shear (hi : i ∈ s) (v : QRow ι) :
    unitRow i * shear s i v = unitRow i + v := by
  rw [shear,mul_add,(cols_unitRow hi).mul_diagId,← mul_assoc,unitRow_mul_unitCol_self,one_mul]

lemma unitRow_mul_shear_of_ne {j} (hj : j ∈ s) (hne : j ≠ i) (v : QRow ι) :
    unitRow j * shear s i v = unitRow j := by
  classical
  rw [shear,mul_add,(cols_unitRow hj).mul_diagId,← mul_assoc,unitRow_mul_unitCol,
    ite_eq_right hne,zero_mul,add_zero]

lemma shear_mul_eq (hi : i ∈ s) (hv : v.Cols s)
    (h : ∀ j, v () j + (1+v () i) * w () j = 0) :
    shear s i v * shear s i w = diagId s := by
  classical
  refine ext fun k j => ?_
  rw [mul_shear_apply (on_shear hi hv).2]
  by_cases he : k = i
  · subst k
    simp only [shear,add_apply,col_mul_row_apply,unitCol_apply,↓reduceIte,scalarB_one_mul]
    have : diagId s i i = 1 := by simp [diagId_apply,hi]
    rw [this,add_assoc,h,add_zero]
  · simp [shear,col_mul_row_apply,unitCol_apply,diagId_apply,he]

variable [SubringClass S ℍ] {K : C → S} {c : ι → C}

lemma Graded.shear (h : v.Graded K (fun _ => c i) c) (s : Finset ι) :
    (shear s i v).Graded K c c :=
  (.add (.diagId _) (.mul (.unitCol _) h))

lemma isFrame_shear (hi : i ∈ s) (hg : v.Graded K (fun _ => c i) c) (hs : v.Cols s)
    (hz : 1+v () i ≠ 0) (hm : (1+v () i)⁻¹ ∈ K (c i)) :
    (shear s i v).IsFrame K c s := by
  let d := (1+v () i)⁻¹
  let w := scalar (-d) * v
  have gw : w.Graded K (fun _ => c i) c := (.mul (.scalar (neg_mem hm)) hg)
  have sw : w.Cols s := hs.mul _
  have e : 1+w () i = d := by
    rw [show w () i = -d * v () i from scalar_mul_apply _ _ _ _, scalarB_neg_mul]
    have : d * (1+v () i) = 1 := inv_mul_cancel₀ hz
    rw [scalarB_mul_add,scalarB_mul_one] at this
    exact (congrArg (· + -(d * v () i)) this.symm).trans (by abel)
  refine ⟨hg.shear s, on_shear hi hs, shear s i w, gw.shear s, on_shear hi sw,
    shear_mul_eq hi hs (fun j => ?_), shear_mul_eq hi sw (fun j => ?_)⟩
  · simp [w,d,mul_inv_cancel_left₀ hz]
  · rw [e]; simp [w]

lemma isFrame_shear_of_zero (hi : i ∈ s) (hg : v.Graded K (fun _ => c i) c) (hs : v.Cols s)
    (hz : v () i = 0) : (shear s i v).IsFrame K c s := by
  apply isFrame_shear hi hg hs
  · simp [hz]
  · simp [hz]

lemma Graded.exists_normalize {F : C → QField} {k : C}
    (hg : v.Graded F (fun _ => k) c) (hs : v.Cols s) (hz : v () i ≠ 0) :
    ∃ P : QMat ι ι, P.IsFrame F c s ∧ v * P = QMat.unitRow i := by
  classical
  have he : k = c i := hg.color hz
  subst k
  have hi := hs hz
  let w := v - QMat.unitRow i
  have hw : 1+w () i = v () i := by simp [w,unitRow_apply]
  have hf := isFrame_shear hi (v := w) (hg.sub (.unitRow i))
    (hs.sub (cols_unitRow hi)) (hw.symm ▸ hz) (by rw [hw]; exact inv_mem (hg.mem () i))
  obtain ⟨P,hP,hL,_⟩ := hf.symm
  have e : QMat.unitRow i * QMat.shear s i w = v := by rw [unitRow_mul_shear hi]; unfold w; abel
  exact ⟨P,hP,by rw [← e,mul_assoc,hL,(cols_unitRow hi).mul_diagId]⟩

end QMat

namespace HMat

variable {A : HMat ι} {i j : ι} {v : QRow ι}

def Lone (A : HMat ι) (i : ι) : Prop :=
  ∀ ⦃j⦄, i ≠ j → A i j = 0

lemma Lone.flip (h : A.Lone i) (hne : j ≠ i) : A j i = 0 := by
  rw [← star_apply, h hne.symm, star_zero]

lemma On.lone (hs : A.On s) (hi : i ∉ s) : A.Lone i :=
  fun j _ => hs.1.eq_zero hi j

lemma On.pull_shear (hs : A.On s) (i : ι) (v : QRow ι) (j k) :
    A.pull (.shear s i v) j k =
      A j k + A j i * v () k + star (v () j) * (A i k + A i i * v () k) := by
  rw [mat_pull,QMat.mul_assoc,QMat.adj_shear_mul_apply (hs.1.mul _),
    QMat.mul_shear_apply hs.2,QMat.mul_shear_apply hs.2]

lemma Lone.pull_shear (h : A.Lone j) (hs : A.On s) (hne : j ≠ i) (hv : v () j = 0) :
    (A.pull (.shear s i v)).Lone j := by
  intro k hk
  rw [hs.pull_shear,h hk,h hne,hv]
  simp

variable [SubringClass S ℍ] {K : C → S} {c : ι → C}

lemma Graded.exists_isolate (hA : A.Graded K c) (hs : A.On s) (hi : i ∈ s)
    (hd : ∀ j, i ≠ j → A i j ≠ 0 → ∃ x ∈ K (c i), A i i * x = A i j) :
    ∃ P : QMat ι ι, P.IsFrame K c s ∧ (A.pull P).Lone i ∧
      (∀ j, A.Lone j → (A.pull P).Lone j) ∧
      ∀ j ∈ s, j ≠ i → QMat.unitRow j * P = QMat.unitRow j := by
  have h (j : ι) : ∃ x ∈ K (c i), (x ≠ 0 → i ≠ j ∧ A i j ≠ 0) ∧
      (i ≠ j → A i j + A i i * x = 0) := by
    by_cases e : i ≠ j ∧ A i j ≠ 0
    · obtain ⟨x,hx,he⟩ := hd j e.1 e.2
      exact ⟨-x, neg_mem hx, fun _ => e, fun _ => by simp [he]⟩
    · exact ⟨0, zero_mem _, fun hz => (hz rfl).elim, fun hij => by
        simpa using not_ne_iff.mp (fun hz => e ⟨hij,hz⟩)⟩
  choose x xm xn xe using h
  let v : QRow ι := QMat.of (fun _ j => x j)
    ⟨Finset.univ,s,fun _ j hz => ⟨Finset.mem_univ _, hs.2 (xn j hz).2⟩⟩
  have gv : v.Graded K (fun _ => c i) c :=
    ⟨fun _ j hz => hA.color (xn j hz).2, fun _ j => xm j⟩
  have sv : v.Cols s := fun _ j hz => hs.2 (xn j hz).2
  have vi : v () i = 0 := not_ne_iff.mp (fun hz => (xn i hz).1 rfl)
  have hl : (A.pull (.shear s i v)).Lone i := by
    intro j hij
    rw [hs.pull_shear,vi,star_zero,zero_mul,add_zero]
    exact xe j hij
  refine ⟨.shear s i v, QMat.isFrame_shear_of_zero hi gv sv vi, hl, ?_,
    fun j hj hji => QMat.unitRow_mul_shear_of_ne hj hji v⟩
  intro j hj
  by_cases hji : j = i
  · exact hji.symm ▸ hl
  · exact hj.pull_shear hs hji (not_ne_iff.mp fun hz => (xn j hz).2 (hj.flip (Ne.symm hji)))

end HMat

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from EC/Tower/Diagonalize.lean -/

section

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower.HMat

section

def HasPivots (R : Set ℍ) : Prop :=
  ∀ D : Set ℝ, D.Nonempty → (∀ d ∈ D, (d : ℍ) ∈ R) →
    ∃ d ∈ D, ∀ x ∈ R, x ≠ 0 →
      (∀ y ∈ R, ∃ a ∈ D, ∃ b ∈ D, a - b = 4 * (x*y).re) →
      ∃ z ∈ R, (d : ℍ) * z = x

lemma hasPivots_field (F : QField) : HasPivots F := by
  intro D hD hm
  by_cases hn : ∃ d ∈ D, d ≠ 0
  · obtain ⟨d,hd,hz⟩ := hn
    refine ⟨d,hd,fun x hx _ _ => ⟨(d:ℍ)⁻¹ * x, mul_mem (inv_mem (hm d hd)) hx, ?_⟩⟩
    exact mul_inv_cancel_left₀ (fun h => hz (congrArg (fun x : ℍ => x.re) h)) _
  · push Not at hn
    obtain ⟨d,hd⟩ := hD
    refine ⟨d,hd,fun x hx nz h => False.elim ?_⟩
    obtain ⟨a,ha,b,hb,he⟩ := h _ (star_mem hx)
    rw [hn a ha,hn b hb,Quaternion.self_mul_star,Quaternion.re_coe] at he
    exact Quaternion.normSq_ne_zero.mpr nz (by linarith)

end

variable {ι C S : Type} [SetLike S ℍ] {A : HMat ι} {c : ι → C} {s : Finset ι} {i : ι}

private lemma plus_minus (p x z y : ℍ) :
    (p + x*y + star y * (star x + z*y)).re -
    (p + x*(-y) + star (-y) * (star x + z * (-y))).re = 4 * (x*y).re := by
  simp only [mul_neg, star_neg, mul_add, neg_mul, neg_neg,
    ← star_mul, Quaternion.re_add, Quaternion.re_neg, Quaternion.re_star]
  ring

section pivots

variable [SubringClass S ℍ] [StarMemClass S ℍ] {K : C → S}

private lemma isolate_one (hg : A.Graded K c) (hs : A.On s) (hi : i ∈ s)
    (hpiv : HasPivots (K (c i))) :
    ∃ P : QMat ι ι, P.IsFrame K c s ∧ (A.pull P).Lone i ∧
      ∀ j, A.Lone j → (A.pull P).Lone j := by
  classical

  let D := {d : ℝ | ∃ P : QMat ι ι, P.IsFrame K c s ∧
    (∀ k, k ≠ i → A.Lone k → (A.pull P).Lone k) ∧ d = (A.pull P).diagonal i}
  have hD : D.Nonempty :=
    ⟨_,.diagId s,.diagId _,fun k _ hk => by rwa [hs.pull_diagId],rfl⟩
  have hm : ∀ d ∈ D, (d : ℍ) ∈ K (c i) := by
    rintro _ ⟨P,hP,_,rfl⟩
    rw [coe_diagonal]
    exact (hg.pull hP.graded).mem i i
  obtain ⟨_,⟨P,hP,hl,rfl⟩,hp⟩ := hpiv D hD hm
  let B := A.pull P
  have bg : B.Graded K c := hg.pull hP.graded
  have bs : B.On s := on_pull A hP.supportedOn.2

  have hd (j) (hij : i ≠ j) (nz : B i j ≠ 0) :
      ∃ z ∈ K (c i), B i i * z = B i j := by
    rw [← coe_diagonal]
    refine hp _ (bg.mem i j) nz (fun y hy => ?_)
    have mem (t : ℍ) (ht : t ∈ K (c i)) :
        (B i i + B i j * t + star t * (B j i + B j j * t)).re ∈ D := by
      let v := QMat.single () i t
      have vg : v.Graded K (fun _ => c j) c := by
        rw [← bg.color nz]
        apply QMat.Graded.single
        · rfl
        · exact ht
      have hf := QMat.isFrame_shear_of_zero (bs.2 nz) vg (QMat.cols_single _ hi t)
        (by simp [v,QMat.single_apply,hij.symm])
      refine ⟨_,hP.mul hf,?_,?_⟩
      · intro k hki hk
        have lk := hl k hki hk
        have hkj : k ≠ j := by
          rintro rfl
          exact nz (lk.flip hij)
        rw [pull_mul]
        exact lk.pull_shear bs hkj (by simp [v,QMat.single_apply,hki])
      · rw [pull_mul]
        change _ = (B.pull (.shear s j v) i i).re
        rw [bs.pull_shear, show v () i = t by simp [v,QMat.single_apply]]
    refine ⟨_, mem y hy, _, mem (-y) (neg_mem hy), ?_⟩
    rw [← B.star_apply i j]
    exact plus_minus _ _ _ _
  obtain ⟨Q,hQ,li,lkeep,_⟩ := bg.exists_isolate bs hi hd
  refine ⟨_,hP.mul hQ,?_⟩
  rw [pull_mul]
  refine ⟨li,fun j hj => ?_⟩
  by_cases hji : j = i
  · rwa [hji]
  · exact lkeep j (hl j hji hj)

lemma Graded.exists_diag_of_hasPivots (hg : A.Graded K c) (s : Finset ι)
    (hp : ∀ k, HasPivots (K k)) :
    ∃ P : QMat ι ι, P.IsFrame K c s ∧ (A.pull P).Diagonal := by
  classical
  have h (t : Finset ι) (ht : t ⊆ s) :
      ∃ P : QMat ι ι, P.IsFrame K c s ∧ ∀ i ∈ t, (A.pull P).Lone i := by
    induction t using Finset.induction_on with
    | empty => exact ⟨_,.diagId _,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨hi,hs'⟩ := Finset.insert_subset_iff.mp ht
      obtain ⟨P,hP,l⟩ := ih hs'
      obtain ⟨Q,hQ,li,lkeep⟩ :=
        isolate_one (hg.pull hP.graded) (on_pull A hP.supportedOn.2) hi (hp _)
      refine ⟨_,hP.mul hQ,?_⟩
      rw [pull_mul]
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact li
      · exact lkeep j (l j hj)
  obtain ⟨P,hP,l⟩ := h s (by rfl)
  refine ⟨P,hP,?_⟩
  intro i j hij
  by_cases hi : i ∈ s
  · exact l i hi hij
  · exact (on_pull A hP.supportedOn.2).lone hi hij

end pivots

section

variable {F : C → QField}

lemma Graded.exists_diag (hg : A.Graded F c) (s : Finset ι) :
    ∃ P : QMat ι ι, P.IsFrame F c s ∧ (A.pull P).Diagonal :=
  hg.exists_diag_of_hasPivots s (fun _ => hasPivots_field _)

private lemma psd_divides (hg : A.Graded F c) (h : 0 ≤ A) {i j} (nz : A i j ≠ 0) :
    ∃ z ∈ F (c i), A i i * z = A i j := by
  have hi : A i i ≠ 0 := by
    intro he
    have hq : A.quad (.unitCol i) = 0 := by rw [quad_unitCol,diagonal,he]; rfl
    exact nz (by rw [← star_apply, ← QMat.mul_unitCol_apply A.mat i j (),
      (quad_eq_zero h).mp hq, QMat.zero_apply, star_zero])
  exact ⟨_, mul_mem (inv_mem (hg.mem i i)) (hg.mem i j), mul_inv_cancel_left₀ hi _⟩

lemma Graded.exists_diag_row {k} {u : QRow ι} (hg : A.Graded F c) (h : 0 ≤ A)
    (hu : u.Graded F (fun _ => k) c) (hs : u.Cols s) (hi : u () i ≠ 0) :
    ∃ P : QMat ι ι, P.IsFrame F c s ∧ (A.pull P).Diagonal ∧ u * P = QMat.unitRow i := by
  classical
  have aux (t : Finset ι) (ht : t ⊆ s.erase i) :
      ∃ P : QMat ι ι, P.IsFrame F c s ∧ u * P = QMat.unitRow i ∧
        ∀ j ∈ t, (A.pull P).Lone j := by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨P,hP,e⟩ := hu.exists_normalize hs hi
      exact ⟨P,hP,e,by simp⟩
    | @insert j t _ ih =>
      obtain ⟨hj,ht'⟩ := Finset.insert_subset_iff.mp ht
      obtain ⟨P,hP,e,l⟩ := ih ht'
      obtain ⟨hne,hjs⟩ := Finset.mem_erase.mp hj
      have bg := hg.pull hP.graded
      obtain ⟨Q,hQ,lj,lkeep,e'⟩ := bg.exists_isolate (on_pull A hP.supportedOn.2) hjs
        (fun _ _ => psd_divides bg (pull_nonneg h P))
      refine ⟨_,hP.mul hQ,?_,?_⟩
      · rw [← QMat.mul_assoc,e,e' i (hs hi) hne.symm]
      rw [pull_mul]
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact lj
      · exact lkeep k (l k hk)
  obtain ⟨P,hP,e,l⟩ := aux (s.erase i) (by rfl)
  have lone (j) (hne : j ≠ i) : (A.pull P).Lone j := by
    by_cases hj : j ∈ s
    · exact l j (Finset.mem_erase.mpr ⟨hne,hj⟩)
    · exact (on_pull A hP.supportedOn.2).lone hj
  refine ⟨P,hP,?_,e⟩
  intro j k hjk
  by_cases hji : j = i
  · subst j
    exact (lone k hjk.symm).flip hjk
  · exact lone j hji hjk

end

end Conjectures.Bsd.SeedEcTower.HMat

end

end


/- Adapted from EC/Tower/DiagonalPrime.lean -/

section

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower.HMat

private def DivR (R : QSubring) (x y : ℍ) : Prop := ∃ z ∈ R, x * z = y

variable {R : QSubring} {x y z : ℍ}

private lemma DivR.trans (h : DivR R x y) (k : DivR R y z) : DivR R x z := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  exact ⟨_, mul_mem hu hv, (mul_assoc ..).symm⟩

private lemma DivR.mul (h : DivR R x y) (hz : z ∈ R) : DivR R x (y * z) :=
  h.trans ⟨z,hz,rfl⟩

private lemma DivR.add (h : DivR R x y) (k : DivR R x z) : DivR R x (y+z) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  exact ⟨_, add_mem hu hv, mul_add ..⟩

private lemma DivR.sub (h : DivR R x y) (k : DivR R x z) : DivR R x (y-z) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  exact ⟨_, sub_mem hu hv, mul_sub ..⟩

private lemma divr_zero : DivR R x 0 := ⟨0,zero_mem _,mul_zero _⟩

private lemma divr_abs (m : ℤ) :
    DivR R m m.natAbs ∧ DivR R m.natAbs m := by
  rcases Int.natAbs_eq m with h|h
  · have : (m:ℍ) = m.natAbs := by
      simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (fun x : ℤ => (x:ℍ)) h
    rw [this]
    exact ⟨⟨1,one_mem _,mul_one _⟩,⟨1,one_mem _,mul_one _⟩⟩
  · have : (m:ℍ) = -(m.natAbs:ℍ) := by
      simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (fun x : ℤ => (x:ℍ)) h
    rw [this]
    exact ⟨⟨-1, neg_mem (one_mem _), by simp⟩, ⟨-1, neg_mem (one_mem _), by simp⟩⟩

variable {p : ℕ}

private def den (hp : p.Prime) : Submonoid ℕ where
  carrier := {n | ¬p ∣ n}
  one_mem' := hp.not_dvd_one
  mul_mem' ha hb := by simpa [hp.dvd_mul] using And.intro ha hb

private lemma cast_ne {hp : p.Prime} {n} (hn : n ∈ den hp) : (n : ℍ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (fun h => hn (h.symm ▸ dvd_zero _))

variable (hp : p.Prime) (g : Prop) (c : Color)



private lemma den_cancel {n} (hn : n ∈ den hp) (h : x * (n:ℍ) = y) :
    DivR (QSubring.denom (Color.intCoeff g c) (den hp)) x y ∧ DivR (QSubring.denom (Color.intCoeff g c) (den hp)) y x := by
  have hz := cast_ne hn
  subst y
  refine ⟨⟨_,natCast_mem _ _,rfl⟩, ⟨(n:ℍ)⁻¹, ⟨n,hn,?_⟩, by rw [mul_assoc,mul_inv_cancel₀ hz,mul_one]⟩⟩
  rw [nsmul_eq_mul,mul_inv_cancel₀ hz]; exact one_mem _

private lemma associate {a : ℝ} (ha : (a:ℍ) ∈ (QSubring.denom (Color.intCoeff g c) (den hp))) (nz : a ≠ 0) :
    ∃ k : ℕ, DivR (QSubring.denom (Color.intCoeff g c) (den hp)) a ((p:ℍ)^k) ∧ DivR (QSubring.denom (Color.intCoeff g c) (den hp)) ((p:ℍ)^k) a := by
  obtain ⟨n,hn,hm⟩ := ha
  obtain ⟨m,h⟩ : ∃ m : ℤ, (a:ℍ)*(n:ℍ) = m := by
    rw [nsmul_eq_mul, ← Quaternion.coe_natCast, ← Quaternion.coe_mul,
      Color.ofReal_mem_intCoeff] at hm
    obtain ⟨m,he⟩ := hm
    exact ⟨m, by rw [← Quaternion.coe_natCast, ← Quaternion.coe_mul,
      mul_comm, ← he, Quaternion.coe_intCast]⟩
  have az : (a:ℍ) ≠ 0 := fun e => nz (congrArg (fun x : ℍ => x.re) e)
  have mz : m ≠ 0 := Int.cast_ne_zero.mp (h ▸ mul_ne_zero az (cast_ne hn))
  obtain ⟨k,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Int.natAbs_pos.mpr mz).ne' p hp.ne_one
  obtain ⟨d₁,d₁'⟩ := den_cancel hp g c hn h
  obtain ⟨d₂,d₂'⟩ := divr_abs (R := (QSubring.denom (Color.intCoeff g c) (den hp))) m
  obtain ⟨d₃,d₃'⟩ := den_cancel hp g c (n := u) hu
    (show (p:ℍ)^k*u = m.natAbs by rw [he,Nat.cast_mul,Nat.cast_pow])
  exact ⟨k, (d₁.trans d₂).trans d₃', (d₃.trans d₂').trans d₁'⟩

private lemma least_divisor (D : Set ℝ) (hD : D.Nonempty) (hm : ∀ a ∈ D, (a:ℍ) ∈ (QSubring.denom (Color.intCoeff g c) (den hp))) :
    ∃ d ∈ D, ∀ a ∈ D, DivR (QSubring.denom (Color.intCoeff g c) (den hp)) d a := by
  classical
  by_cases hn : ∃ a ∈ D, a ≠ 0
  swap
  · push Not at hn
    obtain ⟨d,hd⟩ := hD
    refine ⟨d,hd,fun a ha => ?_⟩
    rw [hn a ha,Quaternion.coe_zero]
    exact divr_zero
  have he : ∃ k : ℕ, ∃ d ∈ D, DivR (QSubring.denom (Color.intCoeff g c) (den hp)) d ((p:ℍ)^k) := by
    obtain ⟨a,ha,az⟩ := hn
    obtain ⟨k,h,_⟩ := associate hp g c (hm a ha) az
    exact ⟨k,a,ha,h⟩
  obtain ⟨d,hd,h⟩ := Nat.find_spec he
  refine ⟨d,hd,fun a ha => ?_⟩
  by_cases hz : a = 0
  · rw [hz,Quaternion.coe_zero]
    exact divr_zero
  obtain ⟨k,ha₁,ha₂⟩ := associate hp g c (hm a ha) hz
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.find_min' he (m := k) ⟨a,ha,ha₁⟩)
  rw [pow_add] at ha₂
  exact (h.mul (pow_mem (natCast_mem _ _) j)).trans ha₂

private lemma split (hx : x ∈ (QSubring.denom (Color.intCoeff g c) (den hp))) :
    x = (x.re:ℍ) ∨ (qi ∈ (QSubring.denom (Color.intCoeff g c) (den hp)) ∧ x = x.re + x.imI * qi) := by
  obtain ⟨n,hn,hm⟩ := hx
  have nz : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.cast_ne_zero.mp (cast_ne hn))
  rw [nsmul_eq_mul, Color.mem_intCoeff, mem_qIntI_iff] at hm
  obtain ⟨⟨_,_,hj,hk⟩,hi⟩ := hm
  simp [nz] at hj hk hi
  by_cases hz : x.imI = 0
  · exact Or.inl (by ext <;> simp [hj,hk,hz])
  · right
    refine ⟨QSubring.le_denom _ _ ?_, by ext <;> simp [hj,hk]⟩
    obtain ⟨hc,hg⟩ := hi hz
    rw [hc,Color.intCoeff_M hg]
    exact qi_mem_qIntI

private lemma hasPivots_local (h2 : p ≠ 2) : HasPivots (QSubring.denom (Color.intCoeff g c) (den hp)) := by
  intro D hD hm
  obtain ⟨d,hd,h⟩ := least_divisor hp g c D hD hm
  refine ⟨d,hd,fun x hx _ hpair => ?_⟩
  have h2' : 2 ∈ den hp := mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
  have h4 : 4 ∈ den hp := mul_mem h2' h2'
  have pair (y) (hy : y ∈ (QSubring.denom (Color.intCoeff g c) (den hp))) : DivR (QSubring.denom (Color.intCoeff g c) (den hp)) d (x*y).re := by
    obtain ⟨a,ha,b,hb,e⟩ := hpair y hy
    refine ((h a ha).sub (h b hb)).trans (den_cancel hp g c h4 ?_).2
    rw [← Quaternion.coe_sub,e,mul_comm (4:ℝ),Quaternion.coe_mul]
    rw [← Quaternion.coe_natCast]; norm_num
  have real : DivR (QSubring.denom (Color.intCoeff g c) (den hp)) d x.re := by simpa only [mul_one] using pair 1 (one_mem _)
  change DivR (QSubring.denom (Color.intCoeff g c) (den hp)) d x
  rcases split hp g c hx with he | ⟨hq,he⟩
  · rwa [he]
  · have imag : DivR (QSubring.denom (Color.intCoeff g c) (den hp)) d x.imI := by simpa using pair (-qi) (neg_mem hq)
    rw [he]
    exact real.add (imag.mul hq)

variable {ι : Type} {g : Prop} {col : ι → Color} {A : HMat ι}

lemma Integral.exists_diag_p_on (hA : A.Integral g col) (s : Finset ι)
    {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    ∃ (B C : QMat ι ι) (n : ℕ), 0 < n ∧ ¬p ∣ n ∧
      B.Integral g col col ∧ C.Integral g col col ∧ B.On s ∧ C.On s ∧
      B * C = n • QMat.diagId s ∧ C * B = n • QMat.diagId s ∧
      (A.pull B).Diagonal := by
  have hg : A.Graded (fun k => (Color.intCoeff g k).denom (den hp)) col :=
    hA.mono fun _ => QSubring.le_denom _ _
  obtain ⟨P,hP,hd⟩ := hg.exists_diag_of_hasPivots s (fun k => hasPivots_local hp g k h2)
  obtain ⟨R,hR,hPR,hRP⟩ := hP.symm
  obtain ⟨i,hi,gi⟩ := hP.graded.clear_denom
  obtain ⟨j,hj,gj⟩ := hR.graded.clear_denom
  have h : ¬p ∣ i*j := (mul_mem hi hj : i*j ∈ den hp)
  refine ⟨_,_,i*j, Nat.pos_of_ne_zero (fun e => h (by rw [e]; exact dvd_zero _)),
    h, gi, gj, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ i, ← Nat.cast_smul_eq_nsmul ℝ j,
    ← Nat.cast_smul_eq_nsmul ℝ (i*j), Nat.cast_mul]
  refine ⟨hP.supportedOn.smul _, hR.supportedOn.smul _, ?_, ?_, ?_⟩
  · rw [QMat.smul_mul, QMat.mul_smul, hPR, mul_smul]
  · rw [QMat.mul_smul, QMat.smul_mul, hRP, mul_smul]
  · have e : A.pull ((i:ℝ) • P) = (i:ℝ) • (i:ℝ) • A.pull P := by
      apply mat_injective
      rw [mat_pull,QMat.adj_smul,QMat.mul_smul,QMat.smul_mul,QMat.smul_mul,
        mat_smul,mat_smul,mat_pull]
    rw [e]; exact (hd.smul _).smul _

lemma Integral.exists_diag_p [Finite ι] (hA : A.Integral g col)
    {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    ∃ (B C : QMat ι ι) (n : ℕ), 0 < n ∧ ¬p ∣ n ∧
      B.Integral g col col ∧ C.Integral g col col ∧
      B * C = n • (1 : QMat ι ι) ∧ C * B = n • (1 : QMat ι ι) ∧
      (A.pull B).Diagonal := by
  let := Fintype.ofFinite ι
  simpa only [QMat.on_univ,QMat.diagId_univ,true_and] using
    hA.exists_diag_p_on Finset.univ hp h2

end Conjectures.Bsd.SeedEcTower.HMat

end

end


/- Adapted from EC/Tower/Decompose.lean -/

section

section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower.HMat

section

variable {ι C : Type} {A : HMat ι} {s : Finset ι}

lemma Graded.exists_sum_sq {F : C → QField} {c : ι → C}
    (hA : A.Graded F c) (hs : A.On s) :
    ∃ (v : ι → QRow ι) (q : ι → ℝ),
      (∀ i, (v i).Graded F (fun _ => c i) c) ∧ (∀ i, (v i).Cols s) ∧
      (∀ i, (q i : ℍ) ∈ F (c i)) ∧
      (0 ≤ A → ∀ i, 0 ≤ q i) ∧
      A = ∑ i ∈ s, q i • (v i).sq := by
  obtain ⟨P,hP,d⟩ := hA.exists_diag s
  obtain ⟨R,hR,hPR,-⟩ := hP.symm
  refine ⟨fun i => QMat.unitRow i * R, (A.pull P).diagonal,
    fun i => (QMat.Graded.unitRow i).mul hR.graded, fun _ => hR.supportedOn.2.mul _,
    fun i => ?_, fun h i => diagonal_nonneg (pull_nonneg h P) i, ?_⟩
  · rw [coe_diagonal]; exact (hA.pull hP.graded).mem i i
  · simp only [QMat.sq_mul,QMat.sq_unitRow,← smul_pull,← sum_pull]
    rw [← d.eq_sum (on_pull A hP.supportedOn.2), ← pull_mul, hPR, hs.pull_diagId]

lemma Graded.exists_rat_sum_sq {c : ι → Color}
    (hA : A.Graded Color.coeff c) (hs : A.On s) :
    ∃ (v : ι → QRow ι) (q : ι → ℚ),
      (∀ i, (v i).Graded Color.coeff (fun _ => c i) c) ∧ (∀ i, (v i).Cols s) ∧
      (0 ≤ A → ∀ i, 0 ≤ q i) ∧
      A = ∑ i ∈ s, q i • (v i).sq := by
  obtain ⟨v,r,hg,hc,hm,hn,he⟩ := hA.exists_sum_sq hs
  have h (i) : ∃ q : ℚ, (q : ℝ) = r i :=
    (mem_qRatI_iff.mp (Color.coeff_le_qRatI _ (hm i))).1
  choose q hq using h
  refine ⟨v,q,hg,hc,fun h i => ?_,?_⟩
  · have : 0 ≤ (q i : ℝ) := (hq i).symm ▸ hn h i
    exact_mod_cast this
  · simpa only [← Rat.cast_smul_eq_qsmul ℝ,hq] using he

end

variable {A : HMat ℕ} {s : Finset ℕ}

lemma Width.exists_sum_steps (hA : A.Width s) (h : 0 ≤ A) :
    ∃ f : ℕ → HMat ℕ, (∀ i, (f i).Step) ∧ (∀ i, (f i).On s) ∧ A = ∑ i ∈ s, f i := by
  obtain ⟨v,q,hg,hc,hn,e⟩ := hA.allowed.exists_rat_sum_sq hA.on
  exact ⟨_, fun i => (hg i).step.rat_smul (hn h i), fun i => (hc i).sq.rat_smul _, e⟩

lemma Width.step_induction (hA : A.Width s) (h : 0 ≤ A)
    {P : HMat ℕ → Prop} (zero : P 0)
    (step : ∀ B D : HMat ℕ, B.Width s → 0 ≤ B → D.Step → D.On s →
      B+D ≤ A → P B → P (B+D)) :
    P A := by
  obtain ⟨f,hf,hc,e⟩ := hA.exists_sum_steps h
  have aux (t : Finset ℕ) (ht : ∑ i ∈ t, f i ≤ A) : P (∑ i ∈ t, f i) := by
    induction t using Finset.induction_on with
    | empty => simpa using zero
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, add_comm] at ht ⊢
      exact step _ _ (.sum fun i _ => (hf i).width (hc i))
        (Finset.sum_nonneg fun i _ => (hf i).nonneg) (hf i) (hc i) ht
        (ih ((le_add_of_nonneg_right (hf i).nonneg).trans ht))
  exact e.symm ▸ aux s e.ge

lemma Graded.exists_diag_step (hA : A.Allowed) (h : 0 ≤ A)
    {D : HMat ℕ} (hD : D.Step) (hs : D.On s) (hz : D ≠ 0) :
    ∃ P : QMat ℕ ℕ, P.IsFrame Color.coeff Conjectures.Bsd.SeedEcTower.color s ∧ (A.pull P).Diagonal ∧
      ∃ i ∈ s, ∃ q : ℚ, 0 < q ∧ D.pull P = q • HMat.diagId {i} := by
  obtain ⟨c,u,q,hu,hc,hq,rfl⟩ := hD.exists_ray hs
  have ex : ∃ i, u () i ≠ 0 := by
    by_contra! hh
    have : u = 0 := QMat.ext fun _ i => hh i
    exact hz (by simp [this])
  obtain ⟨i,hi⟩ := ex
  obtain ⟨P,hP,d,e⟩ := hA.exists_diag_row h hu hc hi
  refine ⟨P,hP,d,i,hc hi,q,hq,?_⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ, smul_pull, ← QMat.sq_mul, e, QMat.sq_unitRow,
    Rat.cast_smul_eq_qsmul]

end Conjectures.Bsd.SeedEcTower.HMat

end

end


/- Adapted from EC/Tower/RenWidth.lean -/

section

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower

variable {ι κ γ δ : Type}

variable {C S : Type} [SetLike S ℍ] [SubringClass S ℍ]

variable {K : C → S} {c : ι → C} {d : κ → C} {c' : γ → C} {d' : δ → C}

namespace QMat.Graded

variable {s : Finset ι} {t : Finset κ} {A : QMat ι κ}

lemma selectOn {f : ι → κ} (hf : ∀ i ∈ s, d (f i) = c i) :
    (selectOn s f).Graded K c d := by
  classical
  constructor
  · intro i j nz
    rw [selectOn_apply] at nz
    split at nz
    · next h => rw [← h.2, hf i h.1]
    · exact (nz rfl).elim
  · intro i j
    rw [selectOn_apply]
    split
    · exact one_mem _
    · exact zero_mem _

variable {f : ι → γ} {g : κ → δ}

lemma renR_on (h : A.Graded K c d)
    (ht : A.Cols t) (hg : ∀ j ∈ t, d' (g j) = d j) :
    (A.renR g).Graded K c d' := by
  rw [ht.renR_eq]
  exact h.mul (selectOn hg)

lemma renR (h : A.Graded K c d)
    (hg : ∀ j, d' (g j) = d j) : (A.renR g).Graded K c d' :=
  let ⟨_,ht⟩ := A.exists_cols; h.renR_on ht (fun j _ => hg j)

variable [StarMemClass S ℍ]

lemma renL_on (h : A.Graded K c d)
    (hs : A.Rows s) (hf : ∀ i ∈ s, c' (f i) = c i) :
    (A.renL f).Graded K c' d := by
  rw [hs.renL_eq]
  exact (selectOn hf).adj.mul h

lemma renL (h : A.Graded K c d)
    (hf : ∀ i, c' (f i) = c i) : (A.renL f).Graded K c' d :=
  let ⟨_,hs⟩ := A.exists_rows; h.renL_on hs (fun i _ => hf i)

lemma ren_on (h : A.Graded K c d) (hs : A.Rows s) (ht : A.Cols t)
    (hf : ∀ i ∈ s, c' (f i) = c i) (hg : ∀ j ∈ t, d' (g j) = d j) :
    (A.ren f g).Graded K c' d' :=
  (h.renL_on hs hf).renR_on (ht.renL f) hg

lemma ren (h : A.Graded K c d)
    (hf : ∀ i, c' (f i) = c i) (hg : ∀ j, d' (g j) = d j) :
    (A.ren f g).Graded K c' d' :=
  (h.renL hf).renR hg

end QMat.Graded

namespace HMat

variable {s : Finset ι} {A : HMat ι} {f : ι → κ}

lemma Graded.ren_on [StarMemClass S ℍ] (h : A.Graded K c)
    (hs : A.On s) (hf : ∀ i ∈ s, d (f i) = c i) : (A.ren f).Graded K d :=
  h.mat.ren_on hs.rows hs.cols hf hf

lemma Graded.ren [StarMemClass S ℍ] (h : A.Graded K c)
    (hf : ∀ i, d (f i) = c i) : (A.ren f).Graded K d :=
  h.mat.ren hf hf

section Standard

variable {a : ι → Color} {b : κ → Color} {g : Prop}

lemma Doubled.ren_on (h : A.Doubled g a)
    (hs : A.On s) (hf : ∀ i ∈ s, b (f i) = a i) : (A.ren f).Doubled g b := by
  rw [hs.ren_eq]
  exact h.pull (.selectOn hf)

lemma Doubled.ren (h : A.Doubled g a)
    (hf : ∀ i, b (f i) = a i) : (A.ren f).Doubled g b :=
  let ⟨_,hs⟩ := A.exists_on; h.ren_on hs (fun i _ => hf i)

lemma Standard.ren_on (h : A.Standard g a)
    (hs : A.On s) (hf : ∀ i ∈ s, b (f i) = a i) : (A.ren f).Standard g b := by
  classical
  rw [hs.ren_eq]
  refine h.pull (.selectOn hf) ?_
  intro i j k hij hik
  simp [QMat.selectOn_apply] at hij hik
  exact hij.2.symm.trans hik.2

lemma Standard.ren (h : A.Standard g a)
    (hf : ∀ i, b (f i) = a i) : (A.ren f).Standard g b :=
  let ⟨_,hs⟩ := A.exists_on; h.ren_on hs (fun i _ => hf i)

end Standard

variable {W : HMat ℕ} {I J : Finset ℕ} {σ : ℕ → ℕ}

lemma Width.ren (h : W.Width I)
    (hf : ∀ i ∈ I, color (σ i) = color i) :
    (W.ren σ).Width (I.image σ) :=
  ⟨h.allowed.ren_on h.on hf, h.on.ren σ⟩

lemma Width.ren_of_mapsTo (h : W.Width I)
    (hf : ∀ i ∈ I, color (σ i) = color i) (hm : Set.MapsTo σ I J) :
    (W.ren σ).Width J :=
  (h.ren hf).mono (Finset.image_subset_iff.mpr fun _ hi => hm hi)

lemma Step.ren_on (h : W.Step) (hI : W.On I)
    (hf : ∀ i ∈ I, color (σ i) = color i) : (W.ren σ).Step := by
  rw [hI.ren_eq]
  exact h.pull (.selectOn hf)

lemma Step.ren (h : W.Step)
    (hf : ∀ i, color (σ i) = color i) : (W.ren σ).Step :=
  let ⟨_,hI⟩ := W.exists_on; h.ren_on hI (fun i _ => hf i)

end HMat

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from EC/Tower/Ren.lean -/

section

noncomputable section

open Filter

namespace Conjectures.Bsd.SeedEcTower.Tower

lemma color_fixColor (f : ℕ → ℕ) (i) :
    color (fixColor f i) = color i := by
  unfold fixColor
  split
  · assumption
  · rfl

variable {T : Tower} [T.BasicLaws]

variable {W V : HMat ℕ} {I J : Finset ℕ} {s t : T.A} {f g : ℕ → ℕ}

private lemma ren_pull_fix {P : QMat ℕ ℕ} (hp : P.Allowed)
    (f : ℕ → ℕ) (s : T.A) :
    T.ren f (T.pull P s) = T.pull (P.renR (fixColor f)) s := by
  obtain ⟨I,hI⟩ := P.exists_cols
  apply ren_eq_of_eventually
  filter_upwards [eventually_ge_atTop I] with J hJ
  rw [T.pull_pull (.selectOn (fun i _ => color_fixColor f i)) hp,
    ← (hI.mono hJ).renR_eq]

lemma ren_pull_on {P : QMat ℕ ℕ} (hp : P.Allowed) (hI : P.Cols I)
    (hf : ∀ i ∈ I, color (f i) = color i) (s : T.A) :
    T.ren f (T.pull P s) = T.pull (P.renR f) s := by
  have he : P.renR (fixColor f) = P.renR f :=
    hI.renR_congr (fun i hi => by simp [fixColor, hf i hi])
  rw [T.ren_pull_fix hp, he]

lemma ren_pull {P : QMat ℕ ℕ} (hp : P.Allowed)
    (hf : ∀ i, color (f i) = color i) (s : T.A) :
    T.ren f (T.pull P s) = T.pull (P.renR f) s :=
  let ⟨_,hI⟩ := P.exists_cols; T.ren_pull_on hp hI (fun i _ => hf i) s

lemma ren_eq_fix (hs : s ∈ T.H W) (hI : W.On I) (f : ℕ → ℕ) :
    T.ren f s = T.pull (.selectOn I (fixColor f)) s := by
  have hren := T.ren_pull_fix (.diagId I) f s
  rw [T.pull_diagId hI hs, (QMat.cols_diagId I).renR_eq,
    (QMat.rows_selectOn I _).diagId_mul] at hren
  exact hren

lemma ren_eq (hs : s ∈ T.H W) (hI : W.On I)
    (hf : ∀ i ∈ I, color (f i) = color i) :
    T.ren f s = T.pull (.selectOn I f) s := by
  have he : Set.EqOn (fixColor f) f I :=
    fun i hi => by simp [fixColor, hf i hi]
  rw [T.ren_eq_fix hs hI, QMat.selectOn_congr he]

lemma ren_congr (hs : s ∈ T.H W) (hI : W.On I) (he : Set.EqOn f g I) :
    T.ren f s = T.ren g s := by
  have he' : Set.EqOn (fixColor f) (fixColor g) I := by
    intro i hi
    simp only [fixColor, he hi]
  rw [T.ren_eq_fix hs hI, T.ren_eq_fix hs hI, QMat.selectOn_congr he']

lemma ren_mem_on (hs : s ∈ T.H W) (hI : W.On I)
    (hf : ∀ i ∈ I, color (f i) = color i) : T.ren f s ∈ T.H (W.ren f) := by
  rw [T.ren_eq hs hI hf, hI.ren_eq]
  exact T.pull_mem (.selectOn hf) hs

lemma ren_mem (hs : s ∈ T.H W)
    (hf : ∀ i, color (f i) = color i) : T.ren f s ∈ T.H (W.ren f) :=
  let ⟨_,hI⟩ := W.exists_on; T.ren_mem_on hs hI (fun i _ => hf i)

lemma ren_id (hs : s ∈ T.H W) : T.ren id s = s := by
  obtain ⟨I,hI⟩ := W.exists_on
  rw [T.ren_eq (f := id) hs hI (fun _ _ => rfl), QMat.selectOn_id, T.pull_diagId hI hs]

lemma ren_ren_on (hs : s ∈ T.H W) (hI : W.On I)
    (hf : ∀ i ∈ I, color (f i) = color i)
    (hg : ∀ i ∈ I, color (g (f i)) = color (f i)) :
    T.ren g (T.ren f s) = T.ren (g ∘ f) s := by
  have hg' : ∀ j ∈ I.image f, color (g j) = color j := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact hg i hi
  have hgf : ∀ i ∈ I, color ((g ∘ f) i) = color i :=
    fun i hi => (hg i hi).trans (hf i hi)
  have hm : Set.MapsTo f I (I.image f) :=
    fun _ hi => Finset.mem_image_of_mem _ hi
  rw [T.ren_eq hs hI hf, T.ren_eq (f := g ∘ f) hs hI hgf,
    T.ren_pull_on (.selectOn hf) (QMat.cols_selectOn hm) hg',
    (QMat.cols_selectOn hm).renR_eq, QMat.selectOn_mul hm]

lemma ren_ren (hs : s ∈ T.H W)
    (hf : ∀ i, color (f i) = color i) (hg : ∀ j, color (g j) = color j) :
    T.ren g (T.ren f s) = T.ren (g ∘ f) s :=
  let ⟨_,hI⟩ := W.exists_on
  T.ren_ren_on hs hI (fun i _ => hf i) (fun _ _ => hg _)

lemma ren_mul (hs : s ∈ T.H W) (ht : t ∈ T.H V) (f : ℕ → ℕ) :
    T.ren f (s*t) = T.ren f s * T.ren f t := by
  obtain ⟨I,hW,hV⟩ := (W.eventually_on.and V.eventually_on).exists
  rw [T.ren_eq_fix (T.mul_mem hs ht) (hW.add hV),
    T.ren_eq_fix hs hW, T.ren_eq_fix ht hV, map_mul]

@[simp] lemma ren_one (f : ℕ → ℕ) : T.ren f 1 = 1 := by
  rw [T.ren_eq_fix T.one_mem (HMat.on_zero ∅), map_one]

lemma ren_pow (hs : s ∈ T.H W) (f : ℕ → ℕ) (n : ℕ) :
    T.ren f (s^n) = T.ren f s ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, T.ren_mul (T.pow_mem hs n) hs, ih]

lemma Pencil.ren_on (h : T.Pencil W s t) (hI : W.On I)
    (hf : ∀ i ∈ I, color (f i) = color i) :
    T.Pencil (W.ren f) (T.ren f s) (T.ren f t) := by
  rw [hI.ren_eq, T.ren_eq h.left hI hf, T.ren_eq h.right hI hf]
  exact h.pull (.selectOn hf)

lemma Pencil.ren (h : T.Pencil W s t) (hf : ∀ i, color (f i) = color i) :
    T.Pencil (W.ren f) (T.ren f s) (T.ren f t) :=
  let ⟨_,hI⟩ := W.exists_on; h.ren_on hI (fun i _ => hf i)

lemma ren_coords {i} (hi : color (f i) = color i) :
    T.ren f (T.sx i) = T.sx (f i) ∧ T.ren f (T.sy i) = T.sy (f i) ∧
    T.ren f (T.sz i) = T.sz (f i) := by
  have hf : ∀ j ∈ ({i} : Finset ℕ), color (f j) = color j := by simpa
  let hw := HMat.Width.diagId {i}
  rw [T.ren_eq (T.sx_mem i) (hw.nsmul 2).on hf,
      T.ren_eq (T.sy_mem i) (hw.nsmul 3).on hf,
      T.ren_eq (T.sz_mem i) hw.on hf]
  exact T.pull_coords (.selectOn hf)
    (QMat.unitRow_mul_selectOn (Finset.mem_singleton_self i) f)

lemma ren_sx {i} (hi : color (f i) = color i) :
    T.ren f (T.sx i) = T.sx (f i) := (T.ren_coords hi).1

lemma ren_sy {i} (hi : color (f i) = color i) :
    T.ren f (T.sy i) = T.sy (f i) := (T.ren_coords hi).2.1

lemma ren_sz {i} (hi : color (f i) = color i) :
    T.ren f (T.sz i) = T.sz (f i) := (T.ren_coords hi).2.2

lemma ren_inv (hs : s ∈ T.H W) (hI : W.On I)
    (hf : ∀ i ∈ I, color (f i) = color i) (hg : Set.LeftInvOn g f I) :
    T.ren g (T.ren f s) = s := by
  have hg' : ∀ i ∈ I, color (g (f i)) = color (f i) := by
    intro i hi
    rw [hg hi, hf i hi]
  rw [T.ren_ren_on hs hI hf hg',
    T.ren_congr (f := g ∘ f) (g := id) hs hI hg, T.ren_id hs]

lemma ren_bijOn (hI : W.On I)
    (hf : ∀ i ∈ I, color (f i) = color i) (hinj : Set.InjOn f I) :
    Set.BijOn (T.ren f) (T.H W) (T.H (W.ren f)) := by
  let g := Function.invFunOn f (I : Set ℕ)
  have hg : Set.LeftInvOn g f I := hinj.leftInvOn_invFunOn
  refine ⟨fun _ hs => T.ren_mem_on hs hI hf, ?_, ?_⟩
  · intro s hs t ht e
    rw [← T.ren_inv hs hI hf hg, ← T.ren_inv ht hI hf hg, e]
  · intro t ht
    have hfg : Set.LeftInvOn f g (I.image f) := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      rw [hg hi]
    have hg' : ∀ j ∈ I.image f, color (g j) = color j := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      rw [hg hi, hf i hi]
    refine ⟨T.ren g t, ?_, T.ren_inv ht (hI.ren f) hg' hfg⟩
    have hs := T.ren_mem_on ht (hI.ren f) hg'
    rw [HMat.ren_ren, hI.ren_congr (f := g ∘ f) (g := id) hg, HMat.ren_id] at hs
    exact hs

end Conjectures.Bsd.SeedEcTower.Tower

end

end


/- Adapted from EC/RR/Matrix.lean -/

section

open scoped Quaternion Matrix

namespace Conjectures.Bsd.SeedEcTower.RRAux

open QMat

variable {ι : Type}

section Det

open Matrix

private theorem det_row [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (j : ι) (h : ∀ i, i ≠ j → M j i = 0) :
    M.det = M j j * (M.submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val).det := by
  let l : {i // i = j} → ι := Subtype.val
  let r : {i // i ≠ j} → ι := Subtype.val
  let e := Equiv.sumCompl (· = j)
  have H : M.submatrix e e =
      fromBlocks (M.submatrix l l) 0 (M.submatrix r l) (M.submatrix r r) := by
    apply Matrix.ext
    rintro (i|i) (k|k)
    · rfl
    · change M i.val k.val = 0
      rw [i.prop]
      exact h _ k.prop
    · rfl
    · rfl
  rw [← det_submatrix_equiv_self e, H, det_fromBlocks_zero₁₂,
    det_eq_elem_of_subsingleton (M.submatrix l l) ⟨j,rfl⟩]
  rfl

private theorem det_step [Fintype ι] [DecidableEq ι] (j : ι) (M N : Matrix ι ι ℂ)
    (h : ∀ i k, N i k = M i k + if i = j ∧ k = j then 1 else 0) :
    N.det = M.det + (N.submatrix (Subtype.val : {i // i ≠ j} → ι) Subtype.val).det := by
  let u : ι → ℂ := fun k => if k = j then 1 else 0
  have L : N = M.updateRow j (M j + u) := by
    refine Matrix.ext fun i k => ?_
    rw [h]
    by_cases hi : i = j
    · subst i; simp [u]
    · rw [updateRow_ne hi]
      simp [hi]
  have R : (M.updateRow j u).submatrix
      (Subtype.val : {i // i ≠ j} → ι) (Subtype.val : {i // i ≠ j} → ι) =
      N.submatrix Subtype.val Subtype.val := by
    refine Matrix.ext fun i k => ?_
    rw [submatrix_apply, submatrix_apply, updateRow_ne i.prop, h]
    simp [i.prop]
  have hx : (M.updateRow j u) j j = 1 := by rw [updateRow_self]; simp [u]
  have hz : ∀ i, i ≠ j → (M.updateRow j u) j i = 0 := by
    intro i hi
    rw [updateRow_self]
    simp [u, hi]
  conv_lhs => rw [L]
  rw [det_updateRow_add, updateRow_eq_self, det_row _ j hz, hx, R, scalarB_one_mul]

private theorem row_sq_apply [DecidableEq ι] (j i k : ι) :
    (unitRow j).sq i k = if i = j ∧ k = j then 1 else 0 := by
  rw [HMat.mat_sq, adj_unitRow, unitCol_mul_unitRow, QMat.single_apply]

theorem complexDet_step [Finite ι] (W : HMat ι) (j : ι) :
    (W + (unitRow j).sq).complexDet = W.complexDet +
      ((W + (unitRow j).sq).select (Subtype.val : {i // i ≠ j} → ι)).complexDet := by
  classical
  let := Fintype.ofFinite ι
  have hsel (V : HMat ι) :
      (V.select (Subtype.val : {i // i ≠ j} → ι)).mat.complex =
        V.mat.complex.submatrix Subtype.val Subtype.val := by
    apply Matrix.ext
    intro i k
    simp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, HMat.complexDet_eq, HMat.complexDet_eq,
    HMat.complexDet_eq, hsel]
  refine det_step _ _ _ (fun i k => ?_)
  rw [HMat.mat_add, complex_add, Matrix.add_apply, complex_apply (unitRow j).sq.mat,
    row_sq_apply]
  split <;> rfl

end Det

section Integral

variable {g : Prop} {c : ι → Color}

private theorem re_int {d : Color} {x : ℍ} (h : x ∈ d.intCoeff g) :
    ∃ n : ℤ, (n : ℝ) = x.re := by
  have hy : x ∈ qIntI := by
    cases d with
    | E => exact qInt_le _ h
    | M =>
      by_cases hg : g
      · rwa [Color.intCoeff_M hg] at h
      · rw [Color.intCoeff_of_not hg] at h
        exact qInt_le _ h
  obtain ⟨n,m,rfl⟩ := mem_qIntI.mp hy
  exact ⟨n, by simp⟩

theorem diagonal_int {W : HMat ι} (h : W.Integral g c) (j : ι) :
    ∃ n : ℤ, (n : ℝ) = W.diagonal j :=
  re_int (h.mem j j)

theorem sq_integral (j : ι) : (unitRow j).sq.Integral g c :=
  (Graded.unitRow _).sq

private theorem zsq_zero {j k : ι} (h : k ≠ j) (n : ℤ) :
    (n • (unitRow j).sq).mat * unitCol k = 0 := by
  classical
  rw [HMat.mat_int_smul, ← Int.cast_smul_eq_zsmul ℝ, QMat.smul_mul,
    HMat.mat_sq, QMat.mul_assoc, unitRow_mul_unitCol, ite_eq_right (Ne.symm h),
    QMat.mul_zero, smul_zero]

private theorem sq_zero {j k : ι} (h : k ≠ j) :
    (unitRow j).sq.mat * unitCol k = 0 := by
  simpa only [one_smul] using zsq_zero h 1

private theorem shift_pivot {W : HMat ι} (h : W.Integral g c) (j : ι) :
    ∃ n : ℤ, (W + n • (unitRow j).sq) j j = 1 := by
  classical
  obtain ⟨n,hn⟩ := diagonal_int h j
  refine ⟨1-n, ?_⟩
  rw [HMat.mat_add, HMat.mat_int_smul, add_apply, zsmul_apply, row_sq_apply,
    ← W.coe_diagonal, ← hn]
  have hn' : ((n : ℝ) : ℍ) = (n : ℍ) := map_intCast (algebraMap ℝ ℍ) n
  simp [hn', add_sub_cancel]

variable [Finite ι]

private theorem isolate {W : HMat ι} (h : W.Integral g c) (j : ι) (hj : W j j = 1) :
    ∃ B : QMat ι ι, B.Integral g c c ∧ B * B = 1 ∧
      ((W.pull B) - (unitRow j).sq).mat * unitCol j = 0 ∧
      ∀ k ≠ j, W.mat * unitCol k = 0 → ((W.pull B) - (unitRow j).sq).mat * unitCol k = 0 := by
  classical
  let r := unitRow j * W.mat
  have hp : r * unitCol j = 1 := by
    rw [show r = unitRow j * W.mat from rfl, ← scalar_entry, hj, scalar_one]
  let B := 1 - unitCol j * (unitRow j + r)
  have hB : B.Integral g c c :=
    Graded.one.sub ((Graded.unitCol j).mul
      ((Graded.unitRow j).add ((Graded.unitRow j).mul h.mat)))
  have hb : B * unitCol j = -unitCol j := by
    dsimp only [B]
    rw [QMat.sub_mul, QMat.one_mul, QMat.mul_assoc, QMat.add_mul, hp,
      unitRow_mul_unitCol_self, QMat.mul_add, QMat.mul_one]
    abel
  refine ⟨B, hB, ?_, ?_, ?_⟩
  · calc
      B * B = B - B * unitCol j * (unitRow j + r) := by
        rw [QMat.mul_assoc]
        simpa only [QMat.mul_one] using QMat.mul_sub B 1 (unitCol j * (unitRow j + r))
      _ = 1 := by
        rw [hb, QMat.neg_mul]
        dsimp only [B]
        abel
  · have hr : r * B = -unitRow j := by
      dsimp only [B]
      rw [QMat.mul_sub, QMat.mul_one, ← QMat.mul_assoc, hp, QMat.one_mul]
      abel
    have ha := congrArg QMat.adj hr
    dsimp only [r] at ha
    rw [adj_mul, adj_mul, W.adj_mat, adj_neg, adj_unitRow, ← QMat.mul_assoc] at ha
    rw [HMat.mat_sub, QMat.sub_mul, HMat.mat_pull, QMat.mul_assoc, hb, QMat.mul_neg,
      ha, HMat.mat_sq, QMat.mul_assoc, unitRow_mul_unitCol_self, QMat.mul_one,
      adj_unitRow, neg_neg, sub_self]
  · intro k hk hz
    have hr : r * unitCol k = 0 := by
      rw [show r = unitRow j * W.mat from rfl, QMat.mul_assoc, hz, QMat.mul_zero]
    have hk' : B * unitCol k = unitCol k := by
      dsimp only [B]
      rw [QMat.sub_mul, QMat.one_mul, QMat.mul_assoc, QMat.add_mul, hr,
        unitRow_mul_unitCol, ite_eq_right (Ne.symm hk), add_zero, QMat.mul_zero, sub_zero]
    rw [HMat.mat_sub, QMat.sub_mul, sq_zero hk, sub_zero, HMat.mat_pull,
      QMat.mul_assoc, hk', QMat.mul_assoc, hz, QMat.mul_zero]

theorem integral_induction (P : HMat ι → Prop)
    (zero : P 0)
    (step : ∀ W : HMat ι, W.Integral g c → ∀ j : ι, P W ↔ P (W + (unitRow j).sq))
    (move : ∀ W : HMat ι, W.Integral g c → ∀ B : QMat ι ι,
      B.Integral g c c → B * B = 1 → P (W.pull B) → P W)
    (W : HMat ι) (hW : W.Integral g c) : P W := by
  classical
  let := Fintype.ofFinite ι
  have steps (V : HMat ι) (h : V.Integral g c) (j : ι) (n : ℤ) :
      P V ↔ P (V + n • (unitRow j).sq) := by
    have s (m : ℤ) : P (V + m • (unitRow j).sq) ↔
        P (V + (m+1) • (unitRow j).sq) := by
      rw [add_smul, one_smul, ← add_assoc]
      exact step _ (h.add ((sq_integral j).zsmul _)) _
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih => exact ih.trans (s _)
    | pred i ih =>
      refine ih.trans ?_
      simpa only [sub_add_cancel] using (s (-(i:ℤ)-1)).symm
  suffices ∀ s : Finset ι, ∀ V : HMat ι, V.Integral g c →
      (∀ k ∉ s, V.mat * unitCol k = 0) → P V from
    this Finset.univ W hW (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro V _ hz
    have : V = 0 := HMat.ext <| ext_col fun k => by rw [hz k (by simp), HMat.mat_zero, QMat.zero_mul]
    rwa [this]
  | @insert j s _ ih =>
    intro V h hz
    obtain ⟨n, hp⟩ := shift_pivot h j
    apply (steps V h j n).mpr
    let X := V + n • (unitRow j).sq
    have hx : X.Integral g c := h.add ((sq_integral j).zsmul _)
    obtain ⟨B,hB,hbb,hj,ho⟩ := isolate hx j hp
    apply move X hx B hB hbb
    have hy := (hx.pull hB).sub (sq_integral j)
    rw [← sub_add_cancel (X.pull B) (unitRow j).sq, ← step _ hy]
    apply ih _ hy
    intro k hk
    by_cases he : k = j
    · subst k; exact hj
    apply ho k he
    dsimp only [X]
    rw [HMat.mat_add, QMat.add_mul, hz k (by simp [he,hk]), zsq_zero he, add_zero]

theorem complexDet_move (W : HMat ι) {B : QMat ι ι}
    (h : B.Integral g c c) (hbb : B * B = 1) :
    (W.pull B).complexDet = W.complexDet := by
  have hc : B.EntriesIn qComplex := h.coeff.tint.entriesIn Color.tintCoeff_le_qComplex
  have hv : B.vol = 1 := by
    rw [vol_complex hc, pow_two, ← norm_mul, ← complexDet_mul_of_left hc,
      hbb, complexDet_one, scalarB_norm_one]
  rw [HMat.complexDet_pull _ hc, hv, scalarB_mul_one]

theorem complexDet_zero [Nonempty ι] : (0 : HMat ι).complexDet = 0 := by
  classical
  let := Fintype.ofFinite ι
  apply Complex.ofReal_injective
  rw [HMat.complexDet_eq, HMat.mat_zero, complex_zero, Matrix.det_zero, Complex.ofReal_zero]

theorem complexDet_empty [IsEmpty ι] (W : HMat ι) : W.complexDet = 1 := by
  have : W = 1 := HMat.ext_apply fun i => isEmptyElim i
  rw [this, HMat.complexDet_one]

end Integral

end Conjectures.Bsd.SeedEcTower.RRAux

end
