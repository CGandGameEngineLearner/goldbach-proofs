import Conjectures.Bsd.S3P761CommonSupply.M17OriFramePositions
import Conjectures.Bsd.S3P761CommonSupply.M09OriSkeletonThread

/-!
# Step increments, mixed differences, and gap probes

Ported from `RADCOM/C06/Frame/Raw.lean`, `RADCOM/C06/Frame/Step.lean`, and
the `Face.test` / `Face.Probes` section of `RADCOM/C06/Orientation/Skeleton/Gap.lean`.
-/

noncomputable section
namespace Conjectures.Bsd.S3P761CommonSupply.SF

open scoped Quaternion Topology
open Filter
open Conjectures.Bsd.C06StageSig (Face Shape)
open Conjectures.Bsd.SeedEcTower (Color color)
open Conjectures.Bsd.SeedC03 (QMat QRow HMat)
open Conjectures.Bsd.SeedC04 (qi)
open Conjectures.Bsd.S3P761CommonSupplyAux.Ori (toC03Color toC03Color_color)

/-- Square increment, phase on first index. -/
def step (i j : ℕ) (q : ℍ) : HMat ℕ :=
  (QMat.unitRow j + QMat.scalar q * QMat.unitRow i).sq

/-- Mixed difference at zero. -/
def diff (f : HMat ℕ → ℝ) (A B : HMat ℕ) : ℝ :=
  f (A + B) + f 0 - f A - f B

/-- Sum of two mixed differences. -/
def gap (f : HMat ℕ → ℝ) (i j m n : ℕ) (q : ℍ) : ℝ :=
  diff f (step i j q) (step m n q) +
    diff f (step i j (-q)) (step m n (-q))

lemma diff_comm (f A B) : diff f A B = diff f B A := by
  unfold diff
  rw [add_comm A B, sub_right_comm]

lemma gap_comm (f i j m n q) : gap f i j m n q = gap f m n i j q := by
  unfold gap
  rw [diff_comm, diff_comm f (step i j (-q))]

/-- Require moments for pairs of like kind within `Ω`. -/
structure Gaps (f : HMat ℕ → ℝ) (Ω : Set Pos) (δ : ℝ) : Prop where
  gap_one {x y} : Sw Ω x y → x ≠ y → gap f x.b y.b x.a y.a 1 = 0
  gap_i {x y} : Sw Ω x y → x ≠ y → x.src = .M → δ ≤ gap f x.b y.b x.a y.a qi

section Step

/-- Row giving the step. -/
def stepRow (i j : ℕ) (q : ℍ) : QRow ℕ :=
  QMat.unitRow j + QMat.scalar q * QMat.unitRow i

lemma sq_stepRow (i j q) : (stepRow i j q).sq = step i j q := rfl

private lemma finsum_unit (f : Unit → ℍ) : (∑ᶠ l : Unit, f l) = f () :=
  finsum_eq_single f () (fun l hl => by cases l; exact absurd rfl hl)

lemma stepRow_apply (i j : ℕ) (q : ℍ) (u : Unit) (k : ℕ) :
    stepRow i j q u k = (if j = k then 1 else 0) + q * (if i = k then 1 else 0) := by
  have h1 : (QMat.scalar q * QMat.unitRow i) u k = q * (if i = k then 1 else 0) := by
    rw [QMat.mul_apply, finsum_unit]
    simp only [QMat.scalar_apply, QMat.unitRow, QMat.single_apply, true_and]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, Ne.symm hik]
  change (QMat.unitRow j) u k + (QMat.scalar q * QMat.unitRow i) u k = _
  rw [h1]
  simp only [QMat.unitRow, QMat.single_apply, true_and]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, Ne.symm hjk]

lemma stepRow_cols {i j : ℕ} {s : Finset ℕ} (hi : i ∈ s) (hj : j ∈ s) (q : ℍ) :
    (stepRow i j q).Cols s := by
  intro u k hk
  rw [stepRow_apply] at hk
  by_cases hjk : j = k
  · exact hjk ▸ hj
  · by_cases hik : i = k
    · exact hik ▸ hi
    · simp [hjk, hik] at hk

lemma qrow_sq_nonneg (x : QRow ℕ) : 0 ≤ x.sq := by
  rw [HMat.nonneg_iff]
  intro v
  rw [HMat.quad]
  have h1 : v.adj * x.sq.mat * v = (x * v).adj * (x * v) := by
    change v.adj * (x.adj * x) * v = (x * v).adj * (x * v)
    rw [QMat.adj_mul, QMat.mul_assoc, QMat.mul_assoc, ← QMat.mul_assoc (QMat.adj v)]
  rw [h1]
  have htr : ((x * v).adj * (x * v)).tr = (((x * v).adj * (x * v)) () ()).re := by
    rw [QMat.tr, finsum_eq_single _ () (fun l hl => by cases l; exact absurd rfl hl)]
  rw [htr, QMat.mul_apply, finsum_unit, QMat.adj_apply]
  set z : ℍ := (x * v) () ()
  have hre : (star z * z).re = z.re ^ 2 + z.imI ^ 2 + z.imJ ^ 2 + z.imK ^ 2 := by
    rw [Quaternion.re_mul]
    simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    ring
  rw [hre]
  positivity

lemma step_nonneg (i j : ℕ) (q : ℍ) : 0 ≤ step i j q :=
  qrow_sq_nonneg (stepRow i j q)

lemma qrow_cols_sq {x : QRow ℕ} {s : Finset ℕ} (hx : x.Cols s) : x.sq.On s := by
  constructor
  · intro i j hij
    change (x.adj * x) i j ≠ 0 at hij
    rw [QMat.mul_apply, finsum_unit] at hij
    have h1 : x.adj i () ≠ 0 := left_ne_zero_of_mul hij
    rw [QMat.adj_apply] at h1
    exact hx (i := ()) (fun h0 => h1 (by simp [h0]))
  · intro i j hij
    change (x.adj * x) i j ≠ 0 at hij
    rw [QMat.mul_apply, finsum_unit] at hij
    exact hx (right_ne_zero_of_mul hij)

lemma on_step {i j : ℕ} {s : Finset ℕ} (hi : i ∈ s) (hj : j ∈ s) (q : ℍ) :
    (step i j q).On s :=
  qrow_cols_sq (stepRow_cols hi hj q)

lemma ray_stepRow {i j : ℕ} {q : ℍ} (hc : color i = color j)
    (hq : q ∈ (toC03Color (color i)).coeff) :
    (stepRow i j q).Ray (toC03Color (color i)) := by
  refine ⟨fun u k hk => ?_, fun u k => ?_⟩
  · rw [stepRow_apply] at hk
    by_cases hjk : j = k
    · subst hjk; rw [hc, toC03Color_color]
    · by_cases hik : i = k
      · subst hik; rw [toC03Color_color]
      · simp [hjk, hik] at hk
  · rw [stepRow_apply]
    refine add_mem ?_ (mul_mem hq ?_)
    · split_ifs
      · exact one_mem _
      · exact zero_mem _
    · split_ifs
      · exact one_mem _
      · exact zero_mem _

lemma step_step {i j : ℕ} {q : ℍ} (hc : color i = color j)
    (hq : q ∈ (toC03Color (color i)).coeff) :
    (step i j q).Step :=
  ⟨toC03Color (color i), stepRow i j q, 1, ray_stepRow hc hq, one_pos, by simp [sq_stepRow]⟩

lemma ray_sq_allowed {x : QRow ℕ} {c : Conjectures.Bsd.SeedC03.Color} (hx : x.Ray c) :
    x.sq.Allowed := by
  refine ⟨fun i j hij => ?_, fun i j => ?_⟩
  · change (x.adj * x) i j ≠ 0 at hij
    rw [QMat.mul_apply, finsum_unit] at hij
    have h1 : x () i ≠ 0 := fun h0 => left_ne_zero_of_mul hij (by simp [QMat.adj_apply, h0])
    have h2 : x () j ≠ 0 := right_ne_zero_of_mul hij
    exact (hx.color h1).symm.trans (hx.color h2)
  · change (x.adj * x) i j ∈ (Conjectures.Bsd.SeedC03.color i).coeff
    rw [QMat.mul_apply, finsum_unit, QMat.adj_apply]
    by_cases h1 : x () i = 0
    · simp [h1]
    · have hci : c = Conjectures.Bsd.SeedC03.color i := hx.color h1
      rw [← hci]
      exact mul_mem (star_mem (hx.mem () i)) (hx.mem () j)

lemma width_step {i j : ℕ} {s : Finset ℕ} {q : ℍ} (hc : color i = color j)
    (hi : i ∈ s) (hj : j ∈ s) (hq : q ∈ (toC03Color (color i)).coeff) :
    (step i j q).Width s :=
  ⟨ray_sq_allowed (ray_stepRow hc hq), on_step hi hj q⟩

lemma width_zero (s : Finset ℕ) : (0 : HMat ℕ).Width s :=
  ⟨⟨fun _ _ h => absurd rfl h, fun _ _ => zero_mem _⟩,
   ⟨fun _ _ h => absurd rfl h, fun _ _ h => absurd rfl h⟩⟩

lemma width_add {A B : HMat ℕ} {s : Finset ℕ} (hA : A.Width s) (hB : B.Width s) :
    (A + B).Width s := by
  refine ⟨⟨fun i j hij => ?_, fun i j => add_mem (hA.allowed.mem i j) (hB.allowed.mem i j)⟩,
    ⟨fun i j hij => ?_, fun i j hij => ?_⟩⟩
  · by_cases h1 : A i j = 0
    · have h2 : B i j ≠ 0 := by
        intro h2; exact hij (by change A i j + B i j = 0; simp [h1, h2])
      exact hB.allowed.color h2
    · exact hA.allowed.color h1
  · by_cases h1 : A.mat i j = 0
    · have h2 : B.mat i j ≠ 0 := by
        intro h2; exact hij (by change A.mat i j + B.mat i j = 0; simp [h1, h2])
      exact hB.on.1 h2
    · exact hA.on.1 h1
  · by_cases h1 : A.mat i j = 0
    · have h2 : B.mat i j ≠ 0 := by
        intro h2; exact hij (by change A.mat i j + B.mat i j = 0; simp [h1, h2])
      exact hB.on.2 h2
    · exact hA.on.2 h1

end Step

section Algebra
variable (f g : HMat ℕ → ℝ)

lemma diff_add (A B) :
    diff (fun u => f u + g u) A B = diff f A B + diff g A B := by
  unfold diff; ring

lemma diff_sub (A B) :
    diff (fun u => f u - g u) A B = diff f A B - diff g A B := by
  unfold diff; ring

lemma diff_mul (c : ℝ) (A B) :
    diff (fun u => c * f u) A B = c * diff f A B := by
  unfold diff; ring

lemma gap_add (i j m n q) :
    gap (fun u => f u + g u) i j m n q = gap f i j m n q + gap g i j m n q := by
  unfold gap
  rw [diff_add, diff_add, add_add_add_comm]

lemma gap_sub (i j m n q) :
    gap (fun u => f u - g u) i j m n q = gap f i j m n q - gap g i j m n q := by
  unfold gap
  rw [diff_sub, diff_sub]
  ring

lemma gap_mul (c : ℝ) (i j m n q) :
    gap (fun u => c * f u) i j m n q = c * gap f i j m n q := by
  unfold gap
  rw [diff_mul, diff_mul, mul_add]

lemma gap_mul_right (c : ℝ) (i j m n q) :
    gap (fun u => f u * c) i j m n q = gap f i j m n q * c := by
  simpa only [mul_comm c] using gap_mul f c i j m n q

lemma gap_sum {ι : Type*} (s : Finset ι) (a : ι → HMat ℕ → ℝ) (i j m n q) :
    gap (fun u => ∑ t ∈ s, a t u) i j m n q = ∑ t ∈ s, gap (a t) i j m n q := by
  simp only [gap, diff, Finset.sum_add_distrib, Finset.sum_sub_distrib]

end Algebra

/-! ## `FaceProbes` and `faceGapTest` -/

/-- Gap test on two faces. -/
abbrev faceGapTest (x y : Face) (q : ℍ) (f : HMat ℕ → ℝ) : ℝ :=
  gap f x.b y.b x.a y.a q

/-- Admissibility for a gap test. -/
structure FaceProbes (x y : Face) (q : ℍ) : Prop where
  shape : x.shape = y.shape
  src : q ∈ (toC03Color x.shape.src).coeff
  tgt : q ∈ (toC03Color x.shape.tgt).coeff

namespace FaceProbes

variable {x y : Face} {q : ℍ}

lemma one (s : x.shape = y.shape) : FaceProbes x y 1 :=
  ⟨s, one_mem _, one_mem _⟩

lemma i (sx : x.shape = ⟨.M, .M⟩) (sy : y.shape = ⟨.M, .M⟩) : FaceProbes x y qi := by
  refine ⟨sx.trans sy.symm, ?_, ?_⟩
  · rw [sx]; exact Conjectures.Bsd.SeedC04.qi_mem_qRatI
  · rw [sx]; exact Conjectures.Bsd.SeedC04.qi_mem_qRatI

lemma neg (h : FaceProbes x y q) : FaceProbes x y (-q) :=
  ⟨h.shape, neg_mem h.src, neg_mem h.tgt⟩

lemma step_a (h : FaceProbes x y q) :
    (step x.a y.a q).Width (x.supp ∪ y.supp) :=
  width_step (congrArg Shape.src h.shape)
    (Finset.mem_union_left _ (by simp [Face.supp]))
    (Finset.mem_union_right _ (by simp [Face.supp])) h.src

lemma step_b (h : FaceProbes x y q) :
    (step x.b y.b q).Width (x.supp ∪ y.supp) :=
  width_step (congrArg Shape.tgt h.shape)
    (Finset.mem_union_left _ (by simp [Face.supp]))
    (Finset.mem_union_right _ (by simp [Face.supp])) h.tgt

/-- Induction principle: gap test built additively from evaluations on PSD widths. -/
lemma ind (h : FaceProbes x y q) (P : ((HMat ℕ → ℝ) → ℝ) → Prop)
    (eval : ∀ W : HMat ℕ, W.Width (x.supp ∪ y.supp) → 0 ≤ W → P (fun f => f W))
    (add : ∀ u v, P u → P v → P (fun f => u f + v f))
    (sub : ∀ u v, P u → P v → P (fun f => u f - v f)) :
    P (faceGapTest x y q) :=
  let aux (t) (ht : FaceProbes x y t) :
      P (fun f => diff f (step x.b y.b t) (step x.a y.a t)) :=
    sub _ _
      (sub _ _
        (add _ _
          (eval _ (width_add ht.step_b ht.step_a)
            (add_nonneg (step_nonneg _ _ _) (step_nonneg _ _ _)))
          (eval _ (width_zero _) le_rfl))
        (eval _ ht.step_b (step_nonneg _ _ _)))
      (eval _ ht.step_a (step_nonneg _ _ _))
  add _ _ (aux q h) (aux _ h.neg)

lemma congr (h : FaceProbes x y q) {f g : HMat ℕ → ℝ}
    (e : ∀ W, W.Width (x.supp ∪ y.supp) → 0 ≤ W → f W = g W) :
    faceGapTest x y q f = faceGapTest x y q g :=
  h.ind (fun u => u f = u g) e (fun _ _ => congrArg₂ _) (fun _ _ => congrArg₂ _)

lemma tendsto (h : FaceProbes x y q) {ι : Type*} {l : Filter ι}
    {f : ι → HMat ℕ → ℝ} {g : HMat ℕ → ℝ}
    (e : ∀ W, W.Width (x.supp ∪ y.supp) → 0 ≤ W →
      Tendsto (fun i => f i W) l (𝓝 (g W))) :
    Tendsto (fun i => faceGapTest x y q (f i)) l (𝓝 (faceGapTest x y q g)) :=
  h.ind (fun u => Tendsto (fun i => u (f i)) l (𝓝 (u g)))
    e (fun _ _ => Tendsto.add) (fun _ _ => Tendsto.sub)

end FaceProbes

end Conjectures.Bsd.S3P761CommonSupply.SF
