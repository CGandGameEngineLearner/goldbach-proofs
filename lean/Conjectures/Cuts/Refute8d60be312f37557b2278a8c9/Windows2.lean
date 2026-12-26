import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Revaluation
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.WebGeometry
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Windows

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- HW.AR.Height -/
noncomputable section FromHWARHeight

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.AR

open scoped unitInterval

namespace GoodHeight

variable {ι : Type*} {ν : ι → ℝ}
  {X : Type*} [AxialCone X] {Y : ι → Type*} [∀ i, Axial (Y i)]
  {R : ∀ i, X → Y i} {h : X → WithTop ℝ}
  (H : GoodHeight ν R h)
  (s : Finset ι) (z w : ∀ i, Y i) (f g x y : X)

include H

lemma isSolar (i) : IsSolar (R i) := (H.solar i).toIsSolar

lemma aug_cost : ConeCost (aug ν R h s z f) where
  convex := by rw [aug_pair]; exact (H.aug_convex s z).add (neg_pair_cost _).convex
  lsc := lsc_aug ν H.isSolar _ _ _ _ H.lsc
  homog := H.homog.aug ν H.isSolar ..

lemma coneCost : ConeCost h := by
  rw [← aug_empty ν R h 0]
  exact H.aug_cost ..

lemma zero : h 0 = 0 := H.homog.zero
lemma convex : GeoConvex h := H.coneCost.convex

lemma cadd_le : h (cadd x y) ≤ h x + h y := H.coneCost.cadd ..

lemma shift_eq (t : ℝ) : h (shift x t) = h x := by
  simpa using H.coneCost.shift_eq (a := 0) (by simp [H.anchor]) x t

lemma cadd_bound :
    h (cadd x y) +
        ↑(∑ i ∈ s, ν i * (charge (R i) x (z i) + charge (R i) y (z i) -
          charge (R i) (cadd x y) (z i)) : ℝ) ≤
        h x + h y :=
  (aug_convex_iff ν H.isSolar s z H.homog).mp (H.aug_convex s z) x y

lemma restrict {μ : ι → ℝ} (hμ : 0 ≤ μ) (hle : μ ≤ ν) :
    GoodHeight μ R h :=
  { H with
    weights := hμ
    aug_convex := fun s z =>
      (aug_convex_iff μ H.isSolar s z H.homog).mpr fun _ _ =>
        sum_restrict hμ hle (fun _ _ => H.cadd_bound ..) }

lemma aug_support :
    ↑(reward ν R s z f x - pair x (hn (aug ν R h s z f)) : ℝ) ≤ h x := by
  have h := (H.aug_cost s z f).support x
  rwa [aug, WT.le_slide, neg_neg, ← WithTop.coe_add, add_comm, ← sub_eq_add_neg] at h

lemma hn_value : let p := hn (aug ν R h s z f)
    h p = ↑(reward ν R s z f p - size p ^ 2 : ℝ) := by
  intro p
  calc
    _ = _ := (aug_add_reward ν R h s z f p).symm
    _ = _ := by
      rw [show aug ν R h s z f p = _ from (H.aug_cost s z f).value,
        ← WithTop.coe_add, add_comm, ← sub_eq_add_neg]

lemma hn_bound : let p := hn (aug ν R h s z f)
    size p ^ 2 ≤ reward ν R s z f p := by
  intro p
  exact sub_nonneg.mp (WithTop.coe_nonneg.mp ((H.nonneg p).trans_eq (H.hn_value s z f)))

lemma hn_size :
    size (hn (aug ν R h s z f)) ≤ size f + ∑ i ∈ s, ν i * size (z i) := by
  have h := (H.hn_bound s z f).trans
    (abs_le.mp (abs_reward H.isSolar s z f _ H.weights)).2
  have hg : 0 ≤ size f + ∑ i ∈ s, ν i * size (z i) := add_nonneg (size_nonneg _) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (H.weights _) (size_nonneg _))
  nlinarith

lemma hn_firm :
    let p := hn (aug ν R h s z f)
    let q := hn (aug ν R h s w g)
    dist p q ^ 2 ≤ reward ν R s z f p + reward ν R s w g q -
      reward ν R s z f q - reward ν R s w g p := by
  intro p q
  have h1 := WithTop.coe_le_coe.mp ((H.aug_support s z f q).trans_eq (H.hn_value s w g))
  have h2 := WithTop.coe_le_coe.mp ((H.aug_support s w g p).trans_eq (H.hn_value s z f))
  rw [pair_comm] at h1
  rw [dist_sq_eq]
  linarith

lemma hn_dist :
    dist (hn (aug ν R h s z f)) (hn (aug ν R h s w g)) ≤
      dist f g + ∑ i ∈ s, ν i * dist (z i) (w i) := by
  have h := (H.hn_firm s z w f g).trans
    (four_point_reward H.isSolar s z w f g _ _ H.weights)
  have hg : 0 ≤ dist f g + ∑ i ∈ s, ν i * dist (z i) (w i) := add_nonneg dist_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (H.weights _) dist_nonneg)
  nlinarith

lemma reward_shift_left (t : ℝ) :
    reward ν R s z f (shift x t) = reward ν R s z f x +
      t * (len f + ∑ i ∈ s, ν i * len (z i)) := by
  simp only [reward, pair_shift_left, fun i => (H.solar i).charge_shift_left, mul_add,
    Finset.sum_add_distrib, mul_left_comm _ t, ← Finset.mul_sum]
  ring

lemma reward_shift_ref (t : ι → ℝ) (b : ℝ) :
    reward ν R s (fun i => shift (z i) (t i)) (shift f b) x =
      reward ν R s z f x + (b + ∑ i ∈ s, ν i * t i) * len x := by
  simp only [reward, pair_shift_right, fun i => (H.solar i).charge_shift_right, mul_add,
    Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  ring

lemma aug_shift (t : ℝ) :
    aug ν R h s z f (shift x t) = aug ν R h s z f x +
      ↑(t * (-(len f + ∑ i ∈ s, ν i * len (z i))) : ℝ) := by
  rw [aug, aug, H.reward_shift_left, H.shift_eq, neg_add, WithTop.coe_add, mul_neg, add_assoc]

lemma hn_len :
    len (hn (aug ν R h s z f)) = len f + ∑ i ∈ s, ν i * len (z i) := by
  rw [← neg_neg (len f + _)]
  exact (H.aug_cost s z f).len_hn fun t => by
    rw [AR.anchor, H.aug_shift, (H.aug_cost ..).zero, zero_add]

lemma hn_shift (t : ι → ℝ) (b : ℝ) :
    hn (aug ν R h s (fun i => shift (z i) (t i)) (shift f b)) =
      shift (hn (aug ν R h s z f)) (b + ∑ i ∈ s, ν i * t i) := by
  apply (H.aug_cost ..).hn_eq
  · rw [aug, H.reward_shift_ref, H.reward_shift_left, H.shift_eq,
      H.hn_value s z f, ← WithTop.coe_add, WithTop.coe_le_coe, size_sq_shift, len_shift, H.hn_len]
    linarith
  · intro x
    rw [aug, WT.le_slide, neg_neg, H.reward_shift_ref, pair_shift_right, ← WithTop.coe_add,
      neg_add, add_add_add_comm, neg_add_cancel, add_zero, add_comm, ← sub_eq_add_neg]
    exact H.aug_support ..

lemma hn_zero : hn h = 0 :=
  H.coneCost.hn_eq (by simp [H.zero]) fun _ => by simpa using H.nonneg _

lemma hn_recover {a : ℝ} (hx : h x ≤ a) :
    let m := ∑ i ∈ s, ν i
    dist (hn (aug ν R h s (fun i => R i x) 0)) (dil m x) ^ 2 ≤ 2 * m * a := by
  intro m
  let z := fun i => R i x
  let p := hn (aug ν R h s z 0)
  change dist p _ ^ 2 ≤ _
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => H.weights _
  have h1 : size p ≤ m * size x := by
    simpa only [z, size_zero, zero_add, fun i => (H.solar i).size, ← Finset.sum_mul]
      using H.hn_size s z 0
  have h2 := WithTop.coe_le_coe.mp ((H.aug_support s z 0 x).trans hx)
  simp only [reward_zero_ref, z, fun i => (H.solar i).charge_self, ← Finset.sum_mul] at h2
  change m * size x ^ 2 - pair x p ≤ a at h2
  rw [dist_sq_eq, size_dil hm, pair_comm, pair_dil_left hm]
  linarith only [pow_le_pow_left₀ (size_nonneg _) h1 2, mul_le_mul_of_nonneg_left h2 hm]

lemma hn_clean (hx : h x = 0) :
    hn (aug ν R h s (fun i => R i x) 0) = dil (∑ i ∈ s, ν i) x := by
  apply dist_le_zero.mp
  apply le_of_sq_le_sq _ le_rfl
  simpa only [mul_zero, sq] using H.hn_recover s x (a := 0) hx.le

lemma fee (hy : h y = 0) :
    ↑(∑ i ∈ s, ν i * (charge (R i) x (R i y) - pair x y) : ℝ) ≤ h x := by
  have h := H.aug_support s (fun i => R i y) 0 x
  rw [H.hn_clean _ _ hy, reward_zero_ref, pair_dil_right (Finset.sum_nonneg
    fun _ _ => H.weights _)] at h
  simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]

variable {x y}

lemma charge_clean (hx : h x = 0) (hy : h y = 0) {i} (hi : 0 < ν i) :
    charge (R i) x (R i y) = pair x y := by
  refine le_antisymm ?_ ((H.isSolar i).pair_le_charge ..)
  have g := WithTop.coe_le_coe.mp ((H.fee {i} x y hy).trans_eq
    (show h x = ↑(0 : ℝ) from hx))
  rw [Finset.sum_singleton] at g
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right g hi)

lemma dist_clean (hx : h x = 0) (hy : h y = 0) {i} (hi : 0 < ν i) :
    dist (R i x) (R i y) = dist x y := by
  refine le_antisymm ((H.isSolar i).dist_le ..) ?_
  have g := (H.isSolar i).four_point_charge x y (R i x) (R i y)
  rw [(H.isSolar i).charge_self, (H.isSolar i).charge_self, H.charge_clean hx hy hi,
    H.charge_clean hy hx hi, pair_comm y] at g
  nlinarith [dist_sq_eq x y, dist_nonneg (x := R i x) (y := R i y)]

lemma dil_clean (hx : h x = 0) (t : ℝ) : h (dil t x) = 0 := by
  rcases le_total 0 t with ht | ht
  · rw [H.homog ht, hx, mul_zero]
  · rw [dil_nonpos ht, H.zero]

lemma cadd_clean (hx : h x = 0) (hy : h y = 0) : h (cadd x y) = 0 :=
  le_antisymm ((H.cadd_le ..).trans (by rw [hx, hy, add_zero])) (H.nonneg _)

lemma isClosed_clean : IsClosed {x | h x = 0} := by
  have w x : h x ≤ 0 ↔ h x = 0 := ⟨fun hx => hx.antisymm (H.nonneg _), le_of_eq⟩
  simpa only [Set.preimage, Set.mem_Iic, w] using H.lsc.isClosed_preimage 0

end GoodHeight

end Conjectures.Bsd.SeedC03.HeckeWeil.AR

end
end
end FromHWARHeight

/- HW.G.Stage -/
noncomputable section FromHWGStage

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {P : Type}

structure Bare (ν : P → ℝ) where
  F : Frame
  [copies : Copies F]
  pos : ∀ v, 0 < ν v

  X : Web F
  [lat : Lat X]
  [blocks : Blocks X]
  [cone : Conic X]
  [tight : AllTight X]
  [trivialCenter : TrivialCenter X]

  Y : P → Web F
  [locLat : ∀ v, Lat (Y v)]
  [locBlocks : ∀ v, Blocks (Y v)]

  R : ∀ {A : F} (v : P), X A → Y v A
  solar {A : F} (v : P) : AxialSolar (R (A := A) v)
  R_act {A B : F} (v) (g : (Frame.Gate _ A B)) (x : X A) :
    R v ((Web.act _ g x)) = (Web.act _ g (R v x))
  R_ten {A B : F} (v) (x : X A) (y : X B) :
    R v ((Web.ten _ x y)) = (Web.ten _ (R v x) (R v y))
  R_stack {A : F} (v) (I : Slots) (x : I → X A) :
    R v (stack I x) = stack I (fun i => R v (x i))
  R_mix {A : F} (v) (I : Slots) (g : I.GLQ) (x : X ((Frame.box _ (F.copy I) A))) :
    R v (mix I g x) = mix I g (R v x)

instance bareCopies {v : P → ℝ} (b : Bare v) : Copies b.F := b.copies
instance bareLat {v : P → ℝ} (b : Bare v) : Lat b.X := b.lat
instance bareBlocks {v : P → ℝ} (b : Bare v) : Blocks b.X := b.blocks
instance bareCone {v : P → ℝ} (b : Bare v) : Conic b.X := b.cone
instance bareTight {v : P → ℝ} (b : Bare v) : AllTight b.X := b.tight
instance bareCenter {v : P → ℝ} (b : Bare v) : TrivialCenter b.X := b.trivialCenter
instance bareLocLat {v : P → ℝ} (b : Bare v) (p : P) : Lat (b.Y p) := b.locLat p
instance bareLocBlocks {v : P → ℝ} (b : Bare v) (p : P) : Blocks (b.Y p) := b.locBlocks p

variable {ν : P → ℝ}

abbrev HeightFn (S : Bare ν) := ∀ {A : S.F}, S.X A → WithTop ℝ

structure IsHeight (S : Bare ν) (h : HeightFn S) : Prop where
  arith {A : S.F} : Arithmetic ν S.R (h (A := A))
  h_act {A B : S.F} (g : (Frame.Gate _ A B)) (x : S.X A) : h ((Web.act _ g x)) = h x
  h_ten {A B : S.F} (x : S.X A) (y : S.X B) : h ((Web.ten _ x y)) = h x + h y
  h_stack {A : S.F} (I : Slots) (x : I → S.X A) :
    h (stack I x) = ↑((Fintype.card I : ℝ)⁻¹) * ∑ i, h (x i)
  h_mix {A : S.F} (I : Slots) (g : I.GLQ) (x : S.X ((Frame.box _ (S.F.copy I) A))) :
    h (mix I g x) = h x

structure Stage (ν : P → ℝ) extends Bare ν where
  h : HeightFn toBare
  isHeight : IsHeight toBare h

abbrev Stage.arith (S : Stage ν) {A : S.F} : Arithmetic ν S.R (S.h (A := A)) :=
  S.isHeight.arith

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromHWGStage

/- HW.G.Setup -/
noncomputable section FromHWGSetup

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {P : Type} {F : Frame} [Copies F]

structure Beam (X : Web F) (Y : P → Web F)
    [Lat X] [Blocks X] [Conic X] [∀ v, Lat (Y v)] [∀ v, Blocks (Y v)] where
  R : ∀ {A : F} (v : P), X A → Y v A
  solar {A : F} (v : P) : AxialSolar (R (A := A) v)
  R_act {A B : F} (v) (g : (Frame.Gate _ A B)) (x : X A) :
    R v ((Web.act _ g x)) = (Web.act _ g (R v x))
  R_ten {A B : F} (v) (x : X A) (y : X B) :
    R v ((Web.ten _ x y)) = (Web.ten _ (R v x) (R v y))
  R_stack {A : F} (v) (I : Slots) (x : I → X A) :
    R v (stack I x) = stack I (fun i => R v (x i))
  R_mix {A : F} (v) (I : Slots) (g : I.GLQ) (x : X ((Frame.box _ (F.copy I) A))) :
    R v (mix I g x) = mix I g (R v x)

variable {X : Web F} {Y : P → Web F}
    [Lat X] [Blocks X] [Conic X] [AllTight X] [TrivialCenter X]
    [∀ v, Lat (Y v)] [∀ v, Blocks (Y v)]

variable {ν : P → ℝ}

abbrev Beam.bare (b : Beam X Y) (pos : ∀ v, 0 < ν v) : Bare ν where
  F := F
  X := X
  Y := Y
  pos := pos
  R := b.R
  solar := b.solar
  R_act := b.R_act
  R_ten := b.R_ten
  R_stack := b.R_stack
  R_mix := b.R_mix

abbrev Bare.beam (S : Bare ν) : Beam S.X S.Y where
  R := S.R
  solar := S.solar
  R_act := S.R_act
  R_ten := S.R_ten
  R_stack := S.R_stack
  R_mix := S.R_mix

variable (X Y ν) in

structure Setup where
  pos : ∀ v, 0 < ν v
  beam : Beam X Y
  h : HeightFn (beam.bare pos)
  isHeight : IsHeight (beam.bare pos) h

abbrev Setup.stage (s : Setup X Y ν) : Stage ν where
  toBare := s.beam.bare s.pos
  h := s.h
  isHeight := s.isHeight

abbrev Stage.setup (S : Stage ν) : Setup S.X S.Y ν where
  pos := S.pos
  beam := S.beam
  h := S.h
  isHeight := S.isHeight

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromHWGSetup

/- HW.G.Subweb -/
noncomputable section FromHWGSubweb

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {F : Frame} {A B : F} {W : Web F}

class Subweb (s : ∀ A : F, Set (W A)) : Prop where
  act {A B : F} (g : (Frame.Gate _ A B)) {x : W A} : x ∈ s A → (Web.act _ g x) ∈ s B
  ten {A B : F} {x : W A} {y : W B} :
    x ∈ s A → y ∈ s B → (Web.ten _ x y) ∈ s ((Frame.box _ A B))

abbrev Web.sub (W : Web F) (s : ∀ A, Set (W A))
    [∀ A, Region.Pointed (s A)] [Subweb s] : Web F where
  Pt A := Region (s A)
  act g x := ⟨_, Subweb.act g x.mem⟩
  ten x y := ⟨_, Subweb.ten x.mem y.mem⟩
  act_id x := Region.ext (W.act_id x.val)
  act_seq g h x := Region.ext (W.act_seq g h x.val)
  act_par g h x y := Region.ext (W.act_par g h x.val y.val)
  act_swap x y := Region.ext (W.act_swap x.val y.val)
  act_assoc x y z := Region.ext (W.act_assoc x.val y.val z.val)
  act_unitor x := Region.ext (W.act_unitor x.val)
  act_zero g := Region.ext (W.act_zero g)
  dist_act g x y := W.dist_act g x.val y.val
  ten_zero A B := Region.ext (W.ten_zero A B)
  dist_ten_r x x' y := W.dist_ten_r x.val x'.val y.val

namespace Subweb

class ArrayClosed [Copies F] [BlockData W] (s : ∀ A, Set (W A)) : Prop where
  stack_mem (I : Slots) {A : F} (x : I → W A) (hx : ∀ i, x i ∈ s A) :
    stack I x ∈ s ((Frame.box _ (F.copy I) A))
  mix_mem (I : Slots) {A : F} (g : I.GLQ) {x : W ((Frame.box _ (F.copy I) A))}
      (hx : x ∈ s ((Frame.box _ (F.copy I) A))) :
    mix I g x ∈ s ((Frame.box _ (F.copy I) A))

variable {s : ∀ A, Set (W A)} [∀ A, Region.Pointed (s A)] [Subweb s]

@[simp] lemma val_act (g : (Frame.Gate _ A B)) (x : W.sub s A) :
    ((Web.act _ g x)).val = (Web.act _ g x.val) := rfl

@[simp] lemma val_ten (x : W.sub s A) (y : W.sub s B) :
    ((Web.ten _ x y)).val = (Web.ten _ x.val y.val) := rfl

lemma center_val (x : W.sub s A) : Center x.val ↔ Center x := Iff.rfl

@[simp] lemma val_powPt (x : W.sub s A) (n : ℕ) :
    (powPt x n).val = powPt x.val n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (Web.ten _ x.val ((powPt x n).val)) = (Web.ten _ x.val (powPt x.val n))
    rw [ih]

@[simp] lemma val_zero : (0 : W.sub s A).val = 0 := rfl

instance [Curved W] : Curved (W.sub s) where
  ambient A := by
    obtain ⟨X, c, f, h⟩ := Curved.ambient (W := W) A
    exact ⟨X, c, _, h.comp Region.isometry_val⟩

instance [CompleteCat W] [∀ A, Region.Geo (s A)] : CompleteCat (W.sub s) where
  comparison A := inferInstanceAs (Conjectures.Bsd.SeedC03.Transcendence.Schanuel.CAT.Space (Region (s A)))
  complete A := inferInstanceAs (CompleteSpace (Region (s A)))

@[simp] lemma val_chord [CompleteCat W] [∀ A, Region.Geo (s A)] (x y : W.sub s A) (t) :
    (chord x y t).val = chord x.val y.val t :=
  Region.val_chord ..

section
variable [Copies F] [BlockData W] [ArrayClosed s]

instance : BlockData (W.sub s) where
  stack I _ x := ⟨_, ArrayClosed.stack_mem I (fun i => (x i).val) (fun i => (x i).mem)⟩
  mix I _ g x := ⟨_, ArrayClosed.mix_mem I g x.mem⟩

@[simp] lemma val_stack (I : Slots) (x : I → W.sub s A) :
    (stack I x).val = stack I (fun i => (x i).val) := rfl

@[simp] lemma val_mix (I : Slots) (g : I.GLQ) (x : W.sub s ((Frame.box _ (F.copy I) A))) :
    (mix I g x).val = mix I g x.val := rfl

lemma val_pairStack (x y : W.sub s A) :
    ((pairStack x y)).val = ((pairStack x.val y.val)) := by
  unfold pairStack
  rw [val_stack]
  congr 1
  funext i
  cases i <;> rfl

private lemma val_stack_only (I : Slots) (i : I) (x u : W.sub s A) :
    (stack I (I.only i x u)).val = stack I (I.only i x.val u.val) := by
  rw [val_stack]
  congr 1
  funext j
  unfold Slots.only
  split <;> rfl

end

variable [Lat W] [∀ A, Region.Geo (s A)] [∀ A, Region.Lat (s A)]
  [∀ A, Region.ShiftClosed (s A)]

instance : Lat (W.sub s) where
  kit A := LatKit.of (Region (s A))
  rate_one A := Lat.rate_one (W := W) A
  act_inf g x y := Region.ext (Lat.act_inf g x.val y.val)
  act_shift g x t := Region.ext (Lat.act_shift g x.val t)
  inf_ten x x' y := Region.ext (Lat.inf_ten x.val x'.val y.val)
  sup_ten x x' y := Region.ext (Lat.sup_ten x.val x'.val y.val)
  shift_ten x t y := Region.ext (Lat.shift_ten x.val t y.val)

instance [∀ A, Region.NoTail (s A)] : AllTight (W.sub s) where
  tight {A} x := bt_tight (X := Region (s A)) x

instance [Conic W] [∀ A, Region.DilClosed (s A)] : Conic (W.sub s) where
  cone A := ConeKit.of (Region (s A))

instance [TrivialCenter W] : TrivialCenter (W.sub s) where
  center x hx := TrivialCenter.center x.val hx

@[simp] lemma val_inf (x y : W.sub s A) : (x ⊓ y).val = x.val ⊓ y.val := rfl
@[simp] lemma val_sup (x y : W.sub s A) : (x ⊔ y).val = x.val ⊔ y.val := rfl
@[simp] lemma val_shift (x : W.sub s A) (t) : (shift x t).val = shift x.val t := rfl
@[simp] lemma val_anchor (t) : (anchor t : W.sub s A).val = anchor t := rfl

@[simp] lemma val_dil [Conic W] [∀ A, Region.DilClosed (s A)]
    (t) (x : W.sub s A) : (dil t x).val = dil t x.val := rfl

variable [Copies F] [Blocks W] [ArrayClosed s]

instance : Blocks (W.sub s) where
  stack_inf I _ x y := Region.ext (Blocks.stack_inf I (fun i => (x i).val) (fun i => (y i).val))
  stack_sup I _ x y := Region.ext (Blocks.stack_sup I (fun i => (x i).val) (fun i => (y i).val))
  stack_shift I _ x t := Region.ext (Blocks.stack_shift I (fun i => (x i).val) t)
  dist_stack I _ x y := Blocks.dist_stack I (fun i => (x i).val) (fun i => (y i).val)
  stack_const I _ x := Region.ext (Blocks.stack_const I x.val)
  stack_ten I _ _ x y := Region.ext (Blocks.stack_ten I (fun i => (x i).val) y.val)
  ctrl_stack I _ _ g x := Region.ext (Blocks.ctrl_stack I g (fun i => (x i).val))
  perm_stack I J _ e x := Region.ext (Blocks.perm_stack I J e (fun i => (x i).val))
  fuse_stack I J _ x := Region.ext (Blocks.fuse_stack I J (fun i j => (x i j).val))
  mix_id I _ x := Region.ext (Blocks.mix_id I x.val)
  mix_trans I _ g h x := Region.ext (Blocks.mix_trans I g h x.val)
  mix_inf I _ g x y := Region.ext (Blocks.mix_inf I g x.val y.val)
  mix_shift I _ g x t := Region.ext (Blocks.mix_shift I g x.val t)
  dist_mix I _ g x y := Blocks.dist_mix I g x.val y.val
  mix_act I _ _ g e x := Region.ext (Blocks.mix_act I g e x.val)
  mix_ten I _ _ g x y := Region.ext (Blocks.mix_ten I g x.val y.val)
  mix_const I _ g x := Region.ext (Blocks.mix_const I g x.val)
  mix_only I _ g i j hg x u h := by
    apply Region.ext
    rw [val_mix, val_stack_only, val_stack_only]
    exact Blocks.mix_only I g i j hg x.val u.val h
  shear_elim x y u v h₁ h₂ h₃ h₄ := by
    have h := Blocks.shear_elim x.val y.val u.val v.val h₁ h₂ h₃ h₄
    constructor
    · apply Region.ext
      have hs : (shear x y).val = shear x.val y.val :=
        congrArg (mix Slots.two Slots.boolShear) (val_pairStack x y)
      exact (congrArg₂ (· ⊓ ·) hs (val_pairStack v u)).trans
        (h.1.trans (val_pairStack (x ⊓ y) u).symm)
    · apply Region.ext
      have hs : (shear x y).val = shear x.val y.val :=
        congrArg (mix Slots.two Slots.boolShear) (val_pairStack x y)
      exact (congrArg₂ (· ⊔ ·) hs (val_pairStack v u)).trans
        (h.2.trans (val_pairStack v (x ⊔ y)).symm)

end Subweb

def centerSet (W : Web F) (A : F) : Set (W A) := {x | Center x}

instance : Region.Pointed (centerSet W A) := ⟨center_zero⟩
instance [CompleteCat W] : Region.Geo (centerSet W A) :=
  ⟨isClosed_center, fun _ h _ k t => Center.chord h k t⟩

instance [CompleteCat W] : Subweb (centerSet W) where
  act g _ h := Center.act h g
  ten := Center.ten

abbrev Web.center (W : Web F) [CompleteCat W] : Web F := W.sub (centerSet W)

instance [Lat W] : Subweb (fun A => tightSet (W A)) where
  act g _ h := Tight.gact h g
  ten := Tight.gten

abbrev Web.tight (W : Web F) [Lat W] : Web F := W.sub fun A => tightSet (W A)

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromHWGSubweb

/- HW.G.Stack -/
noncomputable section FromHWGStack

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Finset Filter
open scoped BigOperators Topology

lemma tendsto_avg {ι : Type*} [Fintype ι] {α : Type*} {l : Filter α}
    {f : α → ι → ℝ} {y : ι → ℝ}
    (h : ∀ i, Tendsto (fun t => f t i) l (𝓝 (y i))) :
    Tendsto (fun t => 𝔼 i, f t i) l (𝓝 (𝔼 i, y i)) := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  exact (tendsto_finsetSum _ fun i _ => h i).div_const _

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Blocks W] {A B : F}
variable (I : Slots)

open Blocks Web

lemma stack_congr {x y : I → W A} (h : ∀ i, x i = y i) :
    stack I x = stack I y := congrArg (stack I) (funext h)

@[simp] lemma stack_zero : stack I (fun _ => (0 : W A)) = 0 := by simp [stack_const]
@[simp] lemma stack_zero' : stack I (0 : I → W A) = 0 := stack_zero I

lemma dist_sq_stack (x y : I → W A) :
    dist (stack I x) (stack I y) ^ 2 = 𝔼 i, dist (x i) (y i) ^ 2 := by
  rw [dist_stack, Fintype.expect_eq_sum_div_card]

@[simp] lemma stack_eq_iff (x y : I → W A) :
    stack I x = stack I y ↔ ∀ i, x i = y i := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, dist_sq_stack,
      expect_eq_zero_iff_of_nonneg (by intros; positivity)]
  simp

@[simp] lemma stack_le_iff (x y : I → W A) :
    stack I x ≤ stack I y ↔ ∀ i, x i ≤ y i := by
  rw [← inf_eq_left, ← stack_inf, stack_eq_iff]
  simp

lemma stack_mono {x y : I → W A} (h : ∀ i, x i ≤ y i) :
    stack I x ≤ stack I y := (stack_le_iff ..).mpr h

@[simp] lemma stack_anchor (r : ℝ) :
    stack I (fun _ => (anchor r : W A)) = anchor r := by
  simp [anchor, stack_shift]

lemma size_sq_stack (x : I → W A) :
    size (stack I x) ^ 2 = 𝔼 i, size (x i) ^ 2 := by
  simpa [size] using dist_sq_stack I x 0

lemma pair_stack (x y : I → W A) :
    pair (stack I x) (stack I y) = 𝔼 i, pair (x i) (y i) := by
  simp only [pair, size_sq_stack, dist_sq_stack, ← expect_div,
    expect_sub_distrib, expect_add_distrib]

lemma len_stack (x : I → W A) :
    len (stack I x) = 𝔼 i, len (x i) := by
  simpa using pair_stack I x (fun _ => anchor 1)

lemma dist_stack_eq (x y : I → W A) :
    dist (stack I x) (stack I y) = √(𝔼 i, dist (x i) (y i) ^ 2) := by
  rw [← dist_sq_stack, Real.sqrt_sq dist_nonneg]

lemma dist_stack_le {x y : I → W A} {r : ℝ} (h : ∀ i, dist (x i) (y i) ≤ r) :
    dist (stack I x) (stack I y) ≤ r := by
  inhabit I.idx
  apply le_of_sq_le_sq _ (dist_nonneg.trans (h default))
  rw [dist_sq_stack]
  exact expect_le univ_nonempty fun i _ => pow_le_pow_left₀ dist_nonneg (h i) _

lemma continuous_stack : Continuous (stack I (A := A) (W := W)) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul]
  exact dist_stack_le I fun i => dist_le_pi_dist x y i

lemma tendsto_stack {α : Type*} {l : Filter α} {x : α → I → W A} {y}
    (h : ∀ i, Tendsto (fun t => x t i) l (𝓝 (y i))) :
    Tendsto (fun t => stack I (x t)) l (𝓝 (stack I y)) :=
  ((continuous_stack I).tendsto y).comp (tendsto_pi_nhds.mpr h)

lemma stack_chord (x y : I → W A) (t : unitInterval) :
    stack I (fun i => chord (x i) (y i) t) = chord (stack I x) (stack I y) t := by
  apply eq_chord
  · apply le_of_sq_le_sq _ (mul_nonneg (unitInterval.nonneg _) dist_nonneg)
    simp [mul_pow, dist_sq_stack, dist_chord_left, ← mul_expect]
  · apply le_of_sq_le_sq _ (mul_nonneg (unitInterval.one_minus_nonneg _) dist_nonneg)
    simp [mul_pow, dist_sq_stack, dist_chord_right, ← mul_expect]

lemma stack_dil [Conic W] (x : I → W A) (s : ℝ) :
    stack I (fun i => dil s (x i)) = dil s (stack I x) := by
  refine radial_extends (fun s x i => dil s (x i))
    (by intros; funext; simp [dil_nonpos, *])
    (by intro _ h _; funext; simp [inv_dil_dil h])
    (stack I) ?_ s x
  intro t z
  simp only [← chord_zero_left, stack_chord, stack_zero]

lemma stack_cadd [Conic W] (x y : I → W A) :
    stack I (fun i => cadd (x i) (y i)) = cadd (stack I x) (stack I y) := by
  simp [cadd_eq, stack_dil, stack_chord]

lemma clip_stack (x : I → W A) (a b : ℝ) :
    clip (stack I x) a b = stack I (fun i => clip (x i) a b) := by
  simp [clip, stack_sup, stack_inf]

lemma inCap_stack {x : I → W A} {a b} (h : ∀ i, InCap a b (x i)) :
    InCap a b (stack I x) :=
  ⟨by simpa using stack_mono I fun i => (h i).1, by simpa using stack_mono I fun i => (h i).2⟩

lemma tight_stack {x : I → W A} (h : ∀ i, Tight (x i)) : Tight (stack I x) :=
  isClosed_tight.mem_of_tendsto (tendsto_stack I fun i => (h i).tendsto_clip)
    (Eventually.of_forall fun _ => by rw [← clip_stack]; exact (capped_clip ..).tight)

lemma coupling_stack (x x' : I → W A) (y y' : W B) :
    coupling (stack I x) (stack I x') y y' = 𝔼 i, coupling (x i) (x' i) y y' := by
  unfold coupling
  rw [← W.dist_act (F.assoc ..)]
  simp [stack_ten, dist_sq_stack, expect_sub_distrib]

section
omit [Copies F] [Blocks W]

lemma size_sq_dev (x : W A) : size (dev x) ^ 2 = size x ^ 2 - len x ^ 2 := by
  simpa [size] using dist_sq_dev x 0

lemma coupling_dev (x x' : W A) (hx : Center (dev x)) (hx' : Center (dev x'))
    (y y' : W B) :
    coupling x x' y y' = 2 * (len x - len x') * (len y - len y') := by
  rw [coupling, dist_sq_ten_dev hx hx']
  ring

lemma center_dev_iff (x : W A) :
    Center (dev x) ↔ coupling x 0 x 0 = 2 * len x * len x := by
  unfold Center coupling
  rw [← dev_ten, size_sq_dev, size_sq_dev, len_ten, ten_zero]
  unfold size
  constructor <;> intro h <;> linarith

lemma Center.dev_center {x : W A} (hx : Center x) : Center (G.dev x) := by rwa [hx.dev]

lemma center_iff_dev (x : W A) : Center x ↔ Center (dev x) ∧ len x = 0 :=
  ⟨fun h => ⟨h.dev_center, h.len_zero⟩, fun ⟨h, e⟩ => by simpa [dev, e] using h⟩
end

lemma center_dev_stack {x : I → W A} (h : ∀ i, Center (dev (x i))) :
    Center (dev (stack I x)) := by
  rw [center_dev_iff, ← stack_zero I, coupling_stack]
  rw [stack_zero]
  refine (expect_congr rfl fun i _ => coupling_dev _ 0 (h i) (by simp) _ _).trans ?_
  simp [len_stack, ← expect_mul, ← mul_expect]

lemma center_stack {x : I → W A} (h : ∀ i, Center (x i)) :
    Center (stack I x) :=
  (center_iff_dev _).mpr ⟨center_dev_stack I (fun i => (h i).dev_center),
    by simp [len_stack, fun i => (h i).len_zero]⟩

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromHWGStack

/- HW.G.Mix -/
noncomputable section FromHWGMix

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Blocks Web

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Blocks W] {A B : F}
variable (I : Slots) (g : I.GLQ) (x y : W ((Frame.box _ (F.copy I) A)))

lemma isometry_mix : Isometry (mix I g (A := A) (W := W)) :=
  Isometry.of_dist_eq (dist_mix I g)

lemma continuous_mix : Continuous (mix I g (A := A) (W := W)) :=
  (isometry_mix I g).continuous

lemma mix_ten_zero (z : W A) : mix I g ((Web.ten _ 0 z)) = (Web.ten _ 0 z) := by
  rw [← stack_const, mix_const]

@[simp] lemma mix_zero : mix I g (W.o ((Frame.box _ (F.copy I) A))) = 0 := by
  simpa using mix_ten_zero I g (0 : W A)

@[simp] lemma mix_anchor (t : ℝ) :
    mix I g (anchor t : W ((Frame.box _ (F.copy I) A))) = anchor t := by
  simp [anchor, mix_shift]

@[simp] lemma size_mix : size (mix I g x) = size x := by
  simpa [size] using dist_mix I g x (W.o _)

@[simp] lemma pair_mix : pair (mix I g x) (mix I g y) = pair x y := by
  simp [pair, dist_mix]

@[simp] lemma len_mix : len (mix I g x) = len x := by
  simpa using pair_mix I g x (anchor 1)

@[simp] lemma dev_mix : dev (mix I g x) = mix I g (dev x) := by
  simp [dev, mix_shift]

@[simp] lemma mix_symm : mix I g.symm (mix I g x) = x := by
  rw [← mix_trans, LinearEquiv.self_trans_symm, mix_id]

@[simp] lemma mix_symm' : mix I g (mix I g.symm x) = x := mix_symm I g.symm x

@[simp] lemma mix_le_iff : mix I g x ≤ mix I g y ↔ x ≤ y := by
  simp only [← inf_eq_left, ← mix_inf, (isometry_mix I g).injective.eq_iff]

def mixOrd : W ((Frame.box _ (F.copy I) A)) ≃o W ((Frame.box _ (F.copy I) A)) where
  toFun := mix I g
  invFun := mix I g.symm
  left_inv := mix_symm I g
  right_inv := mix_symm' I g
  map_rel_iff' := mix_le_iff I g _ _

lemma mix_sup : mix I g (x ⊔ y) = mix I g x ⊔ mix I g y :=
  map_sup (mixOrd I g) x y

lemma mix_chord (t : unitInterval) :
    mix I g (chord x y t) = chord (mix I g x) (mix I g y) t :=
  ((fraction_chord x y t).map (isometry_mix I g)).eq

lemma mix_dil [Conic W] (s : ℝ) : mix I g (dil s x) = dil s (mix I g x) := by
  refine radial_extends dil (fun _ h _ => by simp [dil_nonpos h])
    (fun _ h => inv_dil_dil h) (mix I g) ?_ s x
  intro t z
  rw [← chord_zero_left, mix_chord, mix_zero, chord_zero_left]

lemma mix_cadd [Conic W] : mix I g (cadd x y) = cadd (mix I g x) (mix I g y) := by
  simp [cadd_eq, mix_dil, mix_chord]

lemma clip_mix (a b : ℝ) : clip (mix I g x) a b = mix I g (clip x a b) := by
  simp [clip, mix_sup, mix_inf]

lemma coupling_mix (z w : W B) :
    coupling (mix I g x) (mix I g y) z w = coupling x y z w := by
  unfold coupling
  rw [← W.dist_act (F.assoc ..), ← mix_ten, ← mix_ten, dist_mix, dist_act, dist_mix]

@[simp] lemma center_mix : Center (mix I g x) ↔ Center x := by
  rw [center_iff_coupling, center_iff_coupling, ← mix_zero I g,
    coupling_mix, coupling_comm, coupling_mix, mix_zero]

variable {x}

lemma tight_mix (hx : Tight x) : Tight (mix I g x) := by
  apply isClosed_tight.mem_of_tendsto (((continuous_mix I g).tendsto _).comp hx.tendsto_clip)
  exact Filter.Eventually.of_forall fun _ => by
    rw [Function.comp_apply, ← clip_mix]
    exact (capped_clip ..).tight

instance : Subweb.ArrayClosed (fun A => tightSet (W A)) where
  stack_mem I _ _ := tight_stack I
  mix_mem I _ g := tight_mix I g

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromHWGMix

/- HW.G.Shear -/
noncomputable section FromHWGShear

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Blocks

def Slots.lr {X : Sort*} (x y : X) : two → X
  | false => x
  | true => y

@[simp] lemma Slots.lr_false {X : Sort*} (x y : X) : lr x y false = x := rfl
@[simp] lemma Slots.lr_true {X : Sort*} (x y : X) : lr x y true = y := rfl

open Slots

open scoped BigOperators

lemma avg_two (f : two → ℝ) : 𝔼 i, f i = (f false + f true) / 2 := by
  change (𝔼 i : Bool, f i) = _
  rw [Fintype.expect_eq_sum_div_card]
  simp [add_comm]

lemma Slots.only_left {X : Sort*} (x u : X) : two.only false x u = lr x u := by
  funext i; cases i <;> simp [only]

lemma Slots.only_right {X : Sort*} (x u : X) : two.only true x u = lr u x := by
  funext i; cases i <;> simp [only]

lemma boolShear_single : two.Single boolShear true true := by
  refine ⟨1, ?_⟩
  rw [Slots.only_right]
  funext i; cases i
  · rfl
  · exact zero_add _

variable {F : Frame} [Copies F] {W : Web F} [Lat W] [Blocks W] {A B : F}
variable (x y z w : W A)

lemma pairStack_eq : (pairStack x y) = stack two (lr x y) := rfl

lemma stack_two (x : two → W A) : stack two x = (pairStack (x false) (x true)) := by
  rw [pairStack_eq]
  exact stack_congr two (by intro i; cases i <;> rfl)

lemma forall_two {p : two → Prop} : (∀ i, p i) ↔ p false ∧ p true :=
  ⟨fun h => ⟨h _, h _⟩, fun h i => by
    cases i
    · exact h.1
    · exact h.2⟩

@[simp] lemma pairStack_eq_iff : (pairStack x y) = (pairStack z w) ↔ x = z ∧ y = w := by
  rw [pairStack_eq, pairStack_eq, stack_eq_iff, forall_two]
  rfl

@[simp] lemma pairStack_le_iff : (pairStack x y) ≤ (pairStack z w) ↔ x ≤ z ∧ y ≤ w := by
  rw [pairStack_eq, pairStack_eq, stack_le_iff, forall_two]
  rfl

lemma pairStack_self : (pairStack x x) = (Web.ten _ 0 x) := by
  rw [← stack_const, stack_two]

lemma pairStack_inf : ((pairStack x y)) ⊓ ((pairStack z w)) = (pairStack (x ⊓ z) (y ⊓ w)) := by
  rw [pairStack_eq, pairStack_eq, ← stack_inf, stack_two]; rfl

lemma pairStack_sup : ((pairStack x y)) ⊔ ((pairStack z w)) = (pairStack (x ⊔ z) (y ⊔ w)) := by
  rw [pairStack_eq, pairStack_eq, ← stack_sup, stack_two]; rfl

lemma shift_pairStack (t : ℝ) : shift ((pairStack x y)) t = (pairStack (shift x t) (shift y t)) := by
  rw [pairStack_eq, ← stack_shift, stack_two]; rfl

lemma dil_pairStack [Conic W] (t : ℝ) : dil t ((pairStack x y)) = (pairStack (dil t x) (dil t y)) := by
  rw [pairStack_eq, ← stack_dil, stack_two]; rfl

lemma pairStack_ten (z : W B) :
    (Web.act _ (F.assoc _ _ _) (((Web.ten _ (((pairStack x y))) z)))) = (pairStack (((Web.ten _ x z))) (((Web.ten _ y z)))) := by
  rw [pairStack_eq, stack_ten, stack_two]; rfl

lemma shear_ten (z : W B) :
    (Web.act _ (F.assoc _ _ _) (((Web.ten _ (shear x y) z)))) = shear ((Web.ten _ x z)) ((Web.ten _ y z)) := by
  rw [shear, ← mix_ten, pairStack_ten]

lemma len_pairStack : len ((pairStack x y)) = (len x + len y) / 2 := by
  simp only [pairStack_eq, len_stack]
  rw [avg_two]; rfl

lemma dist_sq_pairStack :
    dist ((pairStack x y)) ((pairStack z w)) ^ 2 = (dist x z ^ 2 + dist y w ^ 2) / 2 := by
  simp only [pairStack_eq, dist_sq_stack]
  rw [avg_two]; rfl

lemma pair_pairStack :
    pair ((pairStack x y)) ((pairStack z w)) = (pair x z + pair y w) / 2 := by
  simp only [pairStack_eq, pair_stack]
  rw [avg_two]; rfl

lemma shear_iff : shear x y = (pairStack x y) ↔ x ≤ y := by
  constructor
  · intro h
    have e := (shear_elim x y _ _ inf_le_left inf_le_right le_sup_left le_sup_right).1
    rw [h, pairStack_inf, pairStack_eq_iff, inf_sup_self] at e
    exact inf_eq_left.mp e.1.symm
  · intro h
    simpa only [Slots.only_right] using!
      mix_only two boolShear true true boolShear_single y x h

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromHWGShear

/- HW.G.Beam -/
noncomputable section FromHWGBeam

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

open Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {P : Type} {F : Frame} [Copies F]
variable {X : Web F} {Y : P → Web F}
    [Lat X] [Blocks X] [Conic X] [∀ v, Lat (Y v)] [∀ v, Blocks (Y v)]

namespace Beam

variable (b : Beam X Y) {A : F} (v : P)

@[simp] lemma center (x : X A) : Center (b.R v x) ↔ Center x := by
  unfold Center
  rw [← b.R_ten, (b.solar v).size, (b.solar v).size]

lemma pairStack (x y : X A) : b.R v ((pairStack x y)) = (pairStack (b.R v x) (b.R v y)) := by
  rw [pairStack_eq, b.R_stack, stack_two]; rfl

lemma R_shear (x y : X A) : b.R v (shear x y) = shear (b.R v x) (b.R v y) := by
  rw [shear, shear, b.R_mix, pairStack]

lemma mono : Monotone (b.R (A := A) v) := by
  intro x y h
  rw [← shear_iff, ← b.R_shear, (shear_iff ..).mpr h, pairStack]

end Beam

namespace Bare

variable {ν : P → ℝ} (S : Bare ν) {A : S.F} (v : P)

@[simp] lemma R_zero : S.R v (0 : S.X A) = 0 := (S.solar v).zero
@[simp] lemma R_anchor (s) : S.R v (anchor s : S.X A) = anchor s := (S.solar v).anchor s

variable (x y : S.X A)

lemma R_pairStack : S.R v ((pairStack x y)) = (pairStack (S.R v x) (S.R v y)) := S.beam.pairStack ..
lemma R_shear : S.R v (shear x y) = shear (S.R v x) (S.R v y) := S.beam.R_shear ..
lemma R_shift (s) : S.R v (shift x s) = shift (S.R v x) s := (S.solar v).shift x s

@[simp] lemma len_R : len (S.R v x) = len x := (S.solar v).len x
@[simp] lemma size_R : size (S.R v x) = size x := (S.solar v).size x
@[simp] lemma center_R : Center (S.R v x) ↔ Center x := S.beam.center ..

lemma dev_R : dev (S.R v x) = S.R v (dev x) := by simp [dev, R_shift]

lemma center_dev_R : Center (dev (S.R v x)) := by simp [dev_R, center_dev]

lemma centered_R : Center (shift (S.R v x) (-len x)) := by
  simpa [dev] using S.center_dev_R v x

lemma mono : Monotone (S.R (A := A) v) := S.beam.mono v

lemma ordered : OrderedSolar (S.R (A := A) v) := ⟨S.solar v, S.mono v⟩

lemma R_powPt (n : ℕ) : S.R v (powPt x n) = powPt (S.R v x) n := by
  induction n with
  | zero => exact R_zero ..
  | succ n ih => rw [powPt_succ, powPt_succ, R_ten, ih]

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Bare

end
end
end FromHWGBeam

/- HW.G.Recode -/
noncomputable section FromHWGRecode

section
noncomputable section

namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

namespace Frame

variable {F : Frame} {A B C : F}

@[simp] lemma seq_cancel_left (g : (Frame.Gate _ A B)) (h i : (Frame.Gate _ B C)) :
    ((Frame.seq _ g h) = (Frame.seq _ g i)) ↔ h = i := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  simpa [← seq_seq] using congrArg ((Frame.seq _ (Frame.inv _ g) ·)) e

@[simp] lemma seq_cancel_right (g h : (Frame.Gate _ A B)) (i : (Frame.Gate _ B C)) :
    ((Frame.seq _ g i) = (Frame.seq _ h i)) ↔ g = h := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  simpa [seq_seq] using congrArg ((Frame.seq _ · (Frame.inv _ i))) e

lemma seq_eq_iff_inv (g : (Frame.Gate _ A B)) (h : (Frame.Gate _ B C)) (i : (Frame.Gate _ A C)) :
    ((Frame.seq _ g h) = i) ↔ h = (Frame.seq _ (Frame.inv _ g) i) := by
  rw [← seq_cancel_left g h, ← seq_seq, seq_inv, id_seq]

lemma seq_eq_iff_inv' (g : (Frame.Gate _ A B)) (h : (Frame.Gate _ B C)) (i : (Frame.Gate _ A C)) :
    ((Frame.seq _ g h) = i) ↔ g = (Frame.seq _ i (Frame.inv _ h)) := by
  rw [← seq_cancel_right g _ h, seq_seq, inv_seq_self, seq_id]

end Frame

namespace Recode

open Frame

variable {F G H : Frame} {A B C D : F}
variable (r : Recode F G)

lemma map_inv (g : (Frame.Gate _ A B)) :
    r.map (Frame.inv _ g) = (Frame.inv _ (r.map g)) :=
  eq_inv_of_seq _ _ (by rw [← map_seq, seq_inv, map_id])

lemma map_par (g : (Frame.Gate _ A B)) (h : (Frame.Gate _ C D)) :
    r.map ((Frame.par _ g h)) =
      (Frame.seq _ (Frame.inv _ (r.zip A C)) (Frame.seq _ (Frame.par _ (r.map g) (r.map h)) (r.zip B D))) :=
  (seq_eq_iff_inv ..).mp (r.zip_par ..)

lemma map_swap (A B : F) :
    r.map (F.swap A B) =
      (Frame.seq _ (Frame.inv _ (r.zip A B)) (Frame.seq _ (G.swap (r A) (r B)) (r.zip B A))) :=
  (seq_eq_iff_inv ..).mp (r.zip_swap ..)

lemma map_assoc (A B C : F) :
    r.map (F.assoc A B C) =
      (Frame.seq _ (Frame.inv _ (r.zip _ C)) (Frame.seq _ (Frame.inv _ (((Frame.par _ (r.zip A B) (G.id _))))) (Frame.seq _ (G.assoc _ _ _)
        (Frame.seq _ (Frame.par _ (G.id _) (r.zip B C)) (r.zip A _))))) :=
  (seq_eq_iff_inv ..).mp ((seq_eq_iff_inv ..).mp (r.zip_assoc ..))

lemma map_unitor (A : F) :
    r.map (F.unitor A) =
      (Frame.seq _ (Frame.inv _ (r.zip A _)) (Frame.seq _ (Frame.inv _ (((Frame.par _ (G.id _) r.start)))) (G.unitor _))) :=
  (seq_eq_iff_inv ..).mp ((seq_eq_iff_inv ..).mp (r.zip_unitor ..))

lemma forall_zip {ω} (p : G.L (r ((Frame.box _ A B))) ω → Prop) :
    (∀ z, p z) ↔ ∀ x y, p (G.eval (r.zip A B) ω (G.pack (x, y))) := by
  rw [← (G.eval (r.zip A B) ω).forall_congr_right, forall_pack]

lemma forall_start {ω} (p : G.L (r F.unit) ω → Prop) :
    (∀ z, p z) ↔ p (G.eval r.start ω (G.dot ω)) := by
  rw [← (G.eval r.start ω).forall_congr_right, forall_dot]

end Recode

namespace Recode

open Frame

variable {F G H : Frame} {A B C D : F}
variable (r : Recode F G)

lemma zip_shuffle (A B C D : F) :
    (Frame.seq _ (Frame.par _ (r.zip A B) (r.zip C D)) (Frame.seq _ (r.zip _ _) (r.map (F.shuffle A B C D)))) =
      (Frame.seq _ (G.shuffle _ _ _ _) (Frame.seq _ (Frame.par _ (r.zip A C) (r.zip B D)) (r.zip _ _))) := by
  (apply Frame.faithful <;> simp [Frame.forall_pack, Frame.forall_dot, Recode.forall_zip, Recode.forall_start, Recode.map_par, Recode.map_assoc, Recode.map_unitor, Recode.map_swap, Recode.map_seq, Recode.map_id, Recode.map_inv, Frame.shuffle])

abbrev trans (r : Recode F G) (s : Recode G H) : Recode F H where
  obj A := s (r A)
  map g := s.map (r.map g)
  zip A B := (Frame.seq _ (s.zip (r A) (r B)) (s.map (r.zip A B)))
  start := (Frame.seq _ s.start (s.map r.start))
  map_id A := by rw [map_id, map_id]
  map_seq g h := by rw [map_seq, map_seq]
  zip_par g h := by
    rw [seq_seq, ← map_seq, r.zip_par, s.map_seq, ← seq_seq, s.zip_par, seq_seq]
  zip_swap A B := by
    rw [seq_seq, ← map_seq, r.zip_swap, s.map_seq, ← seq_seq, s.zip_swap, seq_seq]
  zip_assoc A B C := by (apply Frame.faithful <;> simp [Frame.forall_pack, Frame.forall_dot, Recode.forall_zip, Recode.forall_start, Recode.map_par, Recode.map_assoc, Recode.map_unitor, Recode.map_swap, Recode.map_seq, Recode.map_id, Recode.map_inv])
  zip_unitor A := by (apply Frame.faithful <;> simp [Frame.forall_pack, Frame.forall_dot, Recode.forall_zip, Recode.forall_start, Recode.map_par, Recode.map_assoc, Recode.map_unitor, Recode.map_swap, Recode.map_seq, Recode.map_id, Recode.map_inv])

variable (s : Recode G H)

lemma trans_obj (A) : r.trans s A = s (r A) := rfl

lemma trans_map (g : (Frame.Gate _ A B)) : (r.trans s).map g = s.map (r.map g) := rfl

lemma trans_zip (A B) :
    (r.trans s).zip A B = (Frame.seq _ (s.zip (r A) (r B)) (s.map (r.zip A B))) := rfl

lemma trans_start : (r.trans s).start = (Frame.seq _ s.start (s.map r.start)) := rfl

lemma ext {r r' : Recode F G} (obj : r.obj = r'.obj)
    (ma : ∀ {A B} (g : (Frame.Gate _ A B)), r.map g ≍ r'.map g)
    (zip : ∀ A B, r.zip A B ≍ r'.zip A B)
    (start : r.start ≍ r'.start) : r = r' := by
  cases r; cases r'; cases obj
  simp only [heq_eq_eq] at ma zip start
  congr
  · funext A B g; exact ma _
  · funext A B; exact zip ..

lemma trans_assoc {K : Frame} (t : Recode H K) :
    (r.trans s).trans t = r.trans (s.trans t) := by
  refine ext rfl (fun _ => HEq.rfl) ?_ ?_
  · intro A B
    simp [trans, seq_seq, map_seq]
  · simp [trans, seq_seq, map_seq]

@[simp] lemma trans_refl : r.trans (refl G) = r := by
  refine ext rfl (fun _ => HEq.rfl) ?_ ?_ <;> simp [trans, refl]

@[simp] lemma refl_trans : (refl F).trans r = r := by
  refine ext rfl (fun _ => HEq.rfl) ?_ ?_ <;> simp [trans, refl, map_id]

end Conjectures.Bsd.SeedC03.HeckeWeil.G.Recode

end
end
end FromHWGRecode
