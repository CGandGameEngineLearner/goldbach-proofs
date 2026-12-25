import Conjectures.Bsd.ShaAvJetsComplete.M09fRowCertRecord
import Conjectures.Bsd.ShaAvJetsComplete.M12PoolWheel

/-!
`Record` algebra (`cuts`, `terms`, `inverse`), `SameBall`, `flat_mem`,
`inertia_eval`, `pair_record`, and `Raw.Table.{LocalPath, Track, spray,
local_still, ram_path, pair_path}`.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/MX/Bridge/Record.lean
  OAI/NumberTheory/ShaAV/SF/Jets/LocalPaths.lean
  OAI/NumberTheory/ShaFiniteness/Jets/{Gain,RamTrack,TransferTrack,Translation}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvJetsComplete

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Jets
open Filter Classical Polynomial

/-! ## `Record` algebra (`ShaAV.MX.Bridge.Record`) -/

namespace RecordExt

variable {p : Nat.Primes} {I : Type*} {K : Amb} {e : ℂ ≃+* Cp p}
  {Y : I → ℂ[X]} {z : I → ℂ} {k : ℕ}

private lemma mem_add' {R : Type*} [CommRing R] (S : Subring R) {a b : R}
    (ha : a ∈ S) (hb : b ∈ S) : a + b ∈ S :=
  (⟨a, ha⟩ + ⟨b, hb⟩ : S).property

private def JetBased {R : Type*} [CommRing R] {S : Type*} [SetLike S R]
    (x : Jet k R) (s : S) : Prop :=
  ∀ i : Fin k, Jet.cf i x ∈ s

lemma eval {x : I → Jet k ℂ} (h : Record K e Y x)
    {i : I} (hy : Y i ∈ polys (slice K e)) : JetBased (x i) (slice K e) := by
  obtain ⟨g, hg, h⟩ := h
  intro n; rw [h, Jet.cf_trunc]
  exact polys.cf (polys.comp hg hy) _

def terms (K : Amb) (e : ℂ ≃+* Cp p) (z : I → ℂ) : Subring (I → ℂ) :=
  let s : Set (I → ℂ) := {x | ∃ f ∈ polys (slice K e), ∀ i, x i = f.eval (z i)}
  let hm : ∀ {a b}, a ∈ s → b ∈ s → a * b ∈ s := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    exact ⟨_, mul_mem hf hg, by simp [ha, hb]⟩
  let ho : (1 : I → ℂ) ∈ s := ⟨1, one_mem _, by simp⟩
  let ha : ∀ {a b}, a ∈ s → b ∈ s → a + b ∈ s := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    exact ⟨_, mem_add' _ hf hg, by simp [ha, hb]⟩
  let hz : (0 : I → ℂ) ∈ s := ⟨0, zero_mem _, by simp⟩
  let hn : ∀ {a}, a ∈ s → -a ∈ s := by
    rintro a ⟨f, hf, ha⟩
    exact ⟨_, neg_mem hf, by simp [ha]⟩
  ⟨⟨⟨⟨s, hm⟩, ho⟩, ha, hz⟩, hn⟩

lemma terms_const {a : ℂ} (ha : a ∈ slice K e) :
    (fun _ => a) ∈ terms K e z :=
  ⟨_, polys.c ha, by simp⟩

lemma terms_eval (hz : ∀ i, z i ∈ slice K e) {x : I → ℂ} (hx : x ∈ terms K e z)
    (i : I) : x i ∈ slice K e := by
  obtain ⟨_, hf, h⟩ := hx
  rw [h]
  exact polys.eval hf (hz i)

lemma terms_unit [Finite I] (hz : ∀ i, z i ∈ slice K e)
    (x : terms K e z) (hx : ∀ i, (World.fin e).v (x.val i) = 1) : IsUnit x := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  have h (s : Finset I) : ∃ y ∈ terms K e z, ∀ i ∈ s, x.val i * y i = 1 := by
    induction s using Finset.induction with
    | empty => exact ⟨0, zero_mem _, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨y, hy, hy'⟩ := ih
      let c := (x.val j)⁻¹
      have hc : c ∈ slice K e := by
        refine ⟨K.inv_mem (terms_eval hz x.property j).1, ?_⟩
        change ‖e ((x.val j)⁻¹)‖ ≤ 1
        rw [map_inv₀, norm_inv]
        change ((World.fin e).v (x.val j))⁻¹ ≤ 1
        rw [hx, inv_one]
      refine ⟨_, mem_add' _ hy
        (mul_mem (sub_mem (one_mem _) (mul_mem x.property hy)) (terms_const hc)), ?_⟩
      rw [Finset.forall_mem_insert]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.one_apply]
      constructor
      · have hne : x.val j ≠ 0 := by
          intro h0
          have := hx j
          simp [h0, World.fin] at this
        have h' : x.val j * c = 1 := mul_inv_cancel₀ hne
        linear_combination (1 - x.val j * y j) * h'
      · intro i hi
        simp [hy' i hi]
  letI := Fintype.ofFinite I
  obtain ⟨y, hy, hy'⟩ := h Finset.univ
  exact IsUnit.of_mul_eq_one ⟨y, hy⟩ (Subtype.ext (funext fun i => hy' i (Finset.mem_univ i)))

def cuts (K : Amb) (e : ℂ ≃+* Cp p) (Y : I → ℂ[X]) (k : ℕ) :
    Subring (I → Jet k ℂ) :=
  let s : Set (I → Jet k ℂ) := {x | Record K e Y x}
  let hm : ∀ {a b}, a ∈ s → b ∈ s → a * b ∈ s := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    exact ⟨_, mul_mem hf hg, by simp [ha, hb]⟩
  let ho : (1 : I → Jet k ℂ) ∈ s := ⟨1, one_mem _, by simp⟩
  let ha : ∀ {a b}, a ∈ s → b ∈ s → a + b ∈ s := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    exact ⟨_, mem_add' _ hf hg, by simp [ha, hb]⟩
  let hz : (0 : I → Jet k ℂ) ∈ s := ⟨0, zero_mem _, by simp⟩
  let hn : ∀ {a}, a ∈ s → -a ∈ s := by
    rintro a ⟨f, hf, ha⟩
    exact ⟨_, neg_mem hf, by simp [ha]⟩
  ⟨⟨⟨⟨s, hm⟩, ho⟩, ha, hz⟩, hn⟩

lemma cuts_const {a : ℂ} (ha : a ∈ slice K e) :
    (fun _ => Jet.con k a) ∈ cuts K e Y k :=
  ⟨_, polys.c ha, by simp⟩

def tip (Y : I → ℂ[X]) (i : I) : ℂ := (Y i).eval 0

lemma tip_mem (hy : ∀ i, Y i ∈ polys (slice K e)) (i) :
    tip Y i ∈ slice K e :=
  polys.eval (hy i) (zero_mem _)

variable [NeZero k]

private lemma augment_trunc (f : ℂ[X]) (i : I) :
    Jet.augmentation k (Jet.trunc k (f.comp (Y i))) = f.eval (tip Y i) := by
  rw [Jet.augmentation_eq, Jet.cf_trunc, Fin.val_zero, coeff_zero_eq_eval_zero, eval_comp]
  rfl

lemma cuts_aug {x : I → Jet k ℂ} (hx : x ∈ cuts K e Y k) :
    (fun i => Jet.augmentation k (x i)) ∈ terms K e (tip Y) := by
  obtain ⟨f, hf, h⟩ := hx
  exact ⟨f, hf, fun i => by dsimp only; rw [h, augment_trunc]⟩

lemma terms_lift {x : I → ℂ} (hx : x ∈ terms K e (tip Y)) :
    ∃ y ∈ cuts K e Y k, ∀ i, Jet.augmentation k (y i) = x i := by
  obtain ⟨f, hf, h⟩ := hx
  exact ⟨_, ⟨f, hf, fun _ => rfl⟩, fun i => by rw [h, augment_trunc]⟩

private lemma cuts_nil (x : cuts K e Y k) (hx : ∀ i, Jet.augmentation k (x.val i) = 0) :
    IsNilpotent x := by
  refine ⟨k, Subtype.ext (funext fun i => ?_)⟩
  simp only [Subring.coe_pow, Pi.pow_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
  exact Jet.pow_nil (Jet.ind_dvd.mpr (by rw [← Jet.augmentation_eq, hx]))

lemma cuts_unit [Finite I] (hy : ∀ i, Y i ∈ polys (slice K e))
    (x : cuts K e Y k) (hx : ∀ i, (World.fin e).v (Jet.augmentation k (x.val i)) = 1) :
    IsUnit x := by
  obtain ⟨r, hr⟩ := isUnit_iff_exists_inv.mp
    (terms_unit (tip_mem hy) ⟨_, cuts_aug x.property⟩ hx)
  obtain ⟨y, hy, hy'⟩ := terms_lift (k := k) r.property
  let q : cuts K e Y k := ⟨y, hy⟩
  have hn : IsNilpotent (x * q - 1) := cuts_nil _ fun i => by
    change Jet.augmentation k (x.val i * y i - 1) = 0
    rw [map_sub, map_mul, map_one, hy', sub_eq_zero]
    exact congrArg (fun z => z.val i) hr
  have h : IsUnit (x * q) := by
    simpa using hn.isUnit_add_left_of_commute isUnit_one (Commute.all ..)
  exact (IsUnit.mul_iff.mp h).1

lemma inverse [Finite I] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : I → Matrix ι ι (Jet k ℂ)) (hy : ∀ i, Y i ∈ polys (slice K e))
    (h : ∀ a b, Record K e Y (fun i => M i a b))
    (hd : ∀ i, (World.fin e).v ((Jet.augmentation k).mapMatrix (M i)).det = 1)
    (a b : ι) :
    Record K e Y (fun i => Ring.inverse (M i) a b) := by
  let m : Matrix ι ι (cuts K e Y k) := Matrix.of fun a b => ⟨_, h a b⟩
  let f (i : I) := (Pi.evalRingHom _ i).comp (cuts K e Y k).subtype
  have hm : IsUnit m := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply cuts_unit hy
    intro i
    change (World.fin e).v (Jet.augmentation k (f i m.det)) = 1
    rw [RingHom.map_det, RingHom.map_det]
    exact hd i
  have heq (i) : Ring.inverse (M i) a b = (Ring.inverse m a b).val i := by
    change Ring.inverse ((f i).mapMatrix m) a b = _
    rw [← map_inverse _ hm]
    rfl
  simp only [heq]
  exact (Ring.inverse m a b).property

end RecordExt

/-! ## `SameBall`, `flat_mem`, `inertia_eval`, `pair_record` -/

section LocalHelpers

variable {p : Nat.Primes} {e : ℂ ≃+* Cp p} {K : Amb}

lemma flat_mem {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {k : ℕ}
    {S : Type*} [SetLike S R] [SubringClass S R] {s : S} {M : Matrix ι ι (Jet k R)}
    (h : ∀ x y, ∀ i : Fin k, Jet.cf i (M x y) ∈ s) (x y) :
    Jet.flat M x y ∈ s := by
  rw [Jet.flat_apply, Jet.toe_coeff]
  split
  · exact h _ _ _
  · exact zero_mem _

def SameBall (e : ℂ ≃+* Cp p) (v : FinEmb K p) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ∀ x : K, (x : ℂ) ∈ slice K e → ‖v x‖ ≤ 1

lemma sameBall_of_ext {v : FinEmb K p} (h : ∀ x : K, e x = v x) : SameBall e v := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  intro x hx
  rw [← h]; exact hx.2

lemma Copy_lokal {ι : Type*} {M : Matrix ι ι K} {B : Matrix ι ι ℂ} {v : FinEmb K p}
    (h : Copy M B) (hv : SameBall e v) (hb : ∀ x y, B x y ∈ slice K e) :
    LocalMat v M := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  intro x y
  exact hv _ (by rw [h x y]; exact hb x y)

lemma inertia_eval {K' : Type*} [Field K'] [NumberField K']
    {σ τ : Gal(K'/ℚ)} {v : FinEmb K' p}
    (h : IsInertia v (σ * τ⁻¹)) (x : K')
    (hx : letI : Fact p.val.Prime := ⟨p.property⟩; ‖v (τ x)‖ ≤ 1) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    ‖v (σ x) - v (τ x)‖ < 1 ∧ ‖v (σ x)‖ ≤ 1 := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  have he : ‖v (σ x) - v (τ x)‖ < 1 := by simpa using h (τ x) hx
  exact ⟨he, by simpa using
    (IsUltrametricDist.norm_add_le_max ..).trans (max_le he.le hx)⟩

lemma toe_scan {B : Type*} [Field B] {k : ℕ} (q : Jet k B) :
    Jet.toe q = Jet.scan ((Algebra.lmul B _) q) :=
  Matrix.ext fun _ _ => by rw [Jet.toe_apply, Jet.scan_apply]; rfl

lemma scan_bracket {B : Type*} [Field B] {k : ℕ} (V : Module.End B (Jet k B))
    (q₁ q₂ : Jet k B) (i j : Fin k) :
    (Jet.scan V * Jet.toe q₁ - Jet.toe q₂ * Jet.scan V) i j =
      Jet.cf i.rev (V (q₁ * Jet.ind ^ j.rev.val)) -
      Jet.cf i.rev (q₂ * V (Jet.ind ^ j.rev.val)) := by
  rw [toe_scan, toe_scan, ← map_mul, ← map_mul, Matrix.sub_apply, Jet.scan_apply, Jet.scan_apply]
  rfl

lemma translate_error {B : Type*} [Field B] {k : ℕ} (x : B) (i j : Fin k) (f : B[X]) :
    let g := f * X ^ j.rev.val
    (JetsW3.translate x k * Jet.toe (Jet.trunc k f) -
      Jet.toe (Jet.trunc k (taylor x f)) * JetsW3.translate x k) i j =
        (taylor x (g %ₘ X ^ k - g)).coeff i.rev := by
  dsimp only
  rw [JetsW3.translate, scan_bracket, JetsW3.translate_ind]
  change Jet.cf _ (Jet.trunc k (taylor x (Jet.rem (Jet.trunc k f * _)))) -
    Jet.cf _ (Jet.trunc k _ * _) = _
  rw [← Jet.trunc_X, ← map_pow, ← map_mul, JetsW3.rem_trunc, Jet.cf_trunc,
    ← map_mul, Jet.cf_trunc, map_sub, coeff_sub, taylor_mul, taylor_pow, taylor_X]

private lemma world_fin_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, (World.fin e).v (f i) ≤ B) :
    (World.fin e).v (∑ i ∈ s, f i) ≤ B := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  induction s using Finset.induction_on with
  | empty => simpa [World.fin] using hB
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a t)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    change ‖e (f a + ∑ i ∈ t, f i)‖ ≤ B
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

lemma norm_tail {k : ℕ} {f : ℂ[X]} (hf : f ∈ polys (ball e)) (i : Fin k) :
    (World.fin e).v ((taylor (p.val : ℂ) (f %ₘ X ^ k - f)).coeff i.rev) ≤
      ((p.val : ℝ)⁻¹) ^ i.val := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  let g := f %ₘ X ^ k - f
  have hg : g ∈ polys (ball e) :=
    sub_mem (Jets.polys_mod hf (pow_mem polys.x _) (monic_X_pow _)) hf
  have hv : X ^ k ∣ g := by
    unfold g
    rw [modByMonic_eq_sub_mul_div, sub_sub_cancel_left, dvd_neg]
    exact dvd_mul_right _ _
  rw [taylor_coeff, eval_eq_sum]
  have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.one_lt.le
  refine world_fin_sum_le (e := e) _ _ (by positivity : 0 ≤ ((p.val : ℝ)⁻¹) ^ i.val) fun n hn => ?_
  replace hn := Polynomial.mem_support_iff.mp hn
  rw [hasseDeriv_coeff] at hn ⊢
  have hnk : k ≤ n + i.rev.val := by
    by_contra! h
    exact hn (by rw [X_pow_dvd_iff.mp hv _ h, mul_zero])
  have hc : (World.fin e).v (((n + i.rev.val).choose i.rev.val : ℂ) * g.coeff (n + i.rev.val)) ≤ 1 :=
    mul_mem (natCast_mem _ ((n + i.rev.val).choose i.rev.val))
      (polys.cf hg (n + i.rev.val))
  rw [map_mul, map_pow]
  refine le_trans (mul_le_of_le_one_left (pow_nonneg ((World.fin e).v.nonneg _) _) hc) ?_
  change ‖e (p.val : ℂ)‖ ^ n ≤ _
  rw [map_natCast, Pl.cp_norm_p]
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp) (by simp at hnk; omega)

lemma pair_record {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {M : Bool → Matrix (ι × Fin k) (ι × Fin k) K}
    {R : Bool → Matrix ι ι (Jet k ℂ)}
    (copy : ∀ b, Copy (M b) (Jet.flat (R b)))
    (recR : ∀ x y, Record K e (pairNode p) (fun b => R b x y))
    (x y : ι × Fin k) :
    let V := Jets.separate (fun _ : ι => JetsW3.translate (p.val : K) k)
    (World.fin e).v ((V * M false - M true * V) x y : ℂ) ≤
      ((p.val : ℝ)⁻¹) ^ x.2.val := by
  have hc (i j : Fin k) : (JetsW3.translate (p.val : K) k i j : ℂ) =
      JetsW3.translate (p.val : ℂ) k i j := by simp [JetsW3.translate_apply]
  obtain ⟨f, hf, h⟩ := recR x.1 y.1
  dsimp only at h ⊢
  have he : R false x.1 y.1 = Jet.trunc k f := by rw [h]; simp [pairNode, pair]
  have ht : R true x.1 y.1 = Jet.trunc k (taylor (p.val : ℂ) f) := h true
  have cs (a b : K) : ((a - b : K) : ℂ) = (a : ℂ) - b := rfl
  simp only [Matrix.sub_apply, Jets.separate_mul, Jets.mul_separate, cs,
    IntermediateField.coe_sum, IntermediateField.coe_mul, copy _ _ _, Jet.flat_apply, hc, he, ht]
  rw [← Matrix.mul_apply, ← Matrix.mul_apply, ← Matrix.sub_apply, translate_error]
  exact norm_tail (mul_mem (polys.mem.mpr (fun n => (polys.cf hf n).2)) (pow_mem polys.x _)) _

end LocalHelpers

/-! ## `Raw.Table` local paths (`SF.Jets.LocalPaths`) -/

namespace Raw.TableExt

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]
    {A : ArenaV u K} {d : ℕ} [NeZero d] (T : Raw.Table A d) {q : Nat.Primes}

def LocalPath (w : FinEmb K q) (z : A.Zone) (a : T.Path) : Prop :=
  ∀ᶠ j in atTop, ∀ k, LocalBoth w (T.forward z a j k)

structure Track {I : Type} (e : ℂ ≃+* Cp q) (Y : I → Polynomial ℂ)
    (z : I → A.Zone) (a : I → T.Path) : Prop where
  need : q = A.p ∨ A.Hot q
  node : ∀ i, Y i ∈ polys (slice K e)
  site : ∀ i, T.Site (z i)
  record : ∀ᶠ j in atTop, Raw.Records K e Y (fun i => (T.packet j).eval (z i) (a i))

def spray (z : A.Zone) (a : T.Path) (j k : ℕ) :
    Matrix (CoordV u d j) (CoordV u d j) (Jet k ℂ) :=
  (Jet.psCut k).toRingHom.mapMatrix ((T.packet j).eval z a)

lemma spray_copy {j : ℕ} (h : T.Running j) {z : A.Zone} (hz : T.Site z) (a : T.Path) (k : ℕ) :
    Copy (T.forward z a j k) (Jet.flat (spray T z a j k)) :=
  h.forward_copy hz a k

private lemma copy_inv_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι K} {N : Matrix ι ι ℂ} (hc : Copy M N) (hu : IsUnit M) :
    Copy (Ring.inverse M) (Ring.inverse N) := by
  let f : Matrix ι ι K →+* Matrix ι ι ℂ := K.val.toRingHom.mapMatrix
  have heq : f M = N := Matrix.ext fun x y => hc x y
  intro x y
  have hi : f (Ring.inverse M) = Ring.inverse N := by
    rw [← heq, map_inverse f hu]
  exact congrFun (congrFun hi x) y

lemma spray_inv_copy {j : ℕ} (h : T.Running j) {z : A.Zone} (hz : T.Site z) (a : T.Path) (k : ℕ) :
    Copy (Ring.inverse (T.forward z a j k)) (Jet.flat (Ring.inverse (spray T z a j k))) := by
  have hu : IsUnit (spray T z a j k) := (h.eval_unit hz a).map _
  rw [show Jet.flat (Ring.inverse (spray T z a j k)) =
      Ring.inverse (Jet.flat (spray T z a j k)) from map_inverse Jet.flat hu]
  exact copy_inv_eq (spray_copy T h hz a k) (h.forward_unit hz a k)

lemma spray_aug {j : ℕ} (h : T.Running j) {z : A.Zone} (hz : T.Site z) (a : T.Path) (k : ℕ)
    [NeZero k] :
    (Jet.augmentation k).mapMatrix (spray T z a j k) = (T.packet j).center z := by
  ext x y
  change Jet.augmentation k (Jet.psCut k ((T.packet j).eval z a x y)) = _
  rw [Jet.augmentation_eq, Jet.cf_psCut, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff]
  exact h.center _ hz a x y

lemma Track_spray {I : Type} {e : ℂ ≃+* Cp q} {Y : I → Polynomial ℂ}
    {z : I → A.Zone} {a : I → T.Path} (h : Track T e Y z a) :
    ∀ᶠ j in atTop, ∀ k x y,
      Record K e Y (fun i => spray T (z i) (a i) j k x y) :=
  h.record

lemma Track_spray_inv {I : Type} [Finite I] {e : ℂ ≃+* Cp q} {Y : I → Polynomial ℂ}
    {z : I → A.Zone} {a : I → T.Path} (h : Track T e Y z a) :
    ∀ᶠ j in atTop, ∀ k x y,
      Record K e Y (fun i => Ring.inverse (spray T (z i) (a i) j k) x y) := by
  filter_upwards [T.runs, Track_spray T h] with j hj hr k x y
  rcases k.eq_zero_or_pos with rfl | hk
  · refine ⟨0, zero_mem _, fun _ => ?_⟩
    exact Jet.ext fun i => Fin.elim0 i
  have : NeZero k := ⟨hk.ne'⟩
  refine RecordExt.inverse _ h.node (hr k) (fun i => ?_) x y
  rw [spray_aug T hj (h.site i)]
  exact (hj.gl _ (h.site i) q h.need e).det

lemma Track_local_path {I : Type} [Finite I] {e : ℂ ≃+* Cp q} {Y : I → Polynomial ℂ}
    {z : I → A.Zone} {a : I → T.Path} (h : Track T e Y z a)
    {w : FinEmb K q} (hv : SameBall e w) (i : I) :
    LocalPath T w (z i) (a i) := by
  filter_upwards [T.runs, Track_spray T h, Track_spray_inv T h] with j hj hr hs k
  exact ⟨Copy_lokal (spray_copy T hj (h.site i) _ _) hv
      (flat_mem (fun x y => RecordExt.eval (hr k x y) (h.node i))),
    Copy_lokal (spray_inv_copy T hj (h.site i) _ _) hv
      (flat_mem (fun x y => RecordExt.eval (hs k x y) (h.node i)))⟩

private lemma psCut_C_eq (k : ℕ) (a : ℂ) :
    Jet.psCut k (PowerSeries.C a) = Jet.con k a :=
  Jet.ext fun i => by
    rw [Jet.cf_psCut, PowerSeries.coeff_C, Jet.cf_con]

lemma local_still {z : A.Zone} (hz : T.Site z) (w : FinEmb K A.p) :
    LocalPath T w z T.still := by
  obtain ⟨e, he⟩ := Gr.extendFinite w
  have need : A.p = A.p ∨ A.Hot A.p := .inl rfl
  suffices h : Track T e (fun _ : Unit => 0) (fun _ => z) (fun _ => T.still) from
    Track_local_path T h (sameBall_of_ext he) ()
  refine ⟨need, fun _ => zero_mem _, fun _ => hz, ?_⟩
  filter_upwards [T.runs] with j hj k x y
  have ha : (T.packet j).center z x y ∈ slice K e :=
    ⟨by rw [← (hj.stem_copy hz) x y]; exact (T.stem z j x y).property,
      (hj.gl _ hz _ need e).entry x y⟩
  simp only [hj.still _ hz, psCut_C_eq]
  exact RecordExt.cuts_const ha

theorem ram_path {M : Type} (S : SwitchV A M) (i : pIndex u) (hi : pLvl u i = d)
    (hot : A.Hot q) (w : FinEmb K q) (τ : Gal(K/ℚ)) :
    ∃ a : Circle w τ → T.Path,
      ((∀ σ : Circle w τ, S.z i σ.val = S.z i τ) → ∀ σ, a σ = T.still) ∧
      (∀ σ, LocalPath T (w.comp σ.val) (S.z i σ.val) (a σ)) ∧
      ∀ᶠ j in atTop, ∀ k r,
        ∃ C : Fin (Module.finrank ℚ K + 1) →
            Matrix (Raw.LeafV u d j k) (Raw.LeafV u d j k) K,
          ∀ σ : Circle w τ,
            let G t := Jets.separate (fun _ : CoordV u d j => Gauge.rows (A.h σ.val) k t)
            (∀ t, LocalMat (w.comp σ.val) (C t)) ∧
              (∑ t, C t * G t.val) * T.forward (S.z i σ.val) (a σ) j k = G r := by
  letI : Fact q.val.Prime := ⟨q.property⟩
  obtain ⟨e, he, a, hs, h⟩ := T.solid.ram S i hi q hot w τ
  have ball (σ : Circle w τ) : SameBall e (w.comp σ.val) :=
    fun x hx => (inertia_eval σ.property x (by rw [← he]; exact hx.2)).2
  have card : Nat.card (Circle w τ) ≤ Module.finrank ℚ K := by
    simpa only [IsGalois.card_aut_eq_finrank] using Nat.card_le_card_of_injective
      (fun σ : Circle w τ => σ.val) Subtype.val_injective
  have htr : Track T e (fun σ : Circle w τ => rowVar (A.h σ.val))
      (fun σ => S.z i σ.val) a := by
    refine ⟨.inr hot, fun σ => ?_, fun σ => T.site_z S i hi σ.val, h⟩
    have unit : (World.fin e).v (A.h σ.val : ℂ) = 1 :=
      A.theta_unit q ((e.toRingHom.comp K.val.toRingHom).comp (σ.val⁻¹ : Gal(K/ℚ)))
    exact mul_mem (polys.c ⟨Subtype.property _, unit.le⟩) (RecordExt.mem_add' _ (one_mem _) polys.x)
  refine ⟨a, hs, fun σ => Track_local_path T htr (ball σ) σ, ?_⟩
  filter_upwards [T.runs, Track_spray_inv T htr] with j hj hr k r
  obtain ⟨C, hm, hs'⟩ := Jets.rowSpan (h := fun σ : Circle w τ => A.h σ.val)
    (fun σ => spray_inv_copy T hj (htr.site σ) (a σ) k) htr.node (hr k)
    (Nat.le_succ_of_le card) r
  exact ⟨C, fun σ => ⟨fun t x y => ball σ _ (hm t x y),
    (Ring.eq_mul_inverse_iff_mul_eq _ _ _ (hj.forward_unit (htr.site σ) _ _)).mp
      (hs' σ).symm⟩⟩

theorem pair_path {M : Type} (S : SwitchV A M) (i : pIndex u) (hi : pLvl u i = d)
    {w : FinEmb K A.p} {σ : Gal(K/ℚ)} {t} (ht : S.Hit w σ t) :
    ∃ a b, LocalPath T (w.comp σ) (S.z i σ) a ∧
      LocalPath T (w.comp σ) (T.tor (t i)) b ∧
      ∀ᶠ j in atTop, ∀ k (x y : Raw.LeafV u d j k),
        let V := Jets.separate (fun _ : CoordV u d j => JetsW3.translate (A.p.val : K) k)
        letI : Fact A.p.val.Prime := ⟨A.p.property⟩
        ‖w (σ ((V * T.forward (S.z i σ) a j k -
            T.forward (T.tor (t i)) b j k * V) x y))‖ ≤
          ((A.p.val : ℝ)⁻¹) ^ x.2.val := by
  letI : Fact A.p.val.Prime := ⟨A.p.property⟩
  obtain ⟨e, he, a, b, h⟩ := T.solid.meet S i hi w σ t ht
  have htr : Track T e (pairNode A.p) (pair (S.z i σ) (T.tor (t i))) (pair a b) := by
    refine ⟨.inl rfl, ?_, ?_, ?_⟩
    · rintro (_ | _); exact polys.x; exact RecordExt.mem_add' _ polys.x (polys.c (natCast_mem ..))
    · rintro (_ | _); exact T.site_z S i hi σ; exact T.site_tor _
    filter_upwards [h] with j hj
    convert hj using 1
    funext c
    cases c <;> rfl
  have hv := Track_local_path T htr (w := w.comp σ) (sameBall_of_ext he)
  refine ⟨a, b, hv false, hv true, ?_⟩
  filter_upwards [T.runs, Track_spray T htr] with j hj hr k x y
  dsimp only
  rw [← he]
  exact pair_record (fun c => spray_copy T hj (htr.site c) (pair a b c) k) (hr k) x y

end Raw.TableExt

end Conjectures.Bsd.ShaAvJetsComplete
