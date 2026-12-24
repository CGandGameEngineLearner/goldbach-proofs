import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC08Spine
import Conjectures.Bsd.ClosureExportRadcomC06Faithful

/-!
Grounds, real Arakelov bills (with `Bill.deg`), budget predicates (`dsq`,
`Based`, `Low`, `Covers`, `Pays`), coordinate molds (`Mold`), and zones
(`Zone`) for `C03.Lit.*` and `C07.Stage`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C03/Lit/{Bill,Budget,Mold,Zone}.lean, ShaFiniteness/Green/Embeddings.lean.
-/

noncomputable section

namespace Conjectures.Bsd.RadcomMegaC07C08

open Filter
open scoped BigOperators Kronecker
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedEcTower

/-! ## 1. Embedding expectation invariance (`ShaFiniteness/Green/Embeddings`) -/

lemma card_embeddings_over {K L A : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Field A] [IsAlgClosed A]
    [Algebra K L] (g : K →+* A) :
    Nat.card {v : L →+* A // v.comp (algebraMap K L) = g} = Module.finrank K L := by
  letI : Algebra K A := g.toAlgebra
  rw [← AlgHom.card K L A, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr {
    toFun := fun v => { v.1 with commutes' := RingHom.congr_fun v.2 }
    invFun := fun v => ⟨v.toRingHom, RingHom.ext v.commutes⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

lemma expect_embeddings_restrict {K L A : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] [Field A] [CharZero A] [IsAlgClosed A]
    (i : K →+* L) (f : (K →+* A) → ℝ) :
    (𝔼 v : L →+* A, f (v.comp i)) = 𝔼 v : K →+* A, f v := by
  classical
  letI : Algebra K L := i.toAlgebra
  change (𝔼 v : L →+* A, f (v.comp (algebraMap K L))) = _
  simp only [Finset.expect_eq_sum_div_card, Finset.card_univ, NumberField.Embeddings.card]
  rw [← Fintype.sum_fiberwise' _ f, ← Module.finrank_mul_finrank ℚ K L]
  simp only [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    card_embeddings_over, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul]
  have hpos : 0 < Module.finrank K L := Module.finrank_pos
  rw [mul_comm (Module.finrank ℚ K : ℝ), mul_div_mul_left _ _ (by positivity)]

/-! ## 2. Ground helpers (`C03/Lit/Bill.lean`) -/

namespace GroundExt

def viaNF : Ground → Filter NF
  | none => atTop
  | some F => pure F

instance instNeBotViaNF (g : Ground) : NeBot (viaNF g) := by
  cases g with
  | none => rw [viaNF]; infer_instance
  | some => rw [viaNF]; infer_instance

lemma viaNF_le (g : Ground) : ∀ᶠ (F : NF) in viaNF g, (F : Ground) ≤ g := by
  cases g with
  | none =>
    change ∀ᶠ (F : NF) in atTop, (F : Ground) ≤ ⊤
    exact .of_forall fun _ => le_top
  | some F =>
    change ∀ᶠ (E : NF) in pure F, (E : Ground) ≤ (F : Ground)
    simp [viaNF]

lemma viaNF_ge {F : NF} {g : Ground} (hf : (F : Ground) ≤ g) :
    ∀ᶠ E in viaNF g, F ≤ E := by
  cases g with
  | none => exact eventually_ge_atTop F
  | some G =>
    change F ≤ G
    exact WithTop.coe_le_coe.mp hf

def Same {r : RP} : Ground → Abs r → Abs r → Prop
  | none, v, w => v = w
  | some F, v, w => v.restr F = w.restr F

lemma Same.mono {r : RP} {g h : Ground} {v w : Abs r}
    (p : Same h v w) (le : g ≤ h) : Same g v w := by
  cases g with
  | none =>
    cases h with
    | none => exact p
    | some F => exact absurd (show (⊤ : Ground) ≤ (F : Ground) from le) (by simp)
  | some F =>
    cases h with
    | none => exact congrArg (fun u => AV.restr u F) p
    | some G => exact AV.restr_mono (WithTop.coe_le_coe.mp le) p

end GroundExt

/-! ## 3. Bills (`C03/Lit/Bill.lean`) -/

structure Bill where
  fn : (r : RP) → Abs r → ℝ
  cofinite : ∀ᶠ r in Filter.cofinite, ∀ v, fn r v = 0
  field : ∃ F : NF, ∀ ⦃r v w⦄, AV.restr v F = AV.restr w F → fn r v = fn r w

namespace Bill

instance : CoeFun Bill (fun _ => ∀ {r}, Abs r → ℝ) := ⟨fun d {_} => d.fn _⟩

def Over (d : Bill) (g : Ground) : Prop :=
  ∀ ⦃r⦄ ⦃v w : Abs r⦄, GroundExt.Same g v w → d v = d w

lemma fn_injective : Function.Injective fn := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
  cases h
  rfl

lemma ext {a b : Bill} (h : ∀ ⦃r⦄ (v : Abs r), a v = b v) : a = b :=
  fn_injective <| by funext; apply h

lemma exists_over (a : Bill) : ∃ F : NF, a.Over F := a.field

lemma over_top (a : Bill) : a.Over ⊤ := by
  intro _ _ _ h
  exact congrArg (fun v => a v) h

lemma Over.mono {a : Bill} {g h : Ground} (ha : a.Over g) (le : g ≤ h) : a.Over h :=
  fun _ _ _ p => ha (p.mono le)

lemma Over.mono_nf {a : Bill} {F E : NF} (ha : a.Over F) (le : F ≤ E) : a.Over E :=
  ha.mono (WithTop.coe_le_coe.mpr le)

lemma Over.eventually {a : Bill} {g : Ground} (ha : a.Over g) :
    ∀ᶠ (F : NF) in GroundExt.viaNF g, a.Over F := by
  cases g with
  | none =>
    obtain ⟨F, hF⟩ := a.exists_over
    exact (eventually_ge_atTop F).mono fun _ => hF.mono_nf
  | some F => simpa [GroundExt.viaNF] using (show a.Over (F : Ground) from ha)

lemma eventually_over (a : Bill) : ∀ᶠ (F : NF) in atTop, a.Over F :=
  a.over_top.eventually

lemma Over.lift {a : Bill} {F : NF} (ha : a.Over F) {r : RP} (v : Abs r) :
    a (v.restr F).lift = a v :=
  ha (show (v.restr F).lift.restr F = v.restr F from AV.restr_lift (v.restr F))

instance : Zero Bill := ⟨⟨fun _ _ => 0, by simp, ⟨⊥, fun _ _ _ _ => rfl⟩⟩⟩

@[simp] lemma zero_apply {r : RP} (v : Abs r) : (0 : Bill) v = 0 := rfl
@[simp] lemma over_zero {g : Ground} : (0 : Bill).Over g := fun _ _ _ _ => rfl

def zip (f : ℝ → ℝ → ℝ) (z : f 0 0 = 0) (a b : Bill) : Bill where
  fn _ v := f (a v) (b v)
  cofinite := by
    filter_upwards [a.cofinite, b.cofinite] with r ha hb v
    rw [ha, hb, z]
  field := by
    obtain ⟨F, h, k⟩ := (a.eventually_over.and b.eventually_over).exists
    exact ⟨F, fun _ _ _ e => congrArg₂ f (h e) (k e)⟩

instance : Add Bill := ⟨zip (· + ·) (by simp)⟩
instance : Sub Bill := ⟨zip (· - ·) (by simp)⟩
instance : Max Bill := ⟨zip (· ⊔ ·) (by simp)⟩
instance : Min Bill := ⟨zip (· ⊓ ·) (by simp)⟩
instance : Neg Bill := ⟨zip (fun _ x => -x) (by simp) 0⟩
instance : SMul ℕ Bill := ⟨fun n => zip (fun _ x => n • x) (by simp) 0⟩
instance : SMul ℤ Bill := ⟨fun n => zip (fun _ x => n • x) (by simp) 0⟩
instance : SMul ℝ Bill := ⟨fun n => zip (fun _ x => n • x) (by simp) 0⟩

instance : AddCommGroup Bill :=
  fn_injective.addCommGroup _ rfl (by intros; rfl) (by intros; rfl)
    (by intros; rfl) (by intros; rfl) (by intros; rfl)

instance : Module ℝ Bill :=
  Function.Injective.module _ (AddMonoidHom.mk' fn fun _ _ => rfl)
    fn_injective (by intros; rfl)

@[simp] lemma add_apply {r : RP} (a b : Bill) (v : Abs r) : (a + b) v = a v + b v := rfl
@[simp] lemma sub_apply {r : RP} (a b : Bill) (v : Abs r) : (a - b) v = a v - b v := rfl
@[simp] lemma sup_apply {r : RP} (a b : Bill) (v : Abs r) : (a ⊔ b) v = a v ⊔ b v := rfl
@[simp] lemma inf_apply {r : RP} (a b : Bill) (v : Abs r) : (a ⊓ b) v = a v ⊓ b v := rfl
@[simp] lemma neg_apply {r : RP} (a : Bill) (v : Abs r) : (-a) v = -a v := rfl
@[simp] lemma smul_apply {r : RP} (c : ℝ) (a : Bill) (v : Abs r) : (c • a) v = c • a v := rfl

instance : PartialOrder Bill where
  le a b := ∀ ⦃r⦄ (v : Abs r), a v ≤ b v
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h k _ v := le_trans (h v) (k v)
  le_antisymm _ _ h k := ext fun _ v => le_antisymm (h v) (k v)

instance : DistribLattice Bill :=
  fn_injective.distribLattice _ Iff.rfl Iff.rfl (by intros; rfl) (by intros; rfl)

instance : IsOrderedAddMonoid Bill := ⟨fun _ _ h _ _ v => add_le_add_left (h v) _, fun _ _ h _ _ v => add_le_add_right (h v) _⟩

instance : PosSMulMono ℝ Bill := by
  constructor
  intro x hx a b hab _ v
  exact mul_le_mul_of_nonneg_left (hab v) hx

lemma Over.add {a b : Bill} {g : Ground} (ha : a.Over g) (hb : b.Over g) : (a + b).Over g :=
  fun _ _ _ e => congrArg₂ (· + ·) (ha e) (hb e)

lemma Over.smul {a : Bill} {g : Ground} (ha : a.Over g) (c : ℝ) : (c • a).Over g :=
  fun _ _ _ e => congrArg (c • ·) (ha e)

def atRP (r : RP) : Bill where
  fn q _ := if q = r then 1 else 0
  cofinite := by
    filter_upwards [eventually_cofinite_ne r] with q h _
    simp [h]
  field := ⟨⊥, fun _ _ _ _ => rfl⟩

lemma atRP_apply (q : RP) {r : RP} (v : Abs r) : atRP q v = if r = q then 1 else 0 := rfl

@[simp] lemma over_atRP {g : Ground} (r : RP) : (atRP r).Over g := fun _ _ _ _ => rfl

lemma sum_weight_down {F E : NF} {r : RP} (h : F ≤ E) (f : Sector F r → ℝ) :
    ∑ s : Sector E r, s.weight * f (s.down h) = ∑ t : Sector F r, t.weight * f t := by
  rw [AV.sum_weight_mul f, AV.sum_weight_mul (fun s : Sector E r => f (s.down h))]
  exact expect_embeddings_restrict (NF.incl h).toRingHom (fun σ : Emb F r => f σ.av)

def localDeg (a : Bill) (r : RP) : ℝ :=
  ∑ s : Sector a.exists_over.choose r, s.weight * a s.lift

private lemma sum_weight_lift {a : Bill} {F E : NF} (h : F ≤ E) (ha : a.Over F) (r : RP) :
    ∑ s : Sector E r, s.weight * a s.lift = ∑ t : Sector F r, t.weight * a t.lift := by
  refine Eq.trans ?_ (sum_weight_down h (fun t : Sector F r => a t.lift))
  apply Finset.sum_congr rfl
  intro s _
  rw [AV.down_eq, ha.lift]

lemma Over.localDeg_eq {a : Bill} {F : NF} (ha : a.Over F) (r : RP) :
    a.localDeg r = ∑ s : Sector F r, s.weight * a s.lift :=
  (sum_weight_lift le_sup_left a.exists_over.choose_spec r).symm.trans
    (sum_weight_lift le_sup_right ha _)

lemma localDeg_const {a : Bill} {r : RP} {c : ℝ} (h : ∀ v : Abs r, a v = c) :
    a.localDeg r = c := by
  simp [localDeg, h, ← Finset.sum_mul, AV.sum_weight]

lemma localDeg_mono {a b : Bill} {r : RP} (h : ∀ v : Abs r, a v ≤ b v) :
    a.localDeg r ≤ b.localDeg r := by
  obtain ⟨F, ha, hb⟩ := (a.eventually_over.and b.eventually_over).exists
  rw [ha.localDeg_eq, hb.localDeg_eq]
  exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h _) s.weight_pos.le

@[simp] lemma localDeg_add (a b : Bill) (r : RP) :
    (a + b).localDeg r = a.localDeg r + b.localDeg r := by
  obtain ⟨F, ha, hb⟩ := (a.eventually_over.and b.eventually_over).exists
  rw [(ha.add hb).localDeg_eq, ha.localDeg_eq, hb.localDeg_eq]
  simp [mul_add, Finset.sum_add_distrib]

@[simp] lemma localDeg_smul (c : ℝ) (a : Bill) (r : RP) :
    (c • a).localDeg r = c * a.localDeg r := by
  obtain ⟨F, h⟩ := a.exists_over
  rw [(h.smul c).localDeg_eq, h.localDeg_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma localDeg_cofinite (a : Bill) : ∀ᶠ r in Filter.cofinite, a.localDeg r = 0 :=
  a.cofinite.mono fun _ => localDeg_const

lemma summable (a : Bill) : Summable a.localDeg :=
  summable_of_hasFiniteSupport (eventually_cofinite.mp a.localDeg_cofinite)

def deg (a : Bill) : ℝ := ∑' r, a.localDeg r

lemma deg_mono : Monotone deg :=
  fun _ _ h => Summable.tsum_le_tsum (fun _ => localDeg_mono fun _ => h _) (summable _) (summable _)

@[simp] lemma deg_add (a b : Bill) : (a + b).deg = a.deg + b.deg := by
  simp_rw [deg, localDeg_add]
  exact a.summable.tsum_add b.summable

@[simp] lemma deg_smul (c : ℝ) (a : Bill) : (c • a).deg = c * a.deg := by
  simp [deg, tsum_mul_left]

@[simp] lemma deg_zero : (0 : Bill).deg = 0 := by
  simp [deg, localDeg_const (a := (0 : Bill)) (c := 0) (fun _ => rfl)]

lemma deg_nonneg {a : Bill} (ha : 0 ≤ a) : 0 ≤ a.deg :=
  deg_zero ▸ deg_mono ha

lemma localDeg_le {a : Bill} (ha : 0 ≤ a) (r : RP) : a.localDeg r ≤ a.deg := by
  apply a.summable.le_tsum
  intro s _
  rw [← localDeg_const (a := (0 : Bill)) (r := s) (c := 0) (fun _ => rfl)]
  exact localDeg_mono (fun _ => ha _)

lemma Over.le_mul_deg {a : Bill} {F : NF} (h : a.Over F) (ha : 0 ≤ a) {r : RP} (v : Abs r) :
    a v ≤ (Module.finrank ℚ F : ℝ) * a.deg := by
  have hp : 0 < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  rw [← div_le_iff₀' hp, div_eq_mul_one_div, mul_comm]
  apply le_trans _ (localDeg_le ha r)
  rw [h.localDeg_eq]
  apply le_trans _ (Finset.single_le_sum
    (fun s _ => mul_nonneg s.weight_pos.le (ha _)) (Finset.mem_univ (v.restr F)))
  rw [h.lift]
  exact mul_le_mul_of_nonneg_right (AV.weight_lb _) (ha _)

lemma eq_zero {a : Bill} (ha : 0 ≤ a) (h : a.deg ≤ 0) : a = 0 := by
  refine le_antisymm ?_ ha
  obtain ⟨F, hF⟩ := a.exists_over
  exact fun _ v => (hF.le_mul_deg ha v).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)

lemma deg_strictMono : StrictMono deg := by
  intro a b lt
  by_contra h
  push_neg at h
  have hsub : (b - a).deg = b.deg - a.deg := by
    have := deg_add (b - a) a
    rw [sub_add_cancel] at this
    linarith
  have hz : b - a = 0 := eq_zero (sub_nonneg.mpr lt.le) (by linarith)
  exact lt.ne' (sub_eq_zero.mp hz)

end Bill

/-! ## 4. Budget (`C03/Lit/Budget.lean`) -/

namespace Budget

def dsq (D : ℕ) : ℝ := (D : ℝ) ^ 2

def Based (g : Ground) (s : ℕ → Set SeedC03.KB) : Prop :=
  ∃ F : NF, (F : Ground) ≤ g ∧ ∀ᶠ D in divFilter, s D ⊆ F

def Low {r : RP} (v : Abs r) (h : ℝ) (s : ℕ → Set SeedC03.KB) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ D in divFilter, ∀ x ∈ s D, v.abs x ≤ Real.exp (dsq D * (h + ε))

def Covers (b : Bill) (x : SeedC03.KB) : Prop :=
  ∀ ⦃r⦄ (v : Abs r), v.abs x ≤ Real.exp (b v)

def Pays (d : Bill) (s : ℕ → Set SeedC03.KB) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ D in divFilter,
    ∃ e : Bill, 0 ≤ e ∧ e.deg ≤ ε ∧ ∀ x ∈ s D, Covers (dsq D • (d + e)) x

def entries {m n : ℕ → Type*} (A : ∀ D, Matrix (m D) (n D) SeedC03.KB) (D : ℕ) : Set SeedC03.KB :=
  {x | ∃ i j, A D i j = x}

end Budget

/-! ## 5. Molds (`C03/Lit/Mold.lean`) -/

inductive Mold : Type
  | one
  | block
  | atom (g : ℕ) (n : ℕ → ℕ) (e : (D : ℕ) → Matrix (Fin (n D)) (Fin (n D)) SeedC03.KB)
  | add (X Y : Mold)
  | mul (X Y : Mold)

namespace Mold

open Budget

instance : One Mold := ⟨one⟩
instance : Add Mold := ⟨add⟩
instance : Mul Mold := ⟨mul⟩

def grade : Mold → ℕ :=
  Mold.rec 0 1 (fun g _ _ => g) (fun _ _ g _ => g) (fun _ _ g h => g + h)

def ix : Mold → ℕ → Type :=
  Mold.rec
    (fun _ => Unit)
    (fun D => Fin (D ^ 2))
    (fun _ n _ D => Fin (n D))
    (fun _ _ X Y D => X D ⊕ Y D)
    (fun _ _ X Y D => X D × Y D)

instance instFintypeIx (X : Mold) (D : ℕ) : Fintype (X.ix D) :=
  Mold.rec (motive := fun Y => Fintype (Y.ix D))
    (inferInstanceAs (Fintype Unit))
    (inferInstanceAs (Fintype (Fin _)))
    (fun _ _ _ => inferInstanceAs (Fintype (Fin _)))
    (fun Y Z _ _ => inferInstanceAs (Fintype (Y.ix D ⊕ Z.ix D)))
    (fun Y Z _ _ => inferInstanceAs (Fintype (Y.ix D × Z.ix D))) X

instance instDecidableEqIx (X : Mold) (D : ℕ) : DecidableEq (X.ix D) :=
  Mold.rec (motive := fun Y => DecidableEq (Y.ix D))
    (inferInstanceAs (DecidableEq Unit))
    (inferInstanceAs (DecidableEq (Fin _)))
    (fun _ _ _ => inferInstanceAs (DecidableEq (Fin _)))
    (fun Y Z _ _ => inferInstanceAs (DecidableEq (Y.ix D ⊕ Z.ix D)))
    (fun Y Z _ _ => inferInstanceAs (DecidableEq (Y.ix D × Z.ix D))) X

abbrev Mat (X Y : Mold) := (D : ℕ) → Matrix (Y.ix D) (X.ix D) SeedC03.KB

instance instZeroMat (X Y : Mold) : Zero (X.Mat Y) := ⟨fun _ => 0⟩

def id : (X : Mold) → X.Mat X :=
  Mold.rec (fun _ => 1) (fun _ => 1) (fun _ _ e => e)
    (fun _ _ e f D => Matrix.fromBlocks (e D) 0 0 (f D))
    (fun _ _ e f D => e D ⊗ₖ f D)

namespace Mat

variable {X Y Z T : Mold}

def comp (B : Y.Mat Z) (A : X.Mat Y) : X.Mat Z := fun D => B D * A D

def ten (A : X.Mat Y) (B : Z.Mat T) : (X * Z).Mat (Y * T) :=
  fun D => A D ⊗ₖ B D

def pair (A : X.Mat Y) (B : X.Mat Z) : X.Mat (Y + Z) :=
  fun D => Matrix.fromRows (A D) (B D)

def copair (A : X.Mat Z) (B : Y.Mat Z) : (X + Y).Mat Z :=
  fun D => Matrix.fromCols (A D) (B D)

def perm (e : (D : ℕ) → X.ix D ≃ Y.ix D) : X.Mat Y :=
  fun D => (X.id D).submatrix (e D).symm (fun i => i)

end Mat

def fst (X Y : Mold) : (X + Y).Mat X := X.id.copair 0
def snd (X Y : Mold) : (X + Y).Mat Y := Mat.copair 0 Y.id
def inl (X Y : Mold) : X.Mat (X + Y) := X.id.pair 0
def inr (X Y : Mold) : Y.Mat (X + Y) := Mat.pair 0 Y.id

def swap (X Y : Mold) : (X * Y).Mat (Y * X) :=
  Mat.perm fun _ => Equiv.prodComm _ _

def lunit (X : Mold) : (1 * X).Mat X :=
  Mat.perm fun _ => Equiv.punitProd _

def runit (X : Mold) : (X * 1).Mat X :=
  Mat.perm fun _ => Equiv.prodPUnit _

def assoc (X Y Z : Mold) : (X * Y * Z).Mat (X * (Y * Z)) :=
  Mat.perm fun _ => Equiv.prodAssoc _ _ _

def num (x : ℕ → SeedC03.KB) : Mat 1 1 :=
  fun D => Matrix.of fun _ _ => x D

def Fits (k : ℕ) (n : ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ᶠ D in divFilter, n D ≤ C * (D ^ 2) ^ k

def Basic : Mold → Prop :=
  Mold.rec True True (fun _ _ _ => False)
    (fun X Y h k => h ∧ k ∧ X.grade = Y.grade)
    (fun _ _ h k => h ∧ k)

def Good (g : Ground) : Mold → Prop :=
  Mold.rec True True
    (fun k n e => Fits k n ∧ Based g (entries e) ∧ Pays 0 (entries e) ∧
      ∀ᶠ D in divFilter, e D * e D = e D)
    (fun X Y h k => h ∧ k ∧ X.grade = Y.grade)
    (fun _ _ h k => h ∧ k)

structure Mat.Prim (g : Ground) {X Y : Mold} (A : X.Mat Y) : Prop where
  src : X.Basic
  tgt : Y.Basic
  grade : X.grade = Y.grade
  based : Based g (entries A)
  integral : ∀ᶠ D in divFilter, ∀ i j, IsIntegral ℤ (A D i j)
  paid : ∃ h : ℝ, Pays (h • Bill.atRP none) (entries A)

structure Mat.Good (g : Ground) {X Y : Mold} (A : X.Mat Y) : Prop where
  src : X.Good g
  tgt : Y.Good g
  grade : X.grade = Y.grade
  based : Based g (entries A)
  left : ∀ᶠ D in divFilter, Y.id D * A D = A D
  right : ∀ᶠ D in divFilter, A D * X.id D = A D

structure Mat.Global (g : Ground) {X Y : Mold} (A : X.Mat Y) : Prop extends A.Good g where
  paid : ∃ d, Pays d (entries A)

def Mat.rate {X Y : Mold} (A : X.Mat Y) (D : ℕ) : ℝ :=
  ((A D).rank : ℝ) / dsq D ^ X.grade

def plain (k : ℕ) (n : ℕ → ℕ) : Mold :=
  atom k n (fun _ => 1)

end Mold

/-! ## 6. Zones (`C03/Lit/Zone.lean`) -/

structure Zone (r : RP) where
  carrier : Set (Abs r)
  field : ∃ F : NF, ∀ ⦃v w : Abs r⦄, v.restr F = w.restr F → (v ∈ carrier ↔ w ∈ carrier)

namespace Zone

variable {r : RP}

instance : SetLike (Zone r) (Abs r) :=
  ⟨carrier, by rintro ⟨_, _⟩ ⟨_, _⟩ e; cases e; rfl⟩

instance : PartialOrder (Zone r) := PartialOrder.ofSetLike (Zone r)

def Over (S : Zone r) (g : Ground) : Prop :=
  ∀ ⦃v w : Abs r⦄, GroundExt.Same g v w → (v ∈ S ↔ w ∈ S)

lemma exists_over (S : Zone r) : ∃ F : NF, S.Over F := S.field

lemma over_all (S : Zone r) : S.Over ⊤ := by
  intro _ _ h
  exact h ▸ Iff.rfl

lemma Over.mono {S : Zone r} {g h : Ground} (hS : S.Over g) (le : g ≤ h) : S.Over h :=
  fun _ _ p => hS (p.mono le)

lemma Over.eventually {S : Zone r} {g : Ground} (hS : S.Over g) :
    ∀ᶠ (F : NF) in GroundExt.viaNF g, S.Over F := by
  cases g with
  | none =>
    obtain ⟨F, hF⟩ := S.exists_over
    exact (eventually_ge_atTop F).mono fun _ h => hF.mono (WithTop.coe_le_coe.mpr h)
  | some F => simpa [GroundExt.viaNF] using (show S.Over (F : Ground) from hS)

lemma eventually_over (S : Zone r) : ∀ᶠ (F : NF) in atTop, S.Over F :=
  S.over_all.eventually

def zip (f : Prop → Prop → Prop) (S T : Zone r) : Zone r where
  carrier := {v | f (v ∈ S) (v ∈ T)}
  field := by
    obtain ⟨F, h, k⟩ := (S.eventually_over.and T.eventually_over).exists
    exact ⟨F, fun _ _ e => iff_of_eq (congrArg₂ f (propext (h e)) (propext (k e)))⟩

instance : Top (Zone r) := ⟨⟨Set.univ, ⊥, fun _ _ _ => Iff.rfl⟩⟩
instance : Bot (Zone r) := ⟨⟨∅, ⊥, fun _ _ _ => Iff.rfl⟩⟩
instance : Max (Zone r) := ⟨zip Or⟩
instance : Min (Zone r) := ⟨zip And⟩
instance : Compl (Zone r) := ⟨zip (fun _ b => ¬b) ⊥⟩
instance : SDiff (Zone r) := ⟨zip (fun a b => a ∧ ¬b)⟩
instance : HImp (Zone r) := ⟨zip (fun a b => a → b)⟩

instance : BooleanAlgebra (Zone r) :=
  SetLike.coe_injective.booleanAlgebra _ Iff.rfl Iff.rfl
    (fun _ _ => rfl) (fun _ _ => rfl) rfl rfl (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

def Has (S : Zone r) {q : RP} (v : Abs q) : Prop :=
  ∃ e : q = r, (e ▸ v : Abs r) ∈ S

lemma Has.eq {S : Zone r} {q : RP} {u : Abs q} (h : S.Has u) : q = r := h.choose

lemma Over.has_iff {S : Zone r} {g : Ground} (hS : S.Over g) {q : RP} {u u' : Abs q}
    (h : GroundExt.Same g u u') : S.Has u ↔ S.Has u' := by
  by_cases eq : q = r
  · subst q
    simpa [Has] using hS h
  · simp [Has, eq]

open Classical in
def bill (S : Zone r) : Bill where
  fn _ u := if S.Has u then 1 else 0
  cofinite := by
    filter_upwards [eventually_cofinite_ne r] with q h _
    exact ite_eq_right (fun p => h p.eq)
  field := by
    obtain ⟨F, hF⟩ := S.exists_over
    exact ⟨F, fun _ _ _ e => if_congr (hF.has_iff e) rfl rfl⟩

def weight (S : Zone r) : ℝ := S.bill.deg

end Zone

end Conjectures.Bsd.RadcomMegaC07C08
