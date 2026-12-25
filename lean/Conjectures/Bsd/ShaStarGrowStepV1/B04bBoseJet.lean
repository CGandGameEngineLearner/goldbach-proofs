import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.B04aBoseDevice

noncomputable section

namespace Conjectures.Bsd.SgCapacityScreenV1.Bose

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits
open Conjectures.Bsd.SgCapacityScreenV1
open Conjectures.Bsd.SgCapacityScreenV1.P
open Conjectures.Bsd.SgCapacityScreenV1.ScoreSector
open Conjectures.Bsd.SgCapacityScreenV1.Mom
open Filter Topology MeasureTheory
open scoped Classical

-- === RankCircuits/Bose/Tap.lean ===





open scoped Classical

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

namespace Device

variable [CommRing A] [Algebra K A]

abbrev tap [Monoid B] (s : S) (b : ℝ) (x : B) : Device S B :=
  atom s (fun n : ℕ => b*n) (fun n => x^n)

lemma here_tap (s : S) (b : ℝ) (x : A) : Here s (tap s b x) :=
  here_atom ..

lemma stock_tap (s : S) (b : ℝ) (x : A) : Stock P (tap s b x) := by
  constructor
  · exact here_le (here_pure ..) (here_tap ..) (fun _ => 0) (by simp) (by simp)
  · exact here_le ((here_tap ..).prod (here_tap ..)) (here_tap ..) (fun z => z.1+z.2)
      (by simp [pow_add]) (by simp [mul_add])

omit [Algebra K A] in
lemma tap_map [CommRing B] [Algebra K B] {H : Type*} [FunLike H A B] [MonoidHomClass H A B]
    (f : H) (s : S) (b : ℝ) (x : A) :
    Same P ((tap s b x).map f) (tap s b (f x)) :=
  same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => map_pow f ..) (fun _ => rfl)

lemma tap_weaken (s : S) {a b : ℝ} (hab : a ≤ b) (x : A) :
    Le P (tap s a x) (tap s b x) :=
  here_le (here_tap ..) (here_tap ..) id (by simp)
    (fun _ => mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _))

lemma tap_mul (s : S) (a b : ℝ) (x y : A) :
    Le P (tap s (a+b) (x*y)) ((tap s a x).prod (tap s b y)) :=
  here_le (here_tap ..) ((here_tap ..).prod (here_tap ..))
    (fun n => (n,n)) (fun _ => mul_pow ..) (fun _ => (add_mul ..).le)

lemma tap_neg_le (s : S) (b : ℝ) (x : A) :
    Le P (tap s b (-x)) (tap s b x) :=
  here_le_mul (here_tap ..) (here_tap ..) id (fun n => (-1)^n)
    (by simp [Algebra.smul_def, ← mul_pow]) (by simp)

lemma tap_neg (s : S) (b : ℝ) (x : A) :
    Same P (tap s b (-x)) (tap s b x) :=
  (tap_neg_le ..).antisymm (by simpa using tap_neg_le P s b (-x))

lemma tap_add (s : S) (b : ℝ) (x y : A) :
    Le P (tap s b (x+y)) ((tap s b x).prod (tap s b y)) := by
  refine here_le_sum (here_tap ..) ((here_tap ..).prod (here_tap ..))
    (fun n j => (j,n-j)) (fun n j => n.choose j) (fun n => Finset.range (n+1)) ?_ ?_
  · intro n
    simp [Algebra.smul_def, add_pow,mul_comm]
  · intro n j hj _
    rw [Finset.mem_range] at hj
    change _ ≤ b*j+b*(n-j : ℕ)
    rw [← mul_add, ← Nat.cast_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hj)]
    exact add_le_of_nonpos_right (Real.log_nonpos (v.nonneg _) (P.ultra.apply_natCast_le_one (by simp) (map_one _)))

lemma tap_sub (s : S) (b : ℝ) (x y : A) :
    Le P (tap s b (x-y)) ((tap s b x).prod (tap s b y)) := by
  rw [sub_eq_add_neg]
  exact (tap_add ..).trans ((tap_neg ..).le.prod_right _)

lemma tap_pow_recover (s : S) (a b : ℝ) (x : A) {k : ℕ} (hk : 0 < k) :
    Le P (tap s a x)
      (((tap s (k*a) (x^k)).prod (tap s b x)).bonus (|a-b| * k)) := by
  refine here_le (here_tap ..) (((here_tap ..).prod (here_tap ..)).bonus _)
    (fun n => (n/k,n % k)) ?_ ?_
  · simp [← pow_mul, ← pow_add, Nat.div_add_mod]
  · intro n
    change a*n ≤ k*a*(n/k : ℕ) + b*(n % k : ℕ) + _

    have h := mul_le_mul (le_abs_self (a-b))
      (Nat.cast_le (α:=ℝ) |>.mpr (Nat.mod_lt n hk).le)
      (Nat.cast_nonneg _) (abs_nonneg _)
    conv_lhs => rw [← Nat.div_add_mod n k, Nat.cast_add, Nat.cast_mul]
    linarith

end Device


-- === RankCircuits/Bose/Bundle.lean ===





open scoped Classical

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

open Conjectures.Bsd.SgCapacityScreenV1.Mom

namespace Device
variable [CommRing A] [Algebra K A]

abbrev bundle (F : Finset (Pair S)) (x : A) : Device S A :=
  pi fun p : F => tap p.val.site p.val.score x

lemma bundle_val_pow (F : Finset (Pair S)) (x : A) (d : F → ℕ) :
    (bundle F x).val d = x^(∑ p, d p) := by
  simp [Finset.prod_pow_eq_pow_sum]

lemma stock_bundle (F : Finset (Pair S)) (x : A) : Stock P (bundle F x) :=
  stock_pi fun _ => stock_tap ..

variable {P} {F G : Finset (Pair S)} {x : A}

lemma Stock.bundle_le {D : Device S A} (h : Stock P D)
    (ht : ∀ p ∈ F, Le P (tap p.site p.score x) D) :
    Le P (bundle F x) D :=
  h.pi_le fun p => ht p p.property

lemma tap_le_bundle {p : Pair S} (h : p ∈ F) : Le P (tap p.site p.score x) (bundle F x) :=
  le_pi (D := fun q : F => tap q.val.site q.val.score x) (fun _ => stock_tap ..) ⟨p,h⟩

lemma bundle_fit (h : ∀ p ∈ F, ∃ q ∈ G, Pair.Fits p q) :
    Le P (bundle F x) (bundle G x) := by
  refine (stock_bundle ..).bundle_le (fun p hp => ?_)
  obtain ⟨q,hq,e,i⟩ := h p hp
  rw [e]
  exact (tap_weaken _ _ i _).trans (tap_le_bundle hq)

lemma bundle_mono (h : F ⊆ G) : Le P (bundle F x) (bundle G x) :=
  (stock_bundle ..).bundle_le fun _ hp => tap_le_bundle (h hp)

variable (P F G x)

lemma bundle_union :
    Same P (bundle (F ∪ G) x) ((bundle F x).prod (bundle G x)) := by
  refine Le.antisymm ?_ ((stock_bundle ..).sup (bundle_mono Finset.subset_union_left)
    (bundle_mono Finset.subset_union_right))
  refine ((stock_bundle ..).prod (stock_bundle ..)).bundle_le fun p hp => ?_
  rcases Finset.mem_union.mp hp with hp | hp
  · exact (tap_le_bundle hp).trans ((stock_bundle ..).fst _)
  · exact (tap_le_bundle hp).trans ((stock_bundle ..).snd _)

lemma bundle_empty : Same P (bundle ∅ x) (pure 1) :=
  pi_empty _

lemma bundle_singleton (p : Pair S) :
    Same P (bundle {p} x) (tap p.site p.score x) := by
  refine ((stock_tap ..).bundle_le ?_).antisymm (tap_le_bundle (by simp))
  intro q h
  rw [Finset.mem_singleton.mp h]
  exact Le.refl _

lemma bundle_add (y : A) : Le P (bundle F (x+y)) ((bundle F x).prod (bundle F y)) :=
  ((stock_bundle ..).prod (stock_bundle ..)).bundle_le fun _ hp =>
    (tap_add ..).trans ((tap_le_bundle hp).prod (tap_le_bundle hp))

lemma bundle_neg : Same P (bundle F (-x)) (bundle F x) :=
  same_pi fun _ => tap_neg ..

omit [Algebra K A] in
lemma bundle_map [CommRing B] [Algebra K B] {H : Type*} [FunLike H A B] [MonoidHomClass H A B]
    (f : H) :
    Same P ((bundle F x).map f) (bundle F (f x)) :=
  same_equiv (.refl _) (fun _ _ _ h => h)
    (fun _ => by change f _ = _; rw [bundle_val_pow, bundle_val_pow, map_pow]; rfl) (fun _ => rfl)

lemma bundle_index {I : Type} [Fintype I] (p : I → Pair S)
    (h : ∀ q, q ∈ F ↔ ∃ i, p i = q) :
    Same P (bundle F x) (pi fun i => tap (p i).site (p i).score x) := by
  refine Le.antisymm ((stock_pi (fun _ => stock_tap ..)).bundle_le ?_)
    ((stock_bundle ..).pi_le (fun i => tap_le_bundle ((h _).2 ⟨i,rfl⟩)))
  intro q hq
  obtain ⟨i,rfl⟩ := (h q).1 hq
  exact le_pi (D := fun j => tap (p j).site (p j).score x) (fun _ => stock_tap ..) i

end Device


-- === RankCircuits/Bose/Row.lean ===





open scoped Classical

variable {S A B K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

open Conjectures.Bsd.SgCapacityScreenV1.Mom

open Polynomial

namespace Device
variable [CommRing A] [Algebra K A]

abbrev outputLeg (r : Pair S) : Device S ℕ :=
  atom r.site (fun e : ℕ => -(r.score*e)) id

abbrev row (r : Pair S) (D : Device S A[X]) : Device S A :=
  D.join (outputLeg r) fun p n => p.coeff n

abbrev inject (D : Device S A) : Device S A[X] :=
  D.map Polynomial.C

abbrev rowRead (R : Reader S K A) (r : Pair S) : Reader S K A[X] :=
  R.join (outputLeg r) fun l e => l.comp ((lcoeff A e).restrictScalars K)

lemma bill_row (R : Reader S K A) (r) (D : Device S A[X]) :
    bill P R (D.row r) = bill P (rowRead R r) D := by
  let e : R.X × (D.X × ℕ) ≃ (R.X × ℕ) × D.X :=
    (Equiv.prodCongr (.refl _) (.prodComm ..)).trans (Equiv.prodAssoc ..).symm
  unfold bill
  refine price_eq P e (fun _ _ _ h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩) (fun _ => rfl) ?_
  rintro ⟨i,x,n⟩
  exact (add_assoc ..).symm.trans (add_right_comm ..)

variable {P}

lemma Le.row {D E : Device S A[X]} (h : Le P D E) (r) :
    Le P (D.row r) (E.row r) := by
  refine ⟨fun R => ?_⟩
  rw [bill_row,bill_row]
  exact h.test _

lemma Same.row {D E : Device S A[X]} (h : Same P D E) (r) :
    Same P (D.row r) (E.row r) :=
  (h.le.row r).antisymm (h.ge.row r)

lemma row_inject (D : Device S A[X]) (B : Device S A) (r) :
    Same P ((B.inject.prod D).row r) (B.prod (D.row r)) :=
  same_equiv (.prodAssoc ..) (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
    (fun _ => Polynomial.coeff_C_mul ..) (fun _ => add_assoc ..)

lemma row_bonus (D : Device S A[X]) (b : ℝ) (r) :
    Same P ((D.bonus b).row r) ((D.row r).bonus b) :=
  same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => rfl) (fun _ => add_right_comm ..)

lemma row_tap (r : Pair S) (D : Device S A[X]) :
    Same P ((D.prod (tap r.site r.score Polynomial.X)).row r) (D.row r) := by
  refine Le.antisymm ?_ (((stock_tap ..).fst D).row _)
  refine le_mul
    (fun p => (p.1.1,p.2-p.1.2))
    (fun p => if p.1.2 ≤ p.2 then 1 else 0)
    (fun i _ _ h => ⟨h.1.1,fun e => congrArg₂ _ (h.2 e) (h.1.2 e)⟩)
    (Layout.At.pure (s:=r.site) ?_) ?_ ?_
  · intro p q h
    simp [h.1.2 rfl,h.2 rfl]
  · rintro ⟨⟨x,n⟩,e⟩
    simp [Polynomial.coeff_mul_X_pow']
  · rintro ⟨⟨x,n⟩,e⟩
    by_cases h : n ≤ e
    · simp [h,Nat.cast_sub h]
      linarith
    · simp [h]

lemma row_slide (r : Pair S) (z : A) (D : Device S A[X]) :
    Le P ((D.map (taylorAlgHom z)).row r)
      ((D.row r).prod (tap r.site r.score z)) := by
  let F (x : D.X) (e : ℕ) := Finset.range ((hasseDeriv e (D.val x)).natDegree+1)
  refine le_sum ((Set.finite_singleton _).subset (Layout.supp_atom r.site ℕ))
    (fun p => ((p.1.1,p.2+p.1.2),p.2)) (fun p => (p.2+p.1.2).choose p.1.2)
    (fun i _ _ h => ⟨⟨h.1.1,fun e => congrArg₂ _ (h.2 e) (h.1.2 e)⟩,h.2⟩)
    (Layout.At.pure (s:=r.site) ?_) (fun x => F x.1 x.2)
    ?_ ?_ ?_
  · intro p q h; simp [h.1.2 rfl,h.2 rfl]
  · rintro ⟨x,e⟩ j hj
    simp [F] at hj
    rw [← smul_eq_zero]
    simp [Algebra.smul_def, ← mul_assoc, ← hasseDeriv_coeff,coeff_eq_zero_of_natDegree_lt hj]
  · rintro ⟨x,e⟩
    simp [taylor_coeff, eval_eq_sum_range, F, Algebra.smul_def, hasseDeriv_coeff, mul_assoc]
  · rintro ⟨⟨x,e⟩,j⟩ _ _
    have : Real.log (v ((j+e).choose e)) ≤ 0 :=
      Real.log_nonpos (v.nonneg _) (P.ultra.apply_natCast_le_one (by simp) (map_one _))
    simp
    linarith

lemma le_deg (D E : Device S A) (e : D.X ≃ E.X)
    (hl : D.loc.Local E.loc e) (hw : ∀ x, D.w x = E.w (e x))
    (d : D.X → ℝ) (hd : (ScoreSector.IsScore D.loc) d)
    (target : ∀ x, d x ≠ 0 → D.val x = 0)
    (source : ∀ x, d x < 0 → E.val (e x) = 0)
    (same : ∀ x, d x = 0 → D.val x = E.val (e x)) :
    Le P D E := by
  let E' : Device S A := { D with val := fun x => E.val (e x) }
  refine Le.trans (E:=E') ?_ (same_equiv (D:=E') e hl (fun _ => rfl) hw).le
  refine ⟨fun R => ?_⟩
  unfold bill price
  apply (ScoreSector.sector_le_deg_zero P) (hd.pull (R.loc.local_snd D.loc))
  · intro p h
    exact (congrArg (R.val p.1) (source p.2 h)).trans (map_zero _)
  · intro p h
    exact congrArg (R.val p.1) (same p.2 h)
  · intro p h
    by_contra hn
    exact h ((congrArg (R.val p.1) (target p.2 hn)).trans (map_zero _))

end Device


-- === RankCircuits/Bose/Unit.lean ===





open scoped Classical

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

namespace Device

variable [CommRing A] [Algebra K A]

abbrev flat (L : A →ₗ[K] K) : Reader S K A := pure L

lemma bill_flat (L : A →ₗ[K] K) (D : Device S A) :
    bill P (flat L) D = (D.map L).price P := by
  unfold bill
  refine price_eq P (.punitProd _) (fun _ _ _ h => h.2)
    (fun _ => rfl) (fun _ => zero_add _)

variable {P}

lemma Le.price {D E : Device S K} (h : Le P D E) : D.price P ≤ E.price P := by
  have := h.test (flat LinearMap.id)
  rw [bill_flat,bill_flat] at this
  exact this

lemma Same.price {D E : Device S K} (h : Same P D E) : D.price P = E.price P :=
  h.le.price.antisymm h.ge.price

variable (P)

structure Scalar (D : Device S A) (c : EReal) : Prop where
  bill : ∀ R, Device.bill P R D = Device.bill P R (pure 1) + c

lemma scalar_one : Scalar P (pure (1:A)) 0 :=
  ⟨fun _ => (add_zero _).symm⟩

lemma scalar_map (D : Device S K) :
    Scalar P (D.map (algebraMap K A)) (D.price P) := by
  refine ⟨fun R => ?_⟩
  unfold bill
  rw [← price_prod]
  let e : (R.X × D.X) ≃ (R.X × Unit) × D.X :=
    Equiv.prodCongr (Equiv.prodPUnit _).symm (.refl _)
  refine price_eq P e (fun _ _ _ h => ⟨⟨h.1,trivial⟩,h.2⟩) ?_ ?_
  · rintro ⟨i,x⟩
    change R.val i (algebraMap K A (D.val x)) = R.val i 1 * D.val x
    simpa [Algebra.smul_def, mul_comm] using map_smul (R.val i) (D.val x) (1:A)
  · rintro ⟨i,x⟩
    exact (congrArg (· + D.w x) (add_zero (R.w i))).symm

variable {P} {D E : Device S A} {a b : EReal}

lemma Scalar.right (h : Scalar P D a) (R) (E : Device S A) :
    Device.bill P R (E.prod D) = Device.bill P R E + a := by
  rw [bill_prod,h.bill, ← bill_prod, (prod_one ..).test]

lemma Scalar.left (h : Scalar P D a) (R) (E : Device S A) :
    Device.bill P R (D.prod E) = Device.bill P R E + a := by
  rw [(prod_comm ..).test,h.right]

lemma Scalar.prod (h : Scalar P D a) (i : Scalar P E b) :
    Scalar P (D.prod E) (a+b) := by
  exact ⟨fun _ => by rw [i.right,h.bill,add_assoc]⟩

lemma Scalar.same (h : Scalar P D a) (i : Same P D E) : Scalar P E a :=
  ⟨fun _ => by rw [← i.test,h.bill]⟩

lemma Scalar.map [CommRing B] [Algebra K B] (h : Scalar P D a) (f : A →ₐ[K] B) :
    Scalar P (D.map f) a := by
  refine ⟨fun R => ?_⟩
  rw [← (show Same P ((pure 1).map f) (pure 1) from
    same_equiv (.refl _) (fun _ _ _ h => h) (fun _ => map_one f) (fun _ => rfl)).test]
  exact h.bill (R.map fun l => l.comp f.toLinearMap)

end Device


-- === RankCircuits/Bose/Model.lean ===





open scoped Classical

variable {S A B K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

open Conjectures.Bsd.SgCapacityScreenV1.Mom

open Polynomial

namespace Device
variable [CommRing A] [Algebra K A]

abbrev modelDevice (A : Type) [CommRing A] (r : Pair S) (F : Finset (Pair S)) :
    Device S A :=
  (bundle F Polynomial.X).row r

omit [Algebra K A] in
lemma model_val (r : Pair S) (F : Finset (Pair S)) (d : F → ℕ) (e : ℕ) :
    (modelDevice A r F).val (d,e) = if ∑ p, d p = e then 1 else 0 := by
  simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow, eq_comm]

end Device

open Device

def model (r : Pair S) (F : Finset (Pair S)) : EReal :=
  (modelDevice K r F).price P

variable [CommRing A] [Algebra K A]

lemma model_scalar (r : Pair S) (F : Finset (Pair S)) :
    Scalar P (modelDevice A r F) (model P r F) := by
  refine (scalar_map P (modelDevice K r F)).same
    (same_equiv (.refl _) (fun _ _ _ h => h) ?_ (fun _ => rfl))
  rintro ⟨d,e⟩
  simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow]

lemma model_mono (r : Pair S) {F G : Finset (Pair S)} (h : F ⊆ G) :
    model P r F ≤ model P r G :=
  ((bundle_mono h).row r).price

lemma model_fit (r : Pair S) {F G : Finset (Pair S)}
    (h : ∀ p ∈ F, ∃ q ∈ G, Pair.Fits p q) :
    model P r F ≤ model P r G :=
  ((bundle_fit h).row r).price

lemma model_insert (r : Pair S) (F : Finset (Pair S)) :
    model P r (insert r F) = model P r F := by
  rw [← Finset.union_singleton]
  unfold model
  refine Same.price (Same.trans ?_ (row_tap r (bundle F Polynomial.X)))
  exact ((bundle_union ..).trans ((Same.refl _).prod (bundle_singleton ..))).row _

abbrev modelLayout {I : Type} (row : S) (site : I → S) :
    Layout S ((I → ℕ) × ℕ) :=
  (Layout.pi fun i => .atom (site i) ℕ).prod (.atom row ℕ)

lemma model_index {I : Type} [Fintype I] (r : Pair S) (F : Finset (Pair S)) (p : I → Pair S)
    (h : ∀ q, q ∈ F ↔ ∃ i, p i = q) :
    model P r F = (ScoreSector.sector P) (modelLayout r.site (fun i => (p i).site))
      (fun (d,e) => ∑ i, (p i).score * d i - r.score * e)
      (fun (d,e) => if ∑ i, d i = e then 1 else 0) := by
  unfold model
  rw [show modelDevice K r F = row r (bundle F Polynomial.X) from rfl]
  rw [((bundle_index P F (Polynomial.X : K[X]) p h).row r).price]
  unfold price
  refine (ScoreSector.sector_equiv P) (.refl _) (fun _ _ _ h => h) ?_ (fun _ => rfl)
  rintro ⟨d,e⟩
  simp [Finset.prod_pow_eq_pow_sum, coeff_X_pow, eq_comm]


end Conjectures.Bsd.SgCapacityScreenV1.Bose
