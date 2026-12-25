import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.B04bBoseJet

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

-- === RankCircuits/Bose/Mask.lean ===





open scoped Classical

variable {S A B K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

open Conjectures.Bsd.SgCapacityScreenV1.Mom

open Polynomial

namespace Device
variable [CommRing A] [Algebra K A]

variable (r : Pair S) (F G : Finset (Pair S))

abbrev mask (r : Pair S) (F G : Finset (Pair S)) (z : A) :=
  ((bundle F Polynomial.X).prod (bundle G (C z + Polynomial.X))).row r

lemma mask_zero :
    Same P (mask r F G (0:A)) (modelDevice A r (F∪G)) := by
  unfold mask
  rw [map_zero,zero_add]
  exact ((bundle_union ..).row _).symm

lemma bundle_inject (z : A) :
    Same P (bundle F (C z)) ((bundle F z).inject) :=
  (bundle_map ..).symm

lemma row_inject_right (D : Device S A[X]) (B : Device S A) :
    Same P ((D.prod B.inject).row r) ((D.row r).prod B) :=
  ((prod_comm ..).row r).trans ((row_inject ..).trans (prod_comm ..))

lemma mask_add_right (z w : A) :
    Le P (mask r F G (z+w)) ((mask r F G z).prod (bundle G w)) := by
  unfold mask
  rw [map_add, add_right_comm (C z) (C w)]
  apply Le.trans _ (row_inject_right ..).le
  apply Le.row
  apply Le.trans _ (prod_assoc ..).ge
  exact ((bundle_add ..).trans ((bundle_inject ..).le.prod_right _)).prod_right _

lemma row_slide' (D : Device S A[X]) (z : A) :
    Le P (D.row r)
      (((D.map (taylorAlgHom (-z))).row r).prod (tap r.site r.score z)) := by
  refine Le.trans ?_ (row_slide r z (D.map (taylorAlgHom (-z))))
  apply Le.row
  refine le_of id (fun _ _ _ h => h) ?_ (fun _ => le_rfl)
  simp [taylor_taylor]

lemma mask_add_left (z w : A) :
    Le P (mask r F G (w+z)) ((bundle (insert r F) w).prod (mask r F G z)) := by
  let y : A[X] := Polynomial.X
  have h : Le P
      (((bundle F y).prod (bundle G (C (w+z) + y))).map (taylorAlgHom (-w)))
      ((bundle F w).inject.prod ((bundle F y).prod (bundle G (C z+y)))) := by
    let φ := (taylorAlgHom (-w)).restrictScalars K
    have h₁ : φ y = C (-w) + y := by simp [φ,y,add_comm]
    have h₂ : φ (C (w+z)+y) = C z + y := by simp [φ,y]; abel
    refine (map_prod_device _ _ φ).le.trans ?_
    refine ((bundle_map ..).le.prod (bundle_map ..).le).trans ?_
    rw [h₁,h₂,map_neg]
    refine ((bundle_add ..).prod_left _).trans ?_
    refine (prod_assoc ..).le.trans ?_
    exact ((bundle_neg ..).trans (bundle_inject ..)).le.prod_left _

  refine (row_slide' P r _ w).trans ?_
  refine (((h.row r).trans (row_inject ..).le).prod_left _).trans ?_
  refine (prod_comm ..).le.trans ((prod_assoc ..).ge.trans ?_)
  exact ((stock_bundle ..).sup (tap_le_bundle (by simp))
    (bundle_mono (Finset.subset_insert ..))).prod_left _

lemma mask_le_left (x : A) :
    Le P (mask r F G x)
      ((bundle (insert r F) x).prod (modelDevice A r (F∪G))) :=
  (by simpa only [add_zero] using
    (mask_add_left P r F G 0 x).trans ((mask_zero ..).le.prod_right _))

omit [Algebra K A] in
lemma mask_val (x : A) (f : F → ℕ) (g : G → ℕ) (e : ℕ) :
    (mask r F G x).val ((f,g),e) =
      (Polynomial.X^(∑ p, f p) * (C x + Polynomial.X)^(∑ p, g p)).coeff e := by
  simp [Finset.prod_pow_eq_pow_sum]

lemma mask_low (x : A) :
    Le P ((bundle G x).prod (modelDevice A r F)) (mask r F G x) := by
  refine le_deg _ _
    ((Equiv.prodAssoc ..).symm.trans (Equiv.prodCongr (.prodComm ..) (.refl _)))
    (fun _ _ _ h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩) ?_
    (fun p => p.2.2 - (↑(∑ q, p.2.1 q) : ℝ))
    ?_ ?_ ?_ ?_
  · intro p; exact (add_assoc ..).symm.trans (congrArg (· + _) (add_comm ..))

  · refine (ScoreSector.At.isScore (s:=r.site) ?_).sub ?_
    · exact fun _ _ h => congrArg _ (h.2.2 rfl)
    · simp_rw [Nat.cast_sum]
      exact ScoreSector.IsScore.sum fun p _ =>
        ScoreSector.At.isScore (s:=p.val.site) (fun _ _ h => congrArg _ (h.2.1 p rfl))
  · rintro ⟨g,f,e⟩ h
    have ne : e ≠ ∑ q, f q := by
      exact fun he => h (by rw [he,sub_self])
    simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow]
    intro eq; exact (ne eq).elim
  · rintro ⟨g,f,e⟩ h
    have lt : e < ∑ q, f q := Nat.cast_lt.mp (sub_neg.mp h)
    simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow_mul']
    intro ge; exact (lt.not_ge ge).elim
  · rintro ⟨g,f,e⟩ h
    have he : e = ∑ q, f q := Nat.cast_inj.mp (sub_eq_zero.mp h)
    subst e
    simp [Finset.prod_pow_eq_pow_sum,coeff_X_pow_mul',coeff_X_pow]
    rw [← constantCoeff_apply,map_pow]; simp

lemma mask_high (x : A) :
    Le P (modelDevice A r (F∪G)) (mask r F G x) := by
  refine (mask_zero ..).ge.trans ?_
  have criterion := le_deg (P := P) (mask r F G 0) (mask r F G x)
  -- Expose projections before supplying identity equivalence (replay performance).
  dsimp only at criterion
  refine criterion (.refl _) (fun _ _ _ h => h) (fun _ => rfl)
    (fun p => ((↑(∑ q, p.1.1 q) : ℝ) + ↑(∑ q, p.1.2 q)) - p.2)
    ?_ ?_ ?_ ?_
  · simp_rw [Nat.cast_sum]
    exact ScoreSector.IsScore.sub (.add
      (.sum (fun p _ => ScoreSector.At.isScore (s:=p.val.site)
        (fun _ _ h => congrArg _ (h.1.1 p rfl))))
      (.sum (fun p _ => ScoreSector.At.isScore (s:=p.val.site)
        (fun _ _ h => congrArg _ (h.1.2 p rfl)))))
      (ScoreSector.At.isScore (s:=r.site) (fun _ _ h => congrArg _ (h.2 rfl)))
  · rintro ⟨⟨f,g⟩,e⟩ h
    simp only [id_eq, Finset.prod_pow_eq_pow_sum]
    rw [map_zero, zero_add, ← pow_add, coeff_X_pow, ite_eq_right]
    intro eq; exact h (by rw [eq,Nat.cast_add,sub_self])
  · rintro ⟨⟨f,g⟩,e⟩ h
    have h' : ∑ i, f i + ∑ i, g i < e := by exact_mod_cast sub_neg.mp h
    simp only [Equiv.refl_apply, id_eq, Finset.prod_pow_eq_pow_sum]
    rw [coeff_X_pow_mul',ite_eq_left (by omega),add_comm (C x),
      coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]

  · rintro ⟨⟨f,g⟩,e⟩ h
    have h' : ∑ i, f i + ∑ i, g i = e := by exact_mod_cast sub_eq_zero.mp h
    subst e
    simp only [Equiv.refl_apply, id_eq, Finset.prod_pow_eq_pow_sum]
    rw [coeff_X_pow_mul',coeff_X_pow_mul',
      ite_eq_left (Nat.le_add_right ..),ite_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left, add_comm (C x),coeff_X_add_C_pow]
    simp

lemma universal (R : Reader S K A) (z : A) :
    bill P R (bundle G z) + model P r F ≤
      bill P R (bundle (insert r F) z) + model P r (F∪G) := by
  have h := ((mask_low P r F G z).trans (mask_le_left ..)).test R
  rwa [(model_scalar ..).right,(model_scalar ..).right] at h

lemma mask_bill_ge (R : Reader S K A) (z : A) :
    bill P R (pure 1) + model P r (F∪G) ≤ bill P R (mask r F G z) := by
  rw [← (model_scalar ..).bill]
  exact (mask_high ..).test _

lemma mask_bill_free (R : Reader S K A) (x y : A) :
    bill P R (mask r F G (x+y)) ≤
      bill P R ((bundle (insert r F) x).prod (bundle G y)) + model P r (F∪G) := by
  rw [← (model_scalar ..).right]
  refine ((mask_add_left ..).trans (Le.trans ?_ (prod_assoc ..).ge)).test R
  apply Le.prod_right
  simpa only [zero_add] using (mask_add_right P r F G 0 y).trans
    ((prod_comm ..).le.trans ((mask_zero ..).le.prod_right _))

lemma row_bundle_fold (D : Device S A[X]) :
    Same P (((bundle (insert r F) Polynomial.X).prod D).row r)
      (((bundle F Polynomial.X).prod D).row r) := by
  rw [← Finset.union_singleton]
  let Y : A[X] := Polynomial.X
  refine (((bundle_union P F _ Y).trans
    ((Same.refl _).prod (bundle_singleton ..))).prod (.refl D)).row r |>.trans ?_
  refine (Same.row ?_ _).trans (row_tap ..)
  exact (prod_assoc ..).trans (((Same.refl _).prod (prod_comm ..)).trans (prod_assoc ..).symm)

lemma mask_bill_le (R : Reader S K A) (z : A) (s : Pair S) (H : Finset (Pair S))
    (h : ∀ p ∈ insert s H, ∃ q ∈ insert r F, Pair.Fits p q) :
    bill P R (mask r F G z) + model P s H ≤
      bill P R (bundle (insert s H) z) + model P r F + model P s (H∪G) := by
  let Y : A[X] := Polynomial.X
  let R' := rowRead R r
  have u := universal P s H G (extend R' (bundle (insert r F) Y)) (C z + Y)
  rw [← bill_prod,← bill_prod] at u
  unfold R' at u
  rw [← bill_row,← bill_row,(row_bundle_fold ..).test] at u
  refine u.trans (add_le_add ?_ le_rfl)
  rw [← (model_scalar ..).left]
  refine (Le.trans ?_ ((row_bundle_fold P r F _).trans
    (row_inject_right ..)).le).test R
  apply Le.row
  rw [add_comm (C z)]
  refine ((bundle_add ..).prod_right _).trans ((prod_assoc ..).ge.trans ?_)
  exact ((stock_bundle ..).sup (.refl _) (bundle_fit h)).prod (bundle_inject ..).le

end Device


-- === RankCircuits/Bose/Basic.lean ===





open scoped Classical

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

open Conjectures.Bsd.SgCapacityScreenV1.Mom
open Device hiding X
open Polynomial

lemma price_one : (Device.pure (1:K)).price P = 0 := by
  unfold Device.price

  change (ScoreSector.sector P) (.subsingle S Unit) (fun _ => 0) (fun _ => 1) = 0
  rw [ScoreSector.sector_const_eq,fp_val_one P.toFlexPrice]
  simp

lemma model_empty (r : Pair S) : model P r ∅ = 0 := by
  rw [← price_one P]
  refine Same.price (((bundle_empty P (X : K[X])).row r).trans ?_)
  refine Le.antisymm ?_ ?_
  · refine here_le_mul ?_ (here_pure r.site _) (fun _ => ())
      (fun p => (1:K[X]).coeff p.2) ?_ ?_
    · exact ⟨fun _ _ _ => ⟨fun h e => Prod.ext rfl (h.2 e),
        fun h => ⟨trivial,fun e => congrArg Prod.snd (h e)⟩⟩⟩
    · simp
    · rintro ⟨_,n⟩
      cases n <;> simp [coeff_one]
  · exact le_of (fun _ => ((),0)) (Layout.local_const _ _ _) (by simp) (by simp)

lemma model_nonneg (r : Pair S) (F : Finset (Pair S)) : 0 ≤ model P r F := by
  rw [← model_empty P r]
  exact model_mono P r (Finset.empty_subset _)

def hingeCost (d c : ℝ) := d * -Real.log (1 - Real.exp (-c/d))

lemma model_wire (r p : Pair S) (h : p.score < r.score ∨ p = r) :
    model P r {p} = hingeCost (P.d p.site r.site) (r.score-p.score) := by
  rcases h with h|rfl
  · let T := (tap p.site p.score (X:K[X])).row r
    refine ((bundle_singleton P (X:K[X]) p).row r).price.trans ?_
    change T.price P = _
    refine Eq.trans ?_ ((ScoreSector.sector_wire_geometric P) p.site r.site (sub_pos.mpr h))
    have e : T.val = wire ℕ K := by funext ⟨d,e⟩; simp [T,wire,coeff_X_pow,eq_comm]
    unfold price
    rw [e]
    have hw : (ScoreSector.IsScore T.loc) (fun u => -(r.score-p.score)*u.1) :=
      ScoreSector.At.isScore (s:=p.site) (fun _ _ h => by rw [h.1 rfl])
    refine (ScoreSector.sector_score_congr P) T.isScore hw ?_
    rintro ⟨d,e⟩ hne
    have de : d=e := by simpa [wire] using hne
    simp [T,de]; ring
  · rw [← Finset.insert_empty,model_insert,model_empty]
    have hd : P.d p.site p.site = 0 := pr_d_self P p.site
    rw [hd]
    simp [hingeCost]

private lemma model_reader (r : Pair S) (H F : Finset (Pair S)) :
    bill P (extend (rowRead (flat LinearMap.id) r) (bundle H (X:K[X]))) (bundle F X) =
      model P r (H∪F) := by
  rw [← bill_prod, ← (bundle_union ..).test, ← bill_row,bill_flat]
  rfl

lemma model_increment (r q : Pair S) (F G H : Finset (Pair S)) :
    model P r (H∪G) + model P q F ≤
      model P r (H∪insert q F) + model P q (F∪G) := by
  rw [← model_reader, ← model_reader P r]
  exact universal ..

lemma model_subadd (r : Pair S) (F G : Finset (Pair S)) :
    model P r (F∪G) ≤ model P r F + model P r G := by
  simpa [model_empty,model_insert] using model_increment P r r ∅ G F

lemma model_via (r q : Pair S) (H : Finset (Pair S)) (hq : q ∈ H) (G) :
    model P r (H∪G) ≤ model P r H + model P q G := by
  simpa [model_empty,hq] using model_increment P r q ∅ G H

lemma model_attach_many (r : Pair S) (H : Finset (Pair S))
    {I : Type} (s : Finset I) (p q : I → Pair S)
    (hq : ∀ i ∈ s, q i ∈ insert r H) :
    model P r (H ∪ s.image p) ≤ model P r H + ∑ i ∈ s, model P (q i) {p i} := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have qi : q i ∈ insert r (H ∪ s.image p) := by
      simpa [Finset.insert_union] using
        (Finset.mem_union_left (s.image p) (hq i (by simp)))
    have via := model_via P r (q i) _ qi {p i}
    rw [Finset.insert_union,model_insert,model_insert] at via
    rw [Finset.union_assoc,Finset.union_singleton] at via
    rw [Finset.image_insert,Finset.sum_insert hi, add_comm (model P (q i) _),← add_assoc]
    exact via.trans (add_le_add (ih fun _ h => hq _ (by simp [h])) le_rfl)

lemma ereal_coe_sum {I : Type*} (s : Finset I) (f : I → ℝ) :
    (↑(∑ i ∈ s, f i) : EReal) = ∑ i ∈ s, (f i:EReal) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,EReal.coe_add,ih]

lemma model_bound (r : Pair S) (F : Finset (Pair S))
    (h : ∀ p ∈ F, p.score < r.score ∨ p = r) :
    model P r F ≤ (↑(∑ p ∈ F, hingeCost (P.d p.site r.site) (r.score-p.score)) : EReal) := by
  have hm := model_attach_many P r ∅ F id (fun _ => r) (by simp)
  rw [Finset.empty_union, Finset.image_id, model_empty,zero_add] at hm
  rw [ereal_coe_sum]
  exact hm.trans (Finset.sum_le_sum fun p hp => (model_wire P r p (h p hp)).le)

lemma model_real (r : Pair S) (F : Finset (Pair S))
    (h : ∀ p ∈ F, p.score < r.score ∨ p = r) :
    ((model P r F).toReal : EReal) = model P r F :=
  EReal.coe_toReal ((model_bound P _ _ h).trans_lt (EReal.coe_lt_top _)).ne
    (ne_bot_of_le_ne_bot (by simp : (0:EReal) ≠ ⊥) (model_nonneg ..))

def adjust (b : ℝ) (p : Pair S) : Pair S := ⟨p.site,p.score+b⟩

lemma model_adjust (r : Pair S) (F : Finset (Pair S)) (b : ℝ) :
    model P (adjust b r) (F.image (adjust b)) = model P r F := by
  let D (a : ℝ) := (Device.pi fun p : F =>
      tap p.val.site (p.val.score+a) (X:K[X])).row (adjust a r)
  have h : Same P (modelDevice K (adjust b r) (F.image (adjust b))) (D b) := by
    apply Same.row
    exact bundle_index P _ _ (fun p : F => adjust b p.val) (fun q => by simp)
  unfold model
  rw [h.price]
  let M := modelDevice K r F
  refine (ScoreSector.sector_score_congr P) (D b).isScore M.isScore ?_
  rintro ⟨f,e⟩ hn
  have fe : ∑ p, f p = e := by
    change (modelDevice K r F).val (f,e) ≠ 0 at hn
    rw [model_val] at hn
    split at hn <;> simp_all
  change (∑ p : F, (p.val.score+b)*f p) + -((r.score+b)*e) =
    (∑ p : F, p.val.score*f p) + -(r.score*e)
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, fe]
  ring


-- === RankCircuits/Bose/Jet.lean ===





open Polynomial

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

def Tight (v : AbsoluteValue K ℝ) (p : K[X]) := ∀ n, v (p.coeff n) ≤ 1

lemma small_sum (hv : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, v (f i) ≤ 1) : v (∑ i ∈ s, f i) ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  exact (hv.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)


namespace Tight

variable {p q : K[X]}

lemma one : Tight v 1 := fun n => by simp [coeff_one]; split <;> simp

lemma var : Tight v X := fun n => by rw [coeff_X]; split <;> simp

lemma const {a : K} (ha : v a ≤ 1) : Tight v (Polynomial.C a) :=
  fun n => by rw [coeff_C]; split <;> simp [ha]

lemma neg (hp : Tight v p) : Tight v (-p) := fun n => by simpa using hp n

lemma add (hp : Tight v p) (hq : Tight v q) (hv : IsNonarchimedean v) :
    Tight v (p+q) := fun n => by
  rw [coeff_add]; exact (hv ..).trans (max_le (hp _) (hq _))

lemma mul (hp : Tight v p) (hq : Tight v q) (hv : IsNonarchimedean v) :
    Tight v (p*q) := fun n => by
  rw [coeff_mul]
  exact small_sum hv _ _ (fun _ _ => by
    rw [map_mul]
    calc v (p.coeff _) * v (q.coeff _)
        ≤ 1 * 1 := mul_le_mul (hp _) (hq _) (v.nonneg _) zero_le_one
      _ = 1 := one_mul 1)

lemma pow (hp : Tight v p) (hv : IsNonarchimedean v) (n : ℕ) :
    Tight v (p^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hp hv

lemma prod (hv : IsNonarchimedean v) {ι : Type*} (s : Finset ι) (f : ι → K[X])
    (h : ∀ i ∈ s, Tight v (f i)) : Tight v (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ h g => h.mul g hv) one h

end Tight


namespace Jet

def atPair : K[X] →ₐ[K] (Bool → K[X]) :=
  AlgHom.pi (fun b => aeval (if b then -(X+1) else X))

lemma atPair_X (b : Bool) :
    atPair (X : K[X]) b = if b then -(X+1) else X := by
  simp [atPair]

lemma atPair_X_tight (hv : IsNonarchimedean v) (b : Bool) :
    Tight v (atPair X b) := by
  rw [atPair_X]
  split
  · exact (Tight.var.add .one hv).neg
  · exact Tight.var

abbrev Slot := ℕ × Bool

def read (a : Slot) : (Bool → K[X]) →ₗ[K] K :=
  (lcoeff K a.1).comp (show (Bool → K[X]) →ₗ[K] K[X] from {
    toFun := fun f => f a.2, map_add' := fun _ _ => rfl,
    map_smul' := fun _ _ => rfl })

lemma read_apply (a : Slot) (f : Bool → K[X]) :
    read a f = (f a.2).coeff a.1 := rfl

def quad : K[X] := (X+1)*X

@[simp] lemma atPair_quad (b : Bool) : atPair (quad : K[X]) b = quad := by
  cases b <;> simp [quad,atPair_X]
  ring

lemma quad_tight (hv : IsNonarchimedean v) : Tight v quad :=
  (Tight.var.add .one hv).mul .var hv

lemma quad_monic : Monic (quad : K[X]) := (monic_X_add_C 1).mul monic_X


@[simp] lemma quad_deg : (quad : K[X]).natDegree = 2 := by
  have h : Monic (X+1 : K[X]) := monic_X_add_C 1
  have e : (X+1 : K[X]).natDegree = 1 := natDegree_X_add_C 1
  rw [quad,h.natDegree_mul monic_X,e,natDegree_X]

lemma coeff_mul_quad_pow (p : K[X]) (n e : ℕ) (h : e ≤ n) :
    (p * quad^n).coeff e = if e = n then p.coeff 0 else 0 := by
  rw [quad,mul_pow,← mul_assoc,coeff_mul_X_pow']
  rcases h.eq_or_lt with rfl | h
  · have c : ((X + 1 : K[X]) ^ e).coeff 0 = 1 := by
      change constantCoeff ((X + 1 : K[X]) ^ e) = _
      rw [map_pow]
      simp
    simp [c]
  · simp [h.not_ge,h.ne]

def color (b : Bool) : K[X] := if b then -X else X+1

def encode (a : Slot) : K[X] := color a.2 * quad^a.1

lemma encode_tight (hv : IsNonarchimedean v) (a) : Tight v (encode a) := by
  refine Tight.mul ?_ ((quad_tight hv).pow hv _) hv
  rw [color]
  split
  · exact Tight.var.neg
  · exact Tight.var.add .one hv


lemma encode_degree (a) : (encode a : K[X]).natDegree ≤ 2*a.1 + 1 := by
  have d : (color a.2 : K[X]).natDegree = 1 := by
    rw [color]
    split
    · simp
    · exact natDegree_X_add_C 1
  rw [encode]
  exact (natDegree_mul_le).trans (by rw [d,natDegree_pow,quad_deg]; omega)

lemma color_value (b c : Bool) :
    (atPair (color b : K[X]) c).coeff 0 = if b = c then 1 else 0 := by
  cases b <;> cases c <;> simp [color,atPair_X]

lemma prod_encode {ι : Type} [Fintype ι] (a : ι → Slot) (r : Slot)
    (h : r.1 ≤ ∑ i, (a i).1) :
    read r (atPair (∏ i, encode (a i))) =
      (if r.1 = ∑ i, (a i).1 then ∏ i, (if (a i).2 = r.2 then 1 else 0) else (0:K)) := by
  simp only [encode,read_apply,map_prod,map_mul,map_pow,
    Finset.prod_apply, Pi.mul_apply,Pi.pow_apply,atPair_quad]

  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, coeff_mul_quad_pow _ _ _ h,
    coeff_zero_prod]
  simp only [color_value]

def radix (n : ℕ) : K[X] := X^(n % 2) * quad^(n/2)

lemma radix_monic (n) : Monic (radix n : K[X]) :=
  (monic_X_pow _).mul (quad_monic.pow _)

lemma radix_degree (n) : (radix n : K[X]).natDegree = n := by
  rw [radix,(monic_X_pow _).natDegree_mul (quad_monic.pow _),natDegree_X_pow,
    natDegree_pow,quad_deg]
  omega

lemma radix_tight (hv : IsNonarchimedean v) (n) : Tight v (radix n) :=
  (Tight.var.pow hv _).mul ((quad_tight hv).pow hv _) hv

lemma pair_radix_tight (hv : IsNonarchimedean v) (n b) :
    Tight v (atPair (radix n) b) := by
  simp only [radix,map_mul,map_pow,Pi.mul_apply,Pi.pow_apply,atPair_quad]
  exact ((atPair_X_tight hv _).pow hv _).mul ((quad_tight hv).pow hv _) hv


lemma read_radix (r : Slot) (n) (h : r.1 < n/2) :
    read r (atPair (radix n : K[X])) = 0 := by
  rw [read_apply,radix,map_mul,map_pow _ quad,Pi.mul_apply,Pi.pow_apply,atPair_quad,
    coeff_mul_quad_pow _ _ _ h.le,ite_eq_right h.ne]

def spot (i : ℕ) : Slot := (i/2,decide (i % 2 = 1))

private def sign (i : ℕ) : K := if i % 2=1 then -1 else 1

private lemma pivotal {i n : ℕ} (h : i ≤ n) :
    sign i * read (spot i) (atPair (radix n : K[X])) = if i=n then 1 else 0 := by
  rw [read_apply,radix,map_mul,map_pow,map_pow,Pi.mul_apply,Pi.pow_apply,
    Pi.pow_apply,atPair_quad,coeff_mul_quad_pow _ _ (spot i).1 (Nat.div_le_div_right h)]
  simp only [atPair_X,sign,spot]
  rcases h.eq_or_lt with rfl | h
  · rcases (show i % 2=1 ∨ i % 2=0 by omega) with h|h <;> simp [h]
  · rw [ite_eq_right h.ne]
    by_cases e : i/2 = n/2
    · simp [e,show i % 2=0 by omega,show n % 2=1 by omega]
    · simp [e]


def reconstruct (d : ℕ) (w : ℕ → K) : (Bool → K[X]) →ₗ[K] K :=
  ∑ i ∈ Finset.range (d+1), w i • read (spot i)

private theorem fit (hv : IsNonarchimedean v) (d : ℕ) (lo) (hl : lo ≤ d+1) :
    ∃ w : ℕ → K, (∀ i, v (w i) ≤ 1) ∧
      ∀ n, lo ≤ n → n ≤ d →
        reconstruct d w (atPair (radix n)) = (radix n).coeff d := by
  induction hl using Nat.decreasingInduction with
  | self => exact ⟨fun _ => 0,by simp,by intros; omega⟩
  | of_succ lo hlo ih =>
    obtain ⟨w,hw,e⟩ := ih
    let b := (radix lo).coeff d - reconstruct d w (atPair (radix lo))
    have hb : v b ≤ 1 := by
      unfold b
      rw [sub_eq_add_neg]
      refine (hv ..).trans (max_le (radix_tight hv _ _) ?_)
      simp only [AbsoluteValue.map_neg,reconstruct,LinearMap.sum_apply,LinearMap.smul_apply,
        smul_eq_mul]
      exact small_sum hv _ _ (fun i _ => by
        rw [map_mul]
        exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (hw _) (v.nonneg _) (pair_radix_tight hv _ _ _))

    refine ⟨fun i => w i + if i=lo then b * sign lo else 0, fun i => ?_, ?_⟩
    · refine (hv ..).trans (max_le (hw _) ?_)
      split
      · rw [sign]; split <;> simpa
      · simp
    · intro n hn hd
      rw [reconstruct]
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_range,hlo, ite_true,LinearMap.add_apply,
        LinearMap.smul_apply,smul_eq_mul]
      change reconstruct d w _ + _ = _
      rw [mul_assoc,pivotal hn]
      rcases hn.eq_or_lt with eq | hn
      · subst n; simp [b]
      · simp [e n hn hd,hn.ne]


theorem reconstruction (hv : IsNonarchimedean v) (d : ℕ) :
    ∃ w : ℕ → K, (∀ i, v (w i) ≤ 1) ∧
      ∀ p : K[X], p.natDegree ≤ d → reconstruct d w (atPair p) = p.coeff d := by
  obtain ⟨w,hw,e⟩ := fit hv d 0 (by omega)
  suffices hall : ∀ n, n ≤ d+1 → ∀ p : K[X],
      (∀ i, n ≤ i → p.coeff i = 0) →
      reconstruct d w (atPair p) = p.coeff d by
    exact ⟨w,hw,fun p hp => hall _ le_rfl p (fun _ hi =>
      coeff_eq_zero_of_natDegree_lt (by omega))⟩
  intro n hn
  induction n with
  | zero =>
    intro p hp
    rw [show p = 0 by ext; simp [hp]]
    simp
  | succ n ih =>
    intro p hp
    have hz := ih (by omega) (p - p.coeff n • radix n) (fun i hi => by
      rw [coeff_sub, smul_eq_C_mul, coeff_C_mul]
      rcases hi.eq_or_lt with rfl | hi
      · have hd : (radix n : K[X]).coeff n = 1 := by
          simpa only [radix_degree] using (radix_monic (K:=K) n).coeff_natDegree
        rw [hd,mul_one,sub_self]
      · rw [hp i hi,coeff_eq_zero_of_natDegree_lt (p:=radix n) (by rwa [radix_degree]),
          mul_zero,sub_self])
    rw [map_sub,map_smul,map_sub,map_smul,coeff_sub,smul_eq_C_mul,coeff_C_mul,
      e n (Nat.zero_le _) (by omega)] at hz
    simpa [smul_eq_mul] using sub_left_inj.mp hz


def pulse (a : Slot) : Bool → K[X] := fun b => if a.2 = b then X ^ a.1 else 0

lemma prod_pulse {ι : Type} [Fintype ι] (a : ι → Slot) (r : Slot) :
    read r (∏ i, pulse (a i)) =
      (if r.1 = ∑ i, (a i).1 then ∏ i, (if (a i).2 = r.2 then 1 else 0) else (0:K)) := by
  rw [read_apply, Finset.prod_apply]
  by_cases e : ∀ i, (a i).2 = r.2
  · simp [pulse,e,Finset.prod_pow_eq_pow_sum,coeff_X_pow]
  push Not at e
  obtain ⟨i,hi⟩ := e
  have hz : pulse (a i) r.2 = (0:K[X]) := by simp [pulse,hi]
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hz,coeff_zero,
    Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
  simp

theorem decompose (f : Bool → K[X]) :
    ∃ s : Finset Slot, f = ∑ a ∈ s, read a f • pulse a := by
  obtain ⟨n,hn⟩ := (Set.finite_range fun b => (f b).natDegree).bddAbove
  refine ⟨(Finset.range (n+1)) ×ˢ Finset.univ, ?_⟩
  funext b
  rw [Finset.sum_apply,Finset.sum_product]
  simp [Pi.smul_apply,pulse,read_apply]

  simpa only [smul_eq_C_mul] using
    (f b).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (hn ⟨b,rfl⟩))

lemma prod_radix_degree {ι : Type} [Fintype ι] (n : ι → ℕ) :
    (∏ i, radix (n i) : K[X]).natDegree = ∑ i, n i := by
  rw [natDegree_prod _ _ (fun _ _ => (radix_monic _).ne_zero)]
  simp [radix_degree]

lemma prod_radix_coeff {ι : Type} [Fintype ι] (n : ι → ℕ) {d} (h : ∑ i, n i ≤ d) :
    (∏ i, radix (n i) : K[X]).coeff d = if d = ∑ i, n i then 1 else 0 := by
  rw [← prod_radix_degree (K:=K)] at h ⊢
  rcases h.eq_or_lt with rfl | h
  · rw [ite_eq_left rfl]
    exact (monic_prod_of_monic _ _ (fun _ _ => radix_monic _)).coeff_natDegree
  · rw [ite_eq_right h.ne',coeff_eq_zero_of_natDegree_lt h]


end Jet

-- === RankCircuits/Bose/JetMove.lean ===





open Device hiding X

variable {S K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

namespace Device

lemma bill_atom_le {A I J Y : Type} [AddCommMonoid A] [Module K A]
    {r : I → A →ₗ[K] K} {t : J → A →ₗ[K] K} {w : I → ℝ} {u : J → ℝ}
    {s : S} (D : Device S A)
    (f : I → Y → J) (g : I → Y → K)
    (he : ∀ i a, ∃ F : Finset Y, r i a = ∑ y ∈ F, t (f i y) a * g i y ∧
       ∀ y ∉ F, t (f i y) a * g i y = 0)
    (hw : ∀ i y, g i y ≠ 0 → w i + Real.log (v (g i y)) ≤ u (f i y)) :
    bill P (atom s w r) D ≤ bill P (atom s u t) D := by

  unfold bill price
  choose F he hz using he
  have hs i a : Function.support (fun y => t (f i y) a * g i y) ⊆ ↑(F i a) :=
    fun y h => by_contra fun h' => h (hz i a y h')
  refine (ScoreSector.sector_le_of_pull_contract_finsum P)
    ((Set.finite_singleton _).subset (Layout.supp_atom s Y))
    (fun z => (f z.1.1 z.2,z.1.2)) (fun z => g z.1.1 z.2)
    (read (atom s u t) D).isScore ?_ (Layout.At.pure (s:=s) ?_) ?_ ?_ ?_
  · exact fun _ _ _ h => ⟨fun e => congrArg₂ f (h.1.1 e) (h.2 e), h.1.2⟩
  · exact fun _ _ h => congrArg₂ g (h.1.1 rfl) (h.2 rfl)
  · exact fun z => (F z.1 (D.val z.2)).finite_toSet.subset (hs z.1 (D.val z.2))
  · exact fun z => (he z.1 (D.val z.2)).trans
      (finsum_eq_sum_of_support_subset _ (hs z.1 (D.val z.2))).symm
  · intro i _ h
    change w _ + D.w _ + _ ≤ u _ + _
    rw [add_right_comm]
    exact add_le_add (hw _ _ h) le_rfl

end Device

namespace Jet

abbrev fine (s : S) (b : ℝ) {A : Type} (f : ℕ → A) :=
  atom s (fun n : ℕ => b*n) f

abbrev coarse (s : S) (b : ℝ) {A : Type} (f : Slot → A) :=
  atom s (fun a => 2*b*a.1) f

lemma encode_le (s : S) {b : ℝ} (hb : b ≤ 0) :
    Le P (coarse s b encode) ((fine s b (fun n => (X:K[X])^n)).bonus (-b)) := by
  refine here_le_sum (here_atom ..) ((here_atom ..).bonus _)
    (fun _ n => n) (fun a n => (encode a).coeff n)
    (fun a => Finset.range (2*a.1+2)) ?_ ?_
  · intro a
    change encode a = ∑ n ∈ Finset.range _, _ • (X:K[X])^n
    simp only [smul_eq_C_mul]
    exact as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (encode_degree _))
  · intro a n hn hv
    have hl := Real.log_nonpos (v.nonneg _) (encode_tight P.ultra a n)
    have hn' : (n:ℝ) ≤ 2*a.1+1 := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    change 2*b*a.1 + _ ≤ b*n + _
    linarith [mul_le_mul_of_nonpos_left hn' hb]


lemma radix_le (s : S) {b : ℝ} (hb : 0 ≤ b) :
    Le P (fine s b (fun n => atPair (radix n))) ((coarse s b (pulse (K:=K))).bonus b) := by
  choose F hF using fun n => decompose (atPair (radix n : K[X]))
  refine here_le_sum (here_atom ..) ((here_atom ..).bonus _)
    (fun _ r => r) (fun n r => read r (atPair (radix n))) F hF ?_
  intro n a _ hv
  change ℕ at n
  change Slot at a
  have hl : Real.log (v (read a (atPair (radix n)))) ≤ 0 :=
    Real.log_nonpos (v.nonneg _) (pair_radix_tight P.ultra n _ _)
  have ha : ¬ a.1 < n/2 := fun h => hv (read_radix a n h)
  have hn : (n:ℝ) ≤ 2*a.1+1 := by exact_mod_cast (show n ≤ 2*a.1+1 by omega)
  change b*n + _ ≤ 2*b*a.1 + b
  linarith [mul_le_mul_of_nonneg_left hn hb]


lemma bill_pair_le (s : S) (D : Device S K[X]) :
    bill P (coarse s 0 (fun r => (read r).comp atPair.toLinearMap)) D ≤
      bill P (fine s 0 (lcoeff K)) D := by
  apply Device.bill_atom_le P D (fun _ n => n) (fun r n => read r (atPair (X ^ n)))
  · intro r p
    let F := Finset.range (p.natDegree+1)
    refine ⟨F, ?_, fun n hn => ?_⟩
    · have e : p = ∑ n ∈ F, p.coeff n • X^n := by
        simp only [smul_eq_C_mul]
        exact p.as_sum_range_C_mul_X_pow
      conv_lhs => rw [e]
      simp only [map_sum,map_smul,smul_eq_mul]
      rfl
    · have := coeff_eq_zero_of_natDegree_lt (show p.natDegree < n from
        Nat.le_of_not_gt (mt Finset.mem_range.mpr hn))
      simp [this]
  · intro r n _
    have hl : v (read r (atPair (X^n))) ≤ 1 := by
      rw [read_apply,map_pow,Pi.pow_apply]
      exact (atPair_X_tight P.ultra _).pow P.ultra _ _
    simpa using Real.log_nonpos (v.nonneg _) hl


theorem bill_radix (s : S) {b : ℝ} (hb : b ≤ 0) :
    ∃ r : ℕ → ((Bool → K[X]) →ₗ[K] K),
      (∀ n p, p.natDegree ≤ n → r n (atPair p) = p.coeff n) ∧
      ∀ D, bill P (fine s b r) D ≤ bill P (coarse s b read) D := by
  choose w hw he using reconstruction P.ultra
  refine ⟨_,he,fun D => ?_⟩
  apply Device.bill_atom_le P D (fun _ => spot)
    (fun n i => if i ≤ n then w n i else 0)
  · intro n f
    refine ⟨Finset.range (n+1), ?_, fun i hi => ?_⟩
    · rw [reconstruct,LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i hi => by
        rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
          LinearMap.smul_apply,smul_eq_mul,mul_comm]
    · rw [ite_eq_right (by simpa [Nat.lt_succ_iff] using hi),mul_zero]
  · intro n i
    split
    case isFalse => simp
    rename_i hi
    intro _
    have hl := Real.log_nonpos (v.nonneg _) (hw n i)
    have hai : (2:ℝ) * (spot i).1 ≤ n := by
      dsimp [spot]
      exact_mod_cast (show 2*(i/2) ≤ n by omega)
    linarith [mul_le_mul_of_nonpos_left hai hb]


end Jet

end Conjectures.Bsd.SgCapacityScreenV1.Bose
