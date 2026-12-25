import Conjectures.Bsd.ShaAvMxP281M1PathAdm.U09MxPathA
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Data.Finite.Sum
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.Data.Matrix.Basic

open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV Conjectures.Bsd.ShaAvCoarseShiftLaw
open Conjectures.Bsd.ShaAvCoarseShiftLaw.PVX Conjectures.Bsd.ShaAvCoarseShiftLaw.AVX

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/Tracks.lean -/
/-!
# Propagation of formal coefficients

We need support information for operators on formal series -- ordinary
comparison uses triangularity in every variable, while Fekete comparison
uses triangularity in a two-component weight. We express such information
as tracking a given relation: every nonzero output coefficient has some
related nonzero input coefficient.
-/

section

open Finsupp MvPowerSeries

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Path

variable {σ R : Type*} [CommRing R]

/-- Linear endomorphisms of series. -/
abbrev Op (σ R : Type*) [CommRing R] := Module.End R (MvPowerSeries σ R)

/-- Nonzero coefficients propagate only according to the relation. -/
def Tracks (r : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop) (T : Op σ R) : Prop :=
  ∀ f d, coeff d (T f) ≠ 0 → ∃ e, coeff e f ≠ 0 ∧ r e d

namespace Tracks

variable {r : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop} {T U : Op σ R}

lemma monomial (h : Tracks r T) {d e : σ →₀ ℕ}
    (hne : coeff d (T (monomial e 1)) ≠ 0) : r e d := by
  obtain ⟨e', hm, hr⟩ := h _ _ hne
  rwa [eq_of_coeff_monomial_ne_zero hm] at hr

lemma comp (tr : ∀ ⦃a b c⦄, r a b → r b c → r a c) (h : Tracks r T) (k : Tracks r U) :
    Tracks r (T.comp U) := by
  intro f d hne
  obtain ⟨e, he, hed⟩ := h _ _ hne
  obtain ⟨c, hc, hce⟩ := k _ _ he
  exact ⟨c, hc, tr hce hed⟩

private lemma split_mul {f g : MvPowerSeries σ R} {d : σ →₀ ℕ}
    (hne : coeff d (f * g) ≠ 0) :
    ∃ a b, a + b = d ∧ coeff a f ≠ 0 ∧ coeff b g ≠ 0 := by
  classical
  rw [coeff_mul] at hne
  obtain ⟨⟨a,b⟩, hh, hab⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨a, b, Finset.HasAntidiagonal.mem_antidiagonal.mp hh,
    left_ne_zero_of_mul hab, right_ne_zero_of_mul hab⟩

lemma mulLeft (u : MvPowerSeries σ R) : Tracks (· ≤ ·) (LinearMap.mulLeft R u) := by
  intro f d h
  obtain ⟨a, b, rfl, _, hb⟩ := split_mul h
  exact ⟨b, hb, le_add_self⟩

lemma subst {a : σ → MvPowerSeries σ R} (ha : HasSubst a)
    (h0 : r 0 0)
    (hadd : ∀ {e e' d d'}, r e d → r e' d' → r (e+e') (d+d'))
    (hat : ∀ i d, coeff d (a i) ≠ 0 → r (single i 1) d) :
    Tracks r (substAlgHom ha).toLinearMap := by
  classical
  intro f d hd
  rw [AlgHom.toLinearMap_apply, substAlgHom_apply, coeff_subst ha] at hd
  contrapose! hd
  apply finsum_eq_zero_of_forall_eq_zero
  intro e
  by_contra h
  apply hd e (left_ne_zero_of_mul h)
  have he := right_ne_zero_of_mul h
  clear f hd h
  induction e using (measure degree).wf.induction generalizing d with
  | h e ih =>
    by_cases hz : e = 0
    · subst e
      by_cases hd : d = 0
      · simpa [hd]
      simp [coeff_one, hd] at he
    obtain ⟨i, hi⟩ := e.support_nonempty_iff.mpr hz
    obtain ⟨e', rfl⟩ := exists_add_of_le
      (single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (mem_support_iff.mp hi)))
    simp only [prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..),
      prod_single_index, pow_zero, pow_one] at he
    obtain ⟨d₁,d₂,rfl,h₁,h₂⟩ := split_mul he
    have hlt : degree e' < degree (single i 1 + e') := by simp
    exact hadd (hat _ _ h₁) (ih _ hlt _ h₂)

end Tracks
end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Path
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/Curry.lean -/
/-!
# Probe and packet variables

Iterated multivariate series are naturally series in all variables.
Our convention puts probe variables in the left summand (inner)
and packet variables in the right summand (outer).
-/

section

noncomputable section

namespace MvPowerSeries

open Finsupp

variable {σ τ R : Type*} [CommRing R]

lemma sumElim_inj_local
    {M : Type*} [Zero M] {a a' : σ →₀ M} {b b' : τ →₀ M} :
    a.sumElim b = a'.sumElim b' ↔ a = a' ∧ b = b' := by
  change sumFinsuppEquivProdFinsupp.symm (a, b) =
    sumFinsuppEquivProdFinsupp.symm (a',  b') ↔ _
  rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]

private def unpair (f : MvPowerSeries (σ ⊕ τ) R) :
    MvPowerSeries τ (MvPowerSeries σ R) :=
  fun b a => coeff (a.sumElim b) f

private lemma coeff_unpair (a : σ →₀ ℕ) (b : τ →₀ ℕ) (f : MvPowerSeries (σ ⊕ τ) R) :
    coeff a (coeff b (unpair f)) = coeff (a.sumElim b) f := rfl

private lemma unpair_C (r : R) :
    unpair (σ := σ) (τ := τ) (C r) = C (C r) := by
  classical
  ext b a
  rw [coeff_unpair, coeff_C, coeff_C]
  have h : a.sumElim b = 0 ↔ a = 0 ∧ b = 0 := by
    rw [← sumElim_zero_zero, sumElim_inj_local]
  by_cases hb : b = 0
  · subst b
    simp [h, coeff_C]
  simp [h, hb, coeff_zero]

private lemma unpair_mul (f g : MvPowerSeries (σ ⊕ τ) R) :
    unpair (f * g) = unpair f * unpair g := by
  classical
  ext b a
  rw [coeff_unpair, coeff_mul, coeff_mul, map_sum]
  rw [← image_sumElim_product_antidiagonal, Finset.sum_image, Finset.sum_product]
  · rw [Finset.sum_comm]
    simp only [coeff_mul, coeff_unpair]
  rintro ⟨⟨x, y⟩,z, w⟩ _ ⟨⟨x', y'⟩, z', w'⟩ _ h
  simp only [Prod.mk.injEq, sumElim_inj_local] at h ⊢
  exact ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩

/-- Group variables as an iterated power series. -/
def curry (σ τ R : Type*) [CommRing R] :
    MvPowerSeries (σ ⊕ τ) R ≃ₐ[R] MvPowerSeries τ (MvPowerSeries σ R) where
  toFun := unpair
  invFun f d :=
    let ab := sumFinsuppEquivProdFinsupp d
    coeff ab.1 (coeff ab.2 f)
  left_inv f := by
    ext d
    change coeff _ (coeff _ (unpair f)) = _
    rw [coeff_unpair]
    congr 2
    exact sumFinsuppEquivProdFinsupp.symm_apply_apply d
  right_inv f := by
    ext b a
    exact (coeff_unpair a b _).trans (by
      change coeff (sumFinsuppEquivProdFinsupp (a.sumElim b)).1 (coeff (sumFinsuppEquivProdFinsupp (a.sumElim b)).2 f) = coeff a (coeff b f)
      rw [show a.sumElim b = sumFinsuppEquivProdFinsupp.symm (a, b) from rfl,
        Equiv.apply_symm_apply])
  map_mul' := unpair_mul
  map_add' _ _ := by ext; simp only [map_add, coeff_unpair]
  commutes' r := by simp [algebraMap_apply, unpair_C]

lemma coeff_coeff_curry (a : σ →₀ ℕ) (b : τ →₀ ℕ) (f : MvPowerSeries (σ ⊕ τ) R) :
    coeff a (coeff b (curry σ τ R f)) = coeff (a.sumElim b) f := coeff_unpair a b f

lemma coeff_curry_symm (a : σ →₀ ℕ) (b : τ →₀ ℕ)
    (f : MvPowerSeries τ (MvPowerSeries σ R)) :
    coeff (a.sumElim b) ((curry σ τ R).symm f) = coeff a (coeff b f) := by
  rw [← coeff_coeff_curry, AlgEquiv.apply_symm_apply]

@[simp] lemma curry_C (r : R) :
    curry σ τ R (C r) = C (C r) := unpair_C r

lemma curry_monomial (a : σ →₀ ℕ) (b : τ →₀ ℕ) (r : R) :
    curry σ τ R (monomial (a.sumElim b) r) = monomial b (monomial a r) := by
  classical
  ext y x
  rw [coeff_coeff_curry, coeff_monomial, coeff_monomial]
  simp only [sumElim_inj_local]
  by_cases hy : y = b
  · subst y; simp [coeff_monomial]
  simp [hy, coeff_zero]

@[simp] lemma curry_X_inl (i : σ) :
    curry σ τ R (X (.inl i)) = C (X i) := by
  simpa [X] using curry_monomial (single i 1) (0 : τ →₀ ℕ) (1 : R)

@[simp] lemma curry_X_inr (j : τ) :
    curry σ τ R (X (.inr j)) = X j := by
  simpa [X] using curry_monomial (0 : σ →₀ ℕ) (single j 1) (1 : R)

lemma exists_sum_X [Fintype σ] (f : MvPowerSeries σ R) :
    ∃ g : σ → MvPowerSeries σ R, f = C (constantCoeff f) + ∑ i, X i * g i := by
  classical
  let pick (d : σ →₀ ℕ) :=
    if h : d.support.Nonempty then some h.choose else none
  let g (i : σ) : MvPowerSeries σ R :=
    fun d => if pick (d + single i 1) = some i then coeff (d + single i 1) f else 0
  refine ⟨g, ?_⟩
  ext d
  by_cases hd : d = 0
  · subst d
    simp
  rw [map_add, coeff_C, if_neg hd, zero_add, map_sum]
  have h := d.support_nonempty_iff.mpr hd
  let i := h.choose
  have hi : single i 1 ≤ d :=
    single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (mem_support_iff.mp h.choose_spec))
  have hp : pick d = some i := dif_pos h
  rw [Finset.sum_eq_single i]
  · rw [X, coeff_monomial_mul, if_pos hi, one_mul]
    change coeff d f = if pick (d - single i 1 + single i 1) = some i then coeff (d - single i 1 + single i 1) f else 0
    rw [tsub_add_cancel_of_le hi, if_pos hp]
  · intro j _ hji
    rw [X, coeff_monomial_mul, one_mul]
    split
    · rename_i hj
      change (if pick (d - single j 1 + single j 1) = some j then coeff (d - single j 1 + single j 1) f else 0) = 0
      rw [tsub_add_cancel_of_le hj, if_neg (by rw [hp]; exact fun e => hji (Option.some.inj e).symm)]
    · rfl
  · simp

variable {S υ : Type*} [CommRing S]

/-- Formal ring homomorphisms preserving the origin are determined
on constants and variables, without extra continuity assumptions. -/
lemma ext_ringHom_of_cc [Finite σ]
    (F G : MvPowerSeries σ R →+* MvPowerSeries τ S)
    (hc : ∀ r, F (C r) = G (C r)) (hx : ∀ i, F (X i) = G (X i))
    (hp : ∀ i, constantCoeff (G (X i)) = 0) : F = G := by
  classical
  letI := Fintype.ofFinite σ
  apply RingHom.ext
  intro f
  ext d
  induction d using (measure degree).wf.induction generalizing f with
  | h d ih =>
    obtain ⟨g, hg⟩ := exists_sum_X f
    rw [hg]
    simp only [map_add, map_sum, map_mul, hc, hx, add_right_inj]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ hab
    by_cases ha : degree a = 0
    · simp [(degree_eq_zero_iff a).mp ha, hp]
    have hlt : degree b < degree d := by
      rw [← show a + b = d from Finset.HasAntidiagonal.mem_antidiagonal.mp hab, map_add]
      omega
    dsimp
    rw [ih _ hlt]

lemma ext_curry_ringHom_of_cc [Finite σ]
    (F G : MvPowerSeries σ R →+* MvPowerSeries υ (MvPowerSeries τ S))
    (hc : ∀ r, F (C r) = G (C r)) (hx : ∀ i, F (X i) = G (X i))
    (hp : ∀ i, constantCoeff (constantCoeff (G (X i))) = 0) : F = G := by
  let q := (curry τ υ S).symm.toAlgHom.toRingHom
  have h : q.comp F = q.comp G := by
    refine ext_ringHom_of_cc _ _ (by simp [hc]) (by simp [hx]) ?_
    intro i
    have hh := coeff_curry_symm 0 0 (G (X i))
    simpa only [sumElim_zero_zero, coeff_zero_eq_constantCoeff_apply, hp] using! hh
  exact RingHom.ext fun f =>
    (curry τ υ S).symm.injective (DFunLike.congr_fun h f)

@[simp] lemma curry_rename_inl [Finite σ] (f : MvPowerSeries σ R) :
    curry σ τ R (rename Sum.inl f) = C f := by
  have h : (curry σ τ R).toAlgHom.toRingHom.comp
      (rename Sum.inl).toRingHom = C := by
    apply ext_curry_ringHom_of_cc <;> simp
  exact DFunLike.congr_fun h f

@[simp] lemma curry_rename_inr [Finite τ] (f : MvPowerSeries τ R) :
    curry σ τ R (rename Sum.inr f) = map C f := by
  have h : (curry σ τ R).toAlgHom.toRingHom.comp
      (rename Sum.inr).toRingHom = map C := by
    apply ext_curry_ringHom_of_cc <;> simp
  exact DFunLike.congr_fun h f

/-- Extend a change of probe variables, leaving packet variables fixed. -/
def extendInl [Finite υ] (τ : Type*) (a : σ → MvPowerSeries υ R) :
    σ ⊕ τ → MvPowerSeries (υ ⊕ τ) R :=
  Sum.elim (fun i => rename Sum.inl (a i)) (fun j => X (.inr j))

lemma cc_extendInl [Finite υ] {a : σ → MvPowerSeries υ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (i : σ ⊕ τ) :
    constantCoeff (extendInl τ a i) = 0 := by
  cases i <;> simp [extendInl, ha]

lemma curry_subst_extendInl [Finite σ] [Finite υ] [Finite τ]
    {a : σ → MvPowerSeries υ R} (ha : ∀ i, constantCoeff (a i) = 0)
    (f : MvPowerSeries (σ ⊕ τ) R) :
    curry υ τ R (subst (extendInl τ a) f) =
      map (substAlgHom (hasSubst_of_constantCoeff_zero ha)).toRingHom (curry σ τ R f) := by
  have hs := hasSubst_of_constantCoeff_zero ha
  have ht := hasSubst_of_constantCoeff_zero (cc_extendInl (τ := τ) ha)
  have h : (curry υ τ R).toAlgHom.toRingHom.comp (substAlgHom ht).toRingHom =
      (map (substAlgHom hs).toRingHom).comp (curry σ τ R).toAlgHom.toRingHom := by
    apply ext_curry_ringHom_of_cc
    · simp
    · rintro (_ | _) <;> simp [subst_X hs, subst_X ht] <;> simp [extendInl]
    · rintro (_ | _) <;> simp [subst_X hs, ha]
  rw [← substAlgHom_apply ht]
  exact DFunLike.congr_fun h f

lemma subst_zero_inl [Finite σ] [Finite τ] (f : MvPowerSeries (σ ⊕ τ) R) :
    subst (Sum.elim (fun _ => 0) X) f =
      map constantCoeff (curry σ τ R f) := by
  have hs : HasSubst (Sum.elim (fun _ : σ => 0) (X : τ → MvPowerSeries τ R)) :=
    hasSubst_of_constantCoeff_zero (by rintro (_ | _) <;> simp)
  have h : (substAlgHom hs).toRingHom =
      (map constantCoeff).comp (curry σ τ R).toAlgHom.toRingHom := by
    apply ext_ringHom_of_cc
    · simp
    · rintro (_ | _) <;> simp [subst_X hs]
    · rintro (_ | _) <;> simp
  rw [← substAlgHom_apply hs]
  exact DFunLike.congr_fun h f

lemma coeff_subst_zero_inl [Finite σ] [Finite τ] (f : MvPowerSeries (σ ⊕ τ) R)
    (b : τ →₀ ℕ) :
    coeff b (subst (Sum.elim (fun _ => 0) X) f : MvPowerSeries τ R) =
      coeff (sumElim 0 b) f := by
  rw [subst_zero_inl, coeff_map, ← coeff_coeff_curry,
    coeff_zero_eq_constantCoeff_apply]

end MvPowerSeries
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/Key.lean -/
/-!
# Joint probe and packet truncation
-/

section

noncomputable section

open Finsupp

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Path

variable {σ G : Type*} {w : σ → ℕ} {N k : ℕ}

/-- Row index for ordinary comparison matrices. -/
abbrev Row (G : Type*) (w : σ → ℕ) (N k : ℕ) :=
  (G × Taylor.idx w N) × Fin k

/-- Formal coefficient read at this row. -/
def key (x : Row G w N k) : Unit ⊕ σ →₀ ℕ :=
  (single () x.2.rev.val).sumElim x.1.2.val

/-- Packet part. -/
def packet (d : Unit ⊕ σ →₀ ℕ) : σ →₀ ℕ :=
  (sumFinsuppEquivProdFinsupp d).2

structure Visible (w : σ → ℕ) (N k : ℕ) (d : Unit ⊕ σ →₀ ℕ) : Prop where
  weight : (packet d).weight w ≤ N
  probe : d (.inl ()) < k

@[simp] lemma packet_apply (d : Unit ⊕ σ →₀ ℕ) (i : σ) :
    packet d i = d (.inr i) := rfl

@[simp] lemma key_inl (x : Row G w N k) :
    key x (.inl ()) = x.2.rev.val := by simp [key]

@[simp] lemma key_packet (x : Row G w N k) :
    packet (key x) = x.1.2.val := by ext; simp [key]

@[simp] lemma key_inr (x : Row G w N k) (i : σ) :
    key x (.inr i) = x.1.2.val i := by simp [key]


lemma key_ext {x y : Row G w N k} (hg : x.1.1 = y.1.1) (hd : key x = key y) : x = y := by
  have h₁ : (Fin.rev x.2).val = (Fin.rev y.2).val := by
    have := congrArg (fun f : (Unit ⊕ σ) →₀ ℕ => f (.inl ())) hd
    simpa [key] using this
  have h₂ : x.1.2.val = y.1.2.val := by
    ext i
    have := congrArg (fun f : (Unit ⊕ σ) →₀ ℕ => f (.inr i)) hd
    simpa [key] using this
  exact Prod.ext (Prod.ext hg (Taylor.idx.val_injective h₂))
    (Fin.rev_inj.mp (Fin.ext h₁))

lemma degree_key_le (hw : ∀ i, 0 < w i) (x : Row G w N k) :
    degree (key x) ≤ k + N := by
  rw [key, sumElim_eq_add, map_add, degree_mapDomain, degree_mapDomain, degree_single]
  exact Nat.add_le_add x.2.rev.isLt.le ((Taylor.degree_le_weight hw _).trans x.1.2.property)

lemma visible_key (x : Row G w N k) : Visible w N k (key x) := by
  constructor
  · simp
  rw [key_inl]
  exact Fin.isLt _

variable {d e : Unit ⊕ σ →₀ ℕ}

lemma Visible.mono (hd : Visible w N k d) (h : e ≤ d) : Visible w N k e := by
  refine ⟨le_trans ?_ hd.1, lt_of_le_of_lt (h _) hd.2⟩
  have hp : packet e ≤ packet d := fun i => h (.inr i)
  obtain ⟨a, ha⟩ := exists_add_of_le hp
  rw [ha, map_add]
  exact Nat.le_add_right ..

lemma Visible.exists_key (hd : Visible w N k d) (g : G) :
    ∃ x : Row G w N k, x.1.1 = g ∧ key x = d := by
  exact ⟨((g, ⟨_, hd.1⟩), Fin.rev ⟨_, hd.2⟩), rfl, by
    ext (_ | _)
    · rw [key_inl, Fin.rev_rev]
    · rw [key_inr, packet_apply]⟩

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Path
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/Block.lean -/
/-!
# Block operators on jets

Here jet row labels carry a site, packet multi-index and (reversed)
probe degree. Given one operator per site, restrict it to the row labels.
The restricted matrix describes the action up to overflow from dropped
monomials. If operators are triangular for the componentwise order,
there is no error even in compositions.
-/

section
noncomputable section

open Classical MvPowerSeries

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Path

variable {σ G R : Type*} [CommRing R] (w : σ → ℕ) (N k : ℕ)
variable (T U : G → Op (Unit ⊕ σ) R)

def block : Matrix (Row G w N k) (Row G w N k) R :=
  Matrix.of fun x y => if x.1.1 = y.1.1
    then coeff (key x) (T x.1.1 (monomial (key y) 1)) else 0

variable {w N k}

lemma block_apply [DecidableEq G] (x y : Row G w N k) :
    block w N k T x y = if x.1.1 = y.1.1
      then coeff (key x) (T x.1.1 (monomial (key y) 1)) else 0 := by
  unfold block
  simp only [Matrix.of_apply]
  split <;> simp_all

variable {r : (Unit ⊕ σ →₀ ℕ) → (Unit ⊕ σ →₀ ℕ) → Prop}

lemma block_support (ht : ∀ g, Tracks r (T g)) {x y : Row G w N k}
    (hne : block w N k T x y ≠ 0) :
    x.1.1 = y.1.1 ∧ r (key y) (key x) := by
  rw [block_apply] at hne
  split at hne
  · exact ⟨‹_›, (ht _).monomial hne⟩
  · contradiction

lemma block_id [DecidableEq (Row G w N k)] :
    block w N k (fun _ : G => LinearMap.id (R := R)) = 1 := by
  ext x y
  rw [block_apply, LinearMap.id_apply, Matrix.one_apply]
  split
  · rename_i hg
    rw [coeff_monomial]
    have := key_ext hg
    split
    · rw [if_pos (this ‹_›)]
    · rw [if_neg]; grind
  · rw [if_neg]; grind

variable [Fintype (Row G w N k)]

variable (w N k) in
private def clip (g : G) (f : MvPowerSeries (Unit ⊕ σ) R) : MvPowerSeries (Unit ⊕ σ) R :=
  ∑ y : Row G w N k,
    if g = y.1.1 then coeff (key y) f • monomial (key y) 1 else 0

private lemma coeff_clip (g : G) (f : MvPowerSeries (Unit ⊕ σ) R) (d : Unit ⊕ σ →₀ ℕ) :
    coeff d (clip w N k g f) = if Visible w N k d then coeff d f else 0 := by
  rw [clip, map_sum]
  split
  · rename_i hv
    obtain ⟨x,rfl,rfl⟩ := hv.exists_key g
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · simp
    intro y _ hy
    split
    · rename_i hg
      rw [map_smul, coeff_monomial_ne (mt (key_ext hg) (Ne.symm hy)), smul_zero]
    · rw [map_zero]
  · rename_i hv
    apply Finset.sum_eq_zero
    intro y _
    have : d ≠ key y := by rintro rfl; exact hv (visible_key y)
    split
    · rw [map_smul, coeff_monomial_ne this, smul_zero]
    · rw [map_zero]

/-- Any discrepancy between true and restricted action comes from
an omitted input coefficient along a tracking edge. -/
lemma block_error (ht : ∀ g, Tracks r (T g)) (x : Row G w N k)
    (v : Row G w N k → R) (f : MvPowerSeries (Unit ⊕ σ) R)
    (hv : ∀ y, x.1.1 = y.1.1 → v y = coeff (key y) f)
    (hne : coeff (key x) (T x.1.1 f) ≠ ∑ y, block w N k T x y * v y) :
    ∃ d, ¬ Visible w N k d ∧ coeff d f ≠ 0 ∧ r d (key x) := by
  have hclip : coeff (key x) (T x.1.1 (clip w N k x.1.1 f)) =
      ∑ y, block w N k T x y * v y := by
    rw [clip, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [block_apply]
    split
    · rw [map_smul, map_smul, smul_eq_mul, hv y ‹_›, mul_comm]
    · simp
  rw [← hclip, ← sub_ne_zero, ← map_sub, ← map_sub] at hne
  obtain ⟨d, hd, hr⟩ := ht _ _ _ hne
  rw [map_sub, coeff_clip] at hd
  split at hd
  · simp at hd
  · exact ⟨d, ‹_›, by simpa using hd, hr⟩

lemma block_exact (ht : ∀ g, Tracks (· ≤ ·) (T g)) (x : Row G w N k)
    (v : Row G w N k → R) (f : MvPowerSeries (Unit ⊕ σ) R)
    (hv : ∀ y, x.1.1 = y.1.1 → v y = coeff (key y) f) :
    ∑ y, block w N k T x y * v y = coeff (key x) (T x.1.1 f) := by
  by_contra h
  obtain ⟨_, hnv, _, hle⟩ := block_error T ht x v f hv (Ne.symm h)
  exact hnv ((visible_key x).mono hle)

lemma block_mul (ht : ∀ g, Tracks (· ≤ ·) (T g)) :
    block w N k T * block w N k U = block w N k (fun g => (T g).comp (U g)) := by
  ext x y
  let f := if x.1.1 = y.1.1 then U x.1.1 (monomial (key y) 1) else 0
  rw [Matrix.mul_apply, block_exact T ht x (fun z => block w N k U z y) f]
  · rw [block_apply]
    unfold f
    split
    · rfl
    · simp
  intro z hz
  rw [block_apply, ← hz]
  unfold f
  split
  · rfl
  · simp

end Conjectures.Bsd.ShaAvCoarseV1.SAV.MX.Path
end
end

/-! ### Verbatim source: OAI/NumberTheory/ShaAV/MX/Path/Inc.lean -/
/-!
# Infinitesimal grid increments
-/

section
noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.Params

variable {X : AV} (p : X.Params) (l : ℕ)

open Classical in
/-- Increment for a packet on the grid of level `l`.
We will show this is the unique lift of the chart through
multiplication by `2^l` at the identity. -/
def inc : X.Arc (Fin X.g) :=
  if h : ∃ z : X.Arc (Fin X.g), z.base = 0 ∧ (2^l : ℕ) • z = p.arc 0
  then h.choose else 0

@[simp] lemma inc_base : (p.inc l).base = 0 := by
  unfold inc
  split
  · rename_i h; exact h.choose_spec.1
  · rfl

lemma nsmul_inc_of_exists
    (h : ∃ z : X.Arc (Fin X.g), z.base = 0 ∧ (2^l : ℕ) • z = p.arc 0) :
    (2^l : ℕ) • p.inc l = p.arc 0 := by
  rw [inc, dif_pos h]
  exact h.choose_spec.2

end Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.Params
end
end
