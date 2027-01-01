import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Max

/-! Constant Gaussian pivots force unipotence.

The proof takes a smallest nonzero grade in each simple factor of a
submodule filtration for the kernel and its diagonal normalizer. It
uses the lower compression on the submodule to pass the pivot test
to the factor. The proof works over arbitrary fields admitting the
required diagonal family. Algebraic closedness only enters the final
matrix specialization to get enough separating powers. -/

namespace PinKernel
noncomputable section
open Module Matrix
variable {n : ℕ} {k : Type} [Field k] {N : Type} [Group N]
abbrev V (k : Type) (n : ℕ) := Fin n → k
abbrev EndV (k : Type) [Field k] (n : ℕ) := Module.End k (V k n)

variable {T : Type} {ρ : N →* EndV k n} {w : Fin n → ℤ} {χ : T → ℤ → k}
variable {A B : Submodule k (V k n)}

def scale (w : Fin n → ℤ) (f : ℤ → k) : EndV k n where
  toFun v i := f (w i) * v i
  map_add' v u := by ext; simp [mul_add]
  map_smul' c v := by ext; simp [mul_left_comm]

def cut (w : Fin n → ℤ) (a : ℤ) : EndV k n :=
  scale w (fun b => if b = a then 1 else 0)

def low (w : Fin n → ℤ) (a : ℤ) : EndV k n :=
  scale w (fun b => if b < a then 1 else 0)

@[simp] lemma cut_apply (w : Fin n → ℤ) (a : ℤ) (v : V k n) (i : Fin n) :
    cut w a v i = if w i = a then v i else 0 := by
  simp [cut,scale,ite_mul]

@[simp] lemma low_apply (w : Fin n → ℤ) (a : ℤ) (v : V k n) (i : Fin n) :
    low w a v i = if w i < a then v i else 0 := by
  simp [low,scale,ite_mul]

@[simp] lemma scale_apply (w : Fin n → ℤ) (f : ℤ → k) (v : V k n) (i : Fin n) :
    scale w f v i = f (w i) * v i := rfl

lemma cut_scale (w : Fin n → ℤ) (a : ℤ) (f : ℤ → k) (v : V k n) :
    cut w a (scale w f v) = f a • cut w a v := by
  ext i
  by_cases h : w i = a <;> simp [h]

lemma cut_cut (w : Fin n → ℤ) (a : ℤ) (v : V k n) :
    cut w a (cut w a v) = cut w a v := by
  ext i
  by_cases h : w i = a <;> simp [h]

lemma cut_ne (w : Fin n → ℤ) {a b : ℤ} (hab : a ≠ b) (v : V k n) :
    cut w a (cut w b v) = 0 := by
  ext i
  by_cases h : w i = a <;> simp [h,hab]

/-- N is normalized by a family of diagonal maps that separates the grades. -/
structure Grading (ρ : N →* EndV k n) (w : Fin n → ℤ) (χ : T → ℤ → k) : Prop where
  sep : ∀ a b : ℤ, a ≠ b → ∃ t, χ t a ≠ χ t b
  norm : ∀ t y, ∃ z : N, ∀ v, ρ y (scale w (χ t) v) = scale w (χ t) (ρ z v)

structure Stable (ρ : N →* EndV k n) (w : Fin n → ℤ) (χ : T → ℤ → k)
    (A : Submodule k (V k n)) : Prop where
  act : ∀ y : N, ∀ v ∈ A, ρ y v ∈ A
  diag : ∀ t : T, ∀ v ∈ A, scale w (χ t) v ∈ A

theorem Stable.cut_mem (h : Stable ρ w χ A) (hg : Grading ρ w χ)
    {v : V k n} (hv : v ∈ A) (a : ℤ) : cut w a v ∈ A := by
  classical
  have aux (s : Finset ℤ) (u : V k n) (hu : u ∈ A)
      (hs : ∀ i, u i ≠ 0 → w i ≠ a → w i ∈ s) : cut w a u ∈ A := by
    induction s using Finset.induction_on generalizing u with
    | empty =>
      have hx : cut w a u = u := by
        ext i
        by_cases hi : w i = a
        · simp [hi]
        have hz : u i = 0 := by
          by_contra hne
          exact Finset.notMem_empty _ (hs i hne hi)
        simp [hi,hz]
      exact hx.symm ▸ hu
    | @insert b s hb ih =>
      by_cases hba : a = b
      · apply ih u hu
        intro i hi hia
        exact (Finset.mem_insert.mp (hs i hi hia)).resolve_left (hba ▸ hia)
      obtain ⟨t,ht⟩ := hg.sep a b hba
      let v' := scale w (χ t) u - χ t b • u
      have hv' : v' ∈ A := A.sub_mem (h.diag t u hu) (A.smul_mem _ hu)
      have h' : cut w a v' ∈ A := by
        apply ih v' hv'
        intro i hi hia
        have hu' : u i ≠ 0 := by
          intro hz
          exact hi (by simp [v',hz])
        apply (Finset.mem_insert.mp (hs i hu' hia)).resolve_left
        intro hbi
        exact hi (by simp [v',hbi])
      dsimp [v'] at h'
      rw [map_sub,cut_scale,map_smul,← sub_smul] at h'
      have hh := A.smul_mem (χ t a - χ t b)⁻¹ h'
      rwa [inv_smul_smul₀ (sub_ne_zero.mpr ht)] at hh
  exact aux (Finset.univ.image w) v hv (fun i _ _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))

def grades (w : Fin n → ℤ) := Finset.univ.image w

lemma cut_sum (w : Fin n → ℤ) (v : V k n) :
    ∑ a ∈ grades w, cut w a v = v := by
  ext i
  have hi : w i ∈ grades w := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (w i) hi]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]

lemma low_sum (w : Fin n → ℤ) (a : ℤ) (v : V k n) :
    ∑ b ∈ (grades w).filter (· < a), cut w b v = low w a v := by
  ext i
  rw [Finset.sum_apply]
  by_cases h : w i < a
  · have hi : w i ∈ (grades w).filter (· < a) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i),h⟩
    rw [Finset.sum_eq_single_of_mem (w i) hi]
    · simp [h]
    · intro b _ hb
      simp [Ne.symm hb]
  · rw [low_apply,ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b hb
    have hne : w i ≠ b := fun he => h (he.symm ▸ (Finset.mem_filter.mp hb).2)
    simp [hne]

theorem Stable.low_mem (h : Stable ρ w χ A) (hg : Grading ρ w χ)
    {v : V k n} (hv : v ∈ A) (a : ℤ) : low w a v ∈ A := by
  rw [← low_sum]
  exact A.sum_mem (fun b _ => h.cut_mem hg hv b)

/-- Denominator-free Gaussian pivot condition. The input has no grades above a,
the output none below a. Their grade-a components must coincide. -/
def Pivot (w : Fin n → ℤ) (Y : EndV k n) : Prop :=
  ∀ (a : ℤ) (v : V k n), (∀ i, a < w i → v i = 0) →
    (∀ i, w i < a → Y v i = 0) → cut w a (Y v) = cut w a v

def compress (w : Fin n → ℤ) (a : ℤ) (Y : EndV k n) : EndV k n :=
  (low w a).comp Y + (1 - low w a)

lemma compress_apply (w : Fin n → ℤ) (a : ℤ) (Y : EndV k n) (v : V k n) (i : Fin n) :
    compress w a Y v i = if w i < a then Y v i else v i := by
  by_cases h : w i < a <;> simp [compress,h]

lemma Pivot.compression {Y : EndV k n} (hp : Pivot w Y) (a : ℤ) :
    Function.Injective (compress w a Y) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro v h
  by_contra hv
  have hex : (Finset.univ.filter (fun i => v i ≠ 0)).Nonempty := by
    by_contra hf
    apply hv
    ext i
    by_contra he
    exact hf ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image _ w hex
  have hne : v i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hc (j : Fin n) : (if w j < a then Y v j else v j) = 0 := by
    rw [← compress_apply,h]
    rfl
  have hia : w i < a := by
    by_contra hia
    exact hne ((ite_eq_right hia).symm.trans (hc i))
  have hz (j : Fin n) (hj : w j < a) : Y v j = 0 :=
    (ite_eq_left hj).symm.trans (hc j)
  have eq := hp (w i) v (by
    intro j hj
    by_contra hn
    exact (not_lt_of_ge (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))) hj)
      (fun j hj => hz j (hj.trans hia))
  have e := congrFun eq i
  simp [hz _ hia] at e
  exact hne e.symm


lemma Pivot.first {y : N} (hp : Pivot w (ρ y)) (hg : Grading ρ w χ)
    (ha : Stable ρ w χ A) (hb : Stable ρ w χ B) {a : ℤ}
    (hmin : ∀ b < a, ∀ z ∈ A, cut w b z ∈ B)
    {u : V k n} (hu : u ∈ A) (hcut : cut w a u = u) :
    cut w a (ρ y u) - u ∈ B := by
  have hpres (z : V k n) (hz : z ∈ B) : compress w a (ρ y) z ∈ B :=
    B.add_mem (hb.low_mem hg (hb.act y z hz) a) (B.sub_mem hz (hb.low_mem hg hz a))
  let C := (compress w a (ρ y)).restrict hpres
  have hin : Function.Injective C := by
    intro x z he
    exact Subtype.ext (hp.compression a (congrArg Subtype.val he))
  have hl : low w a (ρ y u) ∈ B := by
    rw [← low_sum]
    exact B.sum_mem fun b h => hmin b (Finset.mem_filter.mp h).2 _ (ha.act y u hu)
  obtain ⟨⟨s,hs⟩,hs'⟩ := LinearMap.surjective_of_injective hin ⟨_,hl⟩
  have hc : compress w a (ρ y) s = low w a (ρ y u) := congrArg Subtype.val hs'
  have hs0 (i : Fin n) (hi : a ≤ w i) : s i = 0 := by
    have h := congrFun hc i
    simpa only [compress_apply,low_apply,ite_eq_right (not_lt.mpr hi)] using h
  have hs1 (i : Fin n) (hi : w i < a) : ρ y s i = ρ y u i := by
    have h := congrFun hc i
    simpa only [compress_apply,low_apply,ite_eq_left hi] using h
  have hv := hp a (u - s) (by
    intro i hi
    have hui := congrFun hcut i
    simp [ne_of_gt hi] at hui
    simp [hs0 i hi.le,hui.symm]) (by
      intro i hi
      rw [map_sub,Pi.sub_apply,hs1 i hi,sub_self])
  have hs2 : cut w a s = 0 := by
    ext i
    by_cases h : w i = a
    · simp [h,hs0 i h.ge]
    · simp [h]
  rw [map_sub,map_sub,map_sub,hcut,hs2,sub_zero] at hv
  rw [sub_eq_iff_eq_add.mp hv,add_sub_cancel_left]
  exact hb.cut_mem hg (hb.act y s hs) a

/-- Subspace of vectors invisible at the selected grade throughout their orbit. -/
def blind (ρ : N →* EndV k n) (w : Fin n → ℤ) (a : ℤ)
    (A B : Submodule k (V k n)) : Submodule k (V k n) := by
  refine { carrier := {v | v ∈ A ∧ ∀ y, cut w a (ρ y v) ∈ B}, add_mem' := ?_,
           zero_mem' := ⟨A.zero_mem, by simp⟩, smul_mem' := ?_ }
  · rintro v x ⟨hv,h1⟩ ⟨hx,h2⟩
    refine ⟨A.add_mem hv hx,fun y => ?_⟩
    rw [map_add,map_add]
    exact B.add_mem (h1 y) (h2 y)
  · rintro t v ⟨hv,h1⟩
    refine ⟨A.smul_mem _ hv,fun y => ?_⟩
    rw [map_smul,map_smul]
    exact B.smul_mem _ (h1 y)

lemma stable_blind (hg : Grading ρ w χ) (ha : Stable ρ w χ A) (a : ℤ) :
    Stable ρ w χ (blind ρ w a A B) := by
  constructor
  · rintro y v ⟨hv,h⟩
    refine ⟨ha.act y v hv,fun z => ?_⟩
    rw [← mul_apply_eq_comp (ρ z) (ρ y),← map_mul]
    exact h (z*y)
  · rintro t v ⟨hv,h⟩
    refine ⟨ha.diag t v hv,fun y => ?_⟩
    obtain ⟨z,hz⟩ := hg.norm t y
    rw [hz,cut_scale]
    exact B.smul_mem _ (h z)

/-- Vectors on which all differences vanish modulo B. -/
def fixedMod (ρ : N →* EndV k n) (A B : Submodule k (V k n)) : Submodule k (V k n) := by
  refine { carrier := {v | v ∈ A ∧ ∀ y, ρ y v - v ∈ B}, add_mem' := ?_,
           zero_mem' := ⟨A.zero_mem,by simp⟩, smul_mem' := ?_ }
  · rintro v x ⟨hv,h1⟩ ⟨hx,h2⟩
    refine ⟨A.add_mem hv hx,fun y => ?_⟩
    rw [map_add,add_sub_add_comm]
    exact B.add_mem (h1 y) (h2 y)
  · rintro t v ⟨hv,h1⟩
    refine ⟨A.smul_mem _ hv,fun y => ?_⟩
    rw [map_smul,← smul_sub]
    exact B.smul_mem _ (h1 y)

lemma stable_fixedMod (hg : Grading ρ w χ) (ha : Stable ρ w χ A)
    (hb : Stable ρ w χ B) : Stable ρ w χ (fixedMod ρ A B) := by
  constructor
  · rintro y v ⟨hv,h⟩
    refine ⟨ha.act y v hv,fun z => ?_⟩
    rw [← mul_apply_eq_comp (ρ z) (ρ y),← map_mul]
    simpa only [sub_sub_sub_cancel_right] using B.sub_mem (h (z*y)) (h y)
  · rintro t v ⟨hv,h⟩
    refine ⟨ha.diag t v hv,fun y => ?_⟩
    obtain ⟨z,hz⟩ := hg.norm t y
    rw [hz,← map_sub]
    exact hb.diag t _ (h z)

theorem simple (hg : Grading ρ w χ) (hp : ∀ y, Pivot w (ρ y))
    (ha : Stable ρ w χ A) (hb : Stable ρ w χ B) (hba : B < A)
    (hgap : ¬∃ C, Stable ρ w χ C ∧ B < C ∧ C < A) :
    ∀ u ∈ A, ∀ y, ρ y u - u ∈ B := by
  classical
  let s := (grades w).filter fun a => ∃ v ∈ A, cut w a v ∉ B
  have hs : s.Nonempty := by
    by_contra h
    apply hba.not_ge
    intro v hv
    rw [← cut_sum w v]
    apply B.sum_mem
    intro a had
    by_contra hne
    exact h ⟨a,Finset.mem_filter.mpr ⟨had,v,hv,hne⟩⟩
  obtain ⟨a,has,hmin'⟩ := Finset.exists_min_image s id hs
  obtain ⟨v,hv,hne⟩ := (Finset.mem_filter.mp has).2
  have hmin (b : ℤ) (hba' : b < a) (z : V k n) (hz : z ∈ A) : cut w b z ∈ B := by
    by_contra hbad
    have hmem : b ∈ grades w := by
      by_contra hnot
      have hzero : cut w b z = 0 := by
        ext i
        have hbi : w i ≠ b := fun hi => hnot (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,hi⟩)
        simp [hbi]
      exact hbad (hzero.symm ▸ B.zero_mem)
    exact (not_le.mpr hba') (hmin' b (Finset.mem_filter.mpr ⟨hmem,z,hz,hbad⟩))
  let u := cut w a v
  have hu : u ∈ A := ha.cut_mem hg hv a
  have hU : cut w a u = u := cut_cut _ _ _
  let W := blind ρ w a A B
  have hbw : B ≤ W := fun z hz => ⟨hba.le hz,fun y => hb.cut_mem hg (hb.act y z hz) a⟩
  have hwa : W < A := by
    refine lt_of_le_not_ge (fun _ h => h.1) ?_
    intro hh
    have h : cut w a (ρ 1 u) ∈ B := (hh hu).2 1
    rw [map_one,show (1 : EndV k n) u = u by rfl,hU] at h
    exact hne h
  have hwb : W ≤ B := by
    by_contra h
    exact hgap ⟨W,stable_blind hg ha a,lt_of_le_not_ge hbw h,hwa⟩
  have hfix : u ∈ fixedMod ρ A B := by
    refine ⟨hu,fun y => hwb ⟨A.sub_mem (ha.act y u hu) hu,fun z => ?_⟩⟩
    rw [map_sub,map_sub,← mul_apply_eq_comp (ρ z) (ρ y),← map_mul]
    simpa only [sub_sub_sub_cancel_right] using B.sub_mem
      ((hp (z*y)).first hg ha hb hmin hu hU) ((hp z).first hg ha hb hmin hu hU)
  have hbf : B < fixedMod ρ A B := by
    refine lt_of_le_not_ge ?_ (fun hh => hne (hh hfix))
    intro z hz
    exact ⟨hba.le hz,fun y => B.sub_mem (hb.act y z hz) hz⟩
  have haf : A ≤ fixedMod ρ A B := by
    by_contra h
    exact hgap ⟨_,stable_fixedMod hg ha hb,hbf,lt_of_le_not_ge (fun _ h' => h'.1) h⟩
  exact fun z hz => (haf hz).2

lemma Stable.power (ha : Stable ρ w χ A) (y : N) (m : ℕ) (u : V k n)
    (hu : u ∈ A) : ((ρ y - 1)^m) u ∈ A := by
  induction m with
  | zero => rw [pow_zero]; exact hu
  | succ m ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact A.sub_mem (ha.act y _ ih) ih

theorem interval (hg : Grading ρ w χ) (hp : ∀ y, Pivot w (ρ y))
    (ha : Stable ρ w χ A) (hb : Stable ρ w χ B) (hba : B ≤ A)
    (y : N) (v : V k n) (hv : v ∈ A) :
    ((ρ y - 1) ^ (finrank k A - finrank k B)) v ∈ B := by
  generalize hd : finrank k A - finrank k B = d
  induction d using Nat.strong_induction_on generalizing A B v with
  | ind d ih =>
    rcases hba.eq_or_lt with h|hlt
    · exact h ▸ ha.power y d v hv
    by_cases h : ∃ C, Stable ρ w χ C ∧ B < C ∧ C < A
    · obtain ⟨C,hc,hbc,hca⟩ := h
      have h1 := Submodule.finrank_lt_finrank_of_lt hbc
      have h2 := Submodule.finrank_lt_finrank_of_lt hca
      have eq : d = finrank k C - finrank k B + (finrank k A - finrank k C) := by omega
      rw [eq,pow_add,mul_apply_eq_comp]
      have hx := ih (finrank k A - finrank k C) (by omega) ha hc hca.le v hv rfl
      exact ih (finrank k C - finrank k B) (by omega) hc hb hbc.le _ hx rfl
    · have hdim := Submodule.finrank_lt_finrank_of_lt hlt
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
      rw [pow_succ',mul_apply_eq_comp]
      exact simple hg hp ha hb hlt h _ (ha.power y m v hv) y

theorem unipotent (hg : Grading ρ w χ) (hp : ∀ y, Pivot w (ρ y))
    (y : N) : (ρ y - 1)^n = 0 := by
  have ht : Stable ρ w χ ⊤ := ⟨by simp,by simp⟩
  have hb : Stable ρ w χ ⊥ := ⟨by simp,by simp⟩
  apply LinearMap.ext
  intro v
  have hx := interval hg hp ht hb bot_le y v (Submodule.mem_top)
  simpa [V,finrank_pi] using hx


abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
variable {G : Subgroup (Mat k n)ˣ} {H : Subgroup G}

def natural (H : Subgroup G) : H →* EndV k n where
  toFun y := Matrix.toLin' y.val.val.val
  map_one' := Matrix.toLin'_one
  map_mul' x y := Matrix.toLin'_mul x.val.val.val y.val.val.val

def powers (t : kˣ) (a : ℤ) : k := (t ^ a).val

lemma powers_sep [IsAlgClosed k] (a b : ℤ) (hab : a ≠ b) :
    ∃ t : kˣ, powers t a ≠ powers t b := by
  classical
  by_contra hn
  have hall (t : kˣ) : t ^ (a-b) = 1 := by
    rw [zpow_sub, ← div_eq_mul_inv, div_eq_one]
    by_contra h
    exact hn ⟨t,fun he => h (Units.ext he)⟩
  let d := (a-b).natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr (sub_ne_zero.mpr hab)
  have ht : ∀ z : kˣ, z ^ d = 1 := by
    intro z
    rw [← zpow_natCast, show (d : ℤ) = |a-b| by exact Int.natCast_natAbs _]
    rcases le_total 0 (a-b) with h1|h1
    · rw [abs_of_nonneg h1,hall]
    · rw [abs_of_nonpos h1,zpow_neg,hall,inv_one]
  obtain ⟨u, hu⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq u hd
  have h0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hd.ne'] at hz
    exact hu.1 hz.symm
  have h1 := congrArg Units.val (ht (Units.mk0 z h0))
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, hz] at h1
  exact hu.2 h1

def ContainsGrades (G : Subgroup (Mat k n)ˣ) (w : Fin n → ℤ) :=
  ∀ t : kˣ, ∃ g : G, g.val.val = Matrix.diagonal (fun i => powers t (w i))

lemma matrix_grading [IsAlgClosed k] (hH : H.Normal) (ht : ContainsGrades G w) :
    Grading (natural H) w (powers (k := k)) := by
  refine ⟨powers_sep,?_⟩
  intro t y
  obtain ⟨g,hg⟩ := ht t
  have hmem : g⁻¹ * y.val * g ∈ H := by
    simpa only [inv_inv] using hH.conj_mem y.val y.property g⁻¹
  let z : H := ⟨_,hmem⟩
  have heq : y.val * g = g * z.val := by
    change y.val * g = g * (g⁻¹ * y.val * g)
    rw [← mul_assoc g, mul_inv_cancel_left]
  have hmat : y.val.val.val * g.val.val = g.val.val * z.val.val.val :=
    congrArg (fun u : G => u.val.val) heq
  have hscale : scale w (powers t) = Matrix.toLin' g.val.val := by
    rw [hg]
    apply LinearMap.ext
    intro v
    funext i
    exact (Matrix.mulVec_diagonal (fun j => powers t (w j)) v i).symm
  refine ⟨z,?_⟩
  intro v
  rw [hscale]
  change Matrix.toLin' y.val.val.val (Matrix.toLin' g.val.val v) =
    Matrix.toLin' g.val.val (Matrix.toLin' z.val.val.val v)
  rw [← Matrix.toLin'_mul_apply,← Matrix.toLin'_mul_apply,hmat]

/-- Concrete kernel theorem in the task's matrix coordinates. -/
theorem matrix_unipotent [IsAlgClosed k] (hH : H.Normal) (ht : ContainsGrades G w)
    (hp : ∀ g ∈ H, Pivot w (Matrix.toLin' g.val.val)) :
    ∀ g ∈ H, (g.val.val - 1)^n = 0 := by
  intro g hg
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_pow,map_sub,Matrix.toLin'_one,map_zero]
  exact unipotent (matrix_grading hH ht) (fun y => hp _ y.property) ⟨g,hg⟩


variable {r : ℕ}
def height (v : Fin n → Fin r → ℤ) (h : Fin r → ℤ) (i : Fin n) : ℤ :=
  ∑ j, v i j * h j

theorem grades_of_torus (v : Fin n → Fin r → ℤ) (h : Fin r → ℤ)
    (ht : ∀ t : Fin r → kˣ, ∃ g ∈ G, g.val =
      Matrix.diagonal fun i => (∏ j, t j ^ v i j).val) :
    ContainsGrades G (height v h) := by
  intro t
  obtain ⟨g,hg,he⟩ := ht (fun j => t ^ h j)
  refine ⟨⟨g,hg⟩,?_⟩
  change g.val = _
  rw [he]
  apply congrArg Matrix.diagonal
  funext i
  have hprod (s : Finset (Fin r)) :
      ∏ j ∈ s, (t ^ h j) ^ v i j = t ^ ∑ j ∈ s, v i j * h j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add, ← zpow_mul,mul_comm (h j)]
  exact congrArg Units.val (hprod Finset.univ)


/-- Unit block lower triangular, including identity matrices on repeated-height blocks. -/
def Lower (w : Fin n → ℤ) (L : Mat k n) :=
  ∀ i j, w i ≤ w j → L i j = if i = j then 1 else 0

/-- Unit block upper triangular, including identity matrices on repeated-height blocks. -/
def Upper (w : Fin n → ℤ) (U : Mat k n) :=
  ∀ i j, w j ≤ w i → U i j = if i = j then 1 else 0

lemma Lower.row {L : Mat k n} (hL : Lower w L) (v : V k n)
    (i : Fin n) (h : ∀ j, w j < w i → v j = 0) : (L *ᵥ v) i = v i := by
  change ∑ j, L i j * v j = v i
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [hL i i le_rfl]
  · intro j _ hj
    rcases le_or_gt (w i) (w j) with hij|hij
    · simp [hL i j hij,Ne.symm hj]
    · simp [h j hij]

lemma Upper.row {U : Mat k n} (hU : Upper w U) (v : V k n)
    (i : Fin n) (h : ∀ j, w i < w j → v j = 0) : (U *ᵥ v) i = v i := by
  change ∑ j, U i j * v j = v i
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [hU i i le_rfl]
  · intro j _ hj
    rcases le_or_gt (w j) (w i) with hij|hij
    · simp [hU i j hij,Ne.symm hj]
    · simp [h j hij]

/-- Two-sided Gaussian relation that requires no inverse to be supplied. -/
def Relation (w : Fin n → ℤ) (M : Mat k n) :=
  ∃ L U : Mat k n, Lower w L ∧ Upper w U ∧ L * M = U

theorem Relation.pivot {M : Mat k n} (hr : Relation w M) : Pivot w (Matrix.toLin' M) := by
  obtain ⟨L,U,hL,hU,he⟩ := hr
  intro a v hvin hvout
  ext i
  by_cases hi : w i = a
  · subst a
    simp only [cut_apply,ite_true]
    change (M *ᵥ v) i = _
    rw [← hL.row (M *ᵥ v) i hvout,Matrix.mulVec_mulVec,he,hU.row v i hvin]
  · simp [hi]

lemma Lower.reflect {L : Mat k n} (hL : Lower w L) {a : ℤ} (v : V k n)
    (hzero : ∀ i, w i < a → (L *ᵥ v) i = 0) : ∀ i, w i < a → v i = 0 := by
  classical
  intro i hi
  by_contra h
  let s := Finset.univ.filter (fun j => w j < a ∧ v j ≠ 0)
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s w
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi,h⟩⟩
  obtain ⟨hj',hne⟩ := (Finset.mem_filter.mp hj).2
  apply hne
  rw [← hL.row v j, hzero _ hj']
  intro b hb
  by_contra hne'
  exact (not_le.mpr hb) (hmin b (Finset.mem_filter.mpr ⟨Finset.mem_univ b,hb.trans hj',hne'⟩))

theorem pivot_of_LU {L U : Mat k n} (hL : Lower w L) (hU : Upper w U) :
    Pivot w (Matrix.toLin' (L*U)) := by
  intro a v hvin hvout
  change ∀ i, w i < a → ((L * U) *ᵥ v) i = 0 at hvout
  rw [← Matrix.mulVec_mulVec] at hvout
  have hr := hL.reflect (U *ᵥ v) hvout
  ext i
  by_cases hi : w i = a
  · subst a
    simp only [cut_apply,ite_true,Matrix.toLin'_apply,← Matrix.mulVec_mulVec]
    exact (hL.row (U *ᵥ v) i hr).trans (hU.row v i hvin)
  · simp [hi]


/-- First columns from M, remaining columns from I. Its determinant is the leading
principal minor on all grades below a, with no row/column reindexing. -/
def prefixMat (w : Fin n → ℤ) (a : ℤ) (M : Mat k n) : Mat k n :=
  Matrix.of fun i j => if w j < a then M i j else (1 : Mat k n) i j

def bordered (w : Fin n → ℤ) (M : Mat k n) (i j : Fin n) : k :=
  ((prefixMat w (w i) M).updateCol i (fun b => M b j)).det

def Minors (w : Fin n → ℤ) (M : Mat k n) :=
  ∀ i : Fin n, (prefixMat w (w i) M).det = 1 ∧
    ∀ j : Fin n, w j = w i → bordered w M i j = if i = j then 1 else 0

def detLin (A : Mat k n) (i : Fin n) : V k n →ₗ[k] k where
  toFun x := (A.updateCol i x).det
  map_add' _ _ := Matrix.det_updateCol_add _ _ _ _
  map_smul' _ _ := Matrix.det_updateCol_smul _ _ _ _

lemma detLin_apply (A : Mat k n) (i : Fin n) (v : V k n) :
    detLin A i (A *ᵥ v) = v i * A.det := by
  have heq : A *ᵥ v = (fun b => ∑ j, v j • A b j) := by
    ext b
    change ∑ j, A b j * v j = _
    simp only [smul_eq_mul,mul_comm]
  rw [heq]
  exact Matrix.det_updateCol_sum _ _ _

lemma detLin_mul (A M : Mat k n) (i : Fin n) (v : V k n) :
    detLin A i (M *ᵥ v) = ∑ j, v j * detLin A i (fun b => M b j) := by
  have heq : M *ᵥ v = ∑ j, v j • (fun b => M b j) := by
    ext b
    change ∑ j, M b j * v j = _
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [heq,map_sum]
  simp only [map_smul,smul_eq_mul]

lemma prefix_fix (w : Fin n → ℤ) (M : Mat k n) (a : ℤ) (v : V k n)
    (hv : ∀ i, w i < a → v i = 0) : prefixMat w a M *ᵥ v = v := by
  calc
    _ = (1 : Mat k n) *ᵥ v := by
      ext i
      change ∑ j, prefixMat w a M i j * v j = ∑ j, (1 : Mat k n) i j * v j
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : w j < a
      · simp [hv j h]
      · simp [prefixMat,h]
    _ = _ := Matrix.one_mulVec _

theorem Minors.pivot {M : Mat k n} (hm : Minors w M) : Pivot w (Matrix.toLin' M) := by
  intro a v hv hy
  ext i
  by_cases hi : w i = a
  · subst a
    simp only [cut_apply,ite_true,Matrix.toLin'_apply]
    let A := prefixMat w (w i) M
    have hdet : detLin A i (M *ᵥ v) = (M *ᵥ v) i := by
      have h := detLin_apply A i (M *ᵥ v)
      have ha : A.det = 1 := (hm i).1
      have hf : A *ᵥ (M *ᵥ v) = M *ᵥ v := prefix_fix w M (w i) (M *ᵥ v) hy
      rwa [hf,ha,mul_one] at h
    rw [← hdet,detLin_mul,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · have h : detLin A i (fun b => M b i) = 1 := by
        change bordered w M i i = 1
        simpa using (hm i).2 i rfl
      rw [h,mul_one]
    · intro j _ hj
      rcases lt_trichotomy (w j) (w i) with h|h|h
      · have hcol : (fun b => M b j) = (fun b => A b j) := by
          funext b
          simp [A,prefixMat,h]
        rw [hcol]
        have h0 : detLin A i (fun b => A b j) = 0 := Matrix.det_updateCol_eq_zero hj
        rw [h0,mul_zero]
      · change v j * bordered w M i j = _
        simp [(hm i).2 j h, Ne.symm hj]
      · rw [hv j h,zero_mul]
  · simp [hi]


/-- Row-wise version for reading a pivot computed by elimination. -/
theorem pivot_of_rows {M : Mat k n}
    (h : ∀ (v : V k n) (a : Fin n), (∀ j, w a < w j → v j = 0) →
      (∀ j, w j < w a → ∑ b, M j b * v b = 0) → ∑ b, M a b * v b = v a) :
    Pivot w (Matrix.toLin' M) := by
  intro a v hv hy
  ext i
  by_cases he : w i = a
  · subst a
    simp only [cut_apply,ite_true]
    exact h v i hv hy
  · simp [he]


end
end PinKernel
