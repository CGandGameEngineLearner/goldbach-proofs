import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Pairing
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

/- Adapted from the packet arguments in local atk_lang_v2_p1W. -/

/-!
A discrete scattering argument for packets on a single split central direction.
The two forms are the section pairing and the Eisenstein pairing minus the section
pairing. The shift is unitary for the first and symmetric for the second.
-/
namespace Packet
open Filter Function
open scoped ComplexConjugate
noncomputable section
variable {D : Type} [AddCommGroup D] [Module ℂ D]

structure ShiftSpace (D : Type) [AddCommGroup D] [Module ℂ D] where
  t : ℤ → Module.End ℂ D
  t0 : ∀ x, t 0 x = x
  tt : ∀ i j x, t i (t j x) = t (i+j) x
  F : D →ₗ[ℂ] (D → ℂ)
  L : D →ₗ[ℂ] (D → ℂ)
  symF : ∀ u v, F u v = conj (F v u)
  symL : ∀ u v, L u v = conj (L v u)
  definite : ∀ u, F u u = 0 → u = 0
  translate : ∀ n u v, F (t n u) v = F u (t (-n) v)
  hankel : ∀ n u v, L (t n u) v = L u (t n v)
  compact : ∀ u v, HasFiniteSupport (fun n => F (t n u) v)
  tail : ∀ u v, ∀ᶠ n in atBot, L (t n u) v = 0
  W : Submodule ℂ D
  window : ∀ u ∈ W, ∀ v ∈ W, ∀ n, n ≠ 0 → F (t n u) v = 0
  generate : Submodule.span ℂ {x | ∃ n u, u ∈ W ∧ x = t n u} = ⊤

namespace ShiftSpace
variable (A : ShiftSpace D)

def Link (x y : D) : Prop := A.L x = A.F y ∧ A.L y = A.F x

def good : Submodule ℂ D := {
  carrier := {x | ∃ y, A.Link x y}, add_mem' := by
    rintro x z ⟨y,h₁,h₂⟩ ⟨w,h₃,h₄⟩
    exact ⟨y+w,by simp only [Link,map_add,h₁,h₂,h₃,h₄,and_self]⟩
  zero_mem' := ⟨0,by simp [Link]⟩
  smul_mem' := by
    rintro c x ⟨y,h₁,h₂⟩
    exact ⟨c • y,by simp only [Link,map_smul,h₁,h₂,and_self]⟩ }

theorem null_good (x : D) (h : A.L x = - A.F x) : x ∈ A.good :=
  ⟨-x,by simp [Link,h]⟩

theorem flip {x y : D} (h : A.Link x y) : A.Link y x := ⟨h.2,h.1⟩

theorem shift {x y : D} (h : A.Link x y) (n : ℤ) : A.Link (A.t n x) (A.t (-n) y) := by
  constructor <;> funext u <;> rw [A.hankel,A.translate] <;> simp [h.1,h.2]

theorem stable (n : ℤ) {x : D} (h : x ∈ A.good) : A.t n x ∈ A.good := by
  obtain ⟨y,hy⟩ := h
  exact ⟨_,A.shift hy n⟩

theorem iso {x y u v : D} (h : A.Link x y) (k : A.Link u v) :
    A.F x u = A.F y v := by
  rw [← h.2,A.symL,k.1,← A.symF]

theorem unique {x y z : D} (h : A.Link x y) (k : A.Link x z) : y = z := by
  apply sub_eq_zero.mp
  apply A.definite
  rw [map_sub,← h.1,← k.1,sub_self]
  rfl

/-- Finite Fourier correlation for the free shift. -/
def corr (z : ℂ) (x y : D) := ∑' n : ℤ, z^n * A.F (A.t n x) y

theorem corr_sum (z : ℂ) (x y : D) : Summable (fun n : ℤ => z^n * A.F (A.t n x) y) :=
  summable_of_hasFiniteSupport ((A.compact x y).mul_right (fun n : ℤ => z^n))

theorem corr_shift {z : ℂ} (hz : z ≠ 0) (i : ℤ) (x y : D) :
    A.corr z (A.t i x) y = z^(-i) * A.corr z x y := by
  unfold corr
  rw [← tsum_mul_left,← (Equiv.addRight i).tsum_eq (fun n : ℤ => z^(-i) * (z^n * A.F (A.t n x) y))]
  apply tsum_congr
  intro n
  change z^n * A.F (A.t n (A.t i x)) y = z^(-i) * (z^(n+i) * A.F (A.t (n+i) x) y)
  rw [A.tt,← mul_assoc,← zpow_add₀ hz,show -i+(n+i) = n by omega]

theorem corr_sub (z : ℂ) (x y u : D) (a : ℂ) :
    A.corr z (x - a • y) u = A.corr z x u - a * A.corr z y u := by
  unfold corr
  rw [← tsum_mul_left,← (A.corr_sum z x u).tsum_sub ((A.corr_sum z y u).mul_left a)]
  apply tsum_congr
  intro n
  simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem corr_sym {z : ℂ} (hz : conj z = z⁻¹) (x y : D) :
    A.corr z x y = conj (A.corr z y x) := by
  unfold corr
  rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ => z^n * A.F (A.t n y) x),Complex.conj_tsum]
  apply tsum_congr
  intro n
  rw [Equiv.neg_apply,map_mul,map_zpow₀,hz,inv_zpow,zpow_neg,inv_inv,A.translate,A.symF]

theorem corr_link {x y : D} (h : A.Link x y) (z : ℂ) :
    A.corr z y y = A.corr z⁻¹ x x := by
  unfold corr
  rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ => (z⁻¹)^n * A.F (A.t n x) x)]
  apply tsum_congr
  intro n
  simp only [Equiv.neg_apply,inv_zpow,zpow_neg,inv_inv]
  rw [A.iso (A.shift (A.flip h) n) (A.flip h)]

theorem rem_shift {z : ℂ} (hz : z ≠ 0) (y : D) :
    ∃ w ∈ A.W, ∃ u, y = w + (A.t (-1) u - z • u) := by
  let d : Module.End ℂ D := A.t (-1) - z • LinearMap.id
  let B := A.W ⊔ LinearMap.range d
  have diff (x : D) : A.t (-1) x - z • x ∈ B :=
    (le_sup_right : LinearMap.range d ≤ B) ⟨x,rfl⟩
  have all (x : D) (hx : x ∈ A.W) (n : ℤ) : A.t n x ∈ B := by
    induction n using Int.induction_on with
    | zero => rw [A.t0]; exact (le_sup_left : A.W ≤ B) hx
    | succ n ih =>
      have h := diff (A.t (↑n+1) x)
      rw [A.tt,show (-1 : ℤ)+(↑n+1) = ↑n by omega] at h
      have e := B.smul_mem z⁻¹ (B.sub_mem ih h)
      simpa [inv_smul_smul₀ hz] using e
    | pred n ih =>
      have e := B.add_mem (diff (A.t (-(↑n)) x)) (B.smul_mem z ih)
      rw [sub_add_cancel,A.tt,show (-1 : ℤ) + -↑n = -↑n - 1 by omega] at e
      exact e
  have top : ⊤ ≤ B := by
    rw [← A.generate]
    apply Submodule.span_le.mpr
    rintro _ ⟨n,x,hx,rfl⟩
    exact all x hx n
  obtain ⟨w,hw,_,⟨v,rfl⟩,e⟩ := Submodule.mem_sup.mp (top (Submodule.mem_top (x := y)))
  exact ⟨w,hw,v,e.symm⟩

theorem corr_div {z : ℂ} (hz : z ≠ 0) (hc : conj z = z⁻¹) {y : D}
    (hy : A.corr z y y = 0) : ∃ u, y = A.t (-1) u - z • u := by
  obtain ⟨w,hw,u,e⟩ := A.rem_shift hz y
  have cancel (v : D) : A.corr z (A.t (-1) u - z • u) v = 0 := by
    rw [A.corr_sub,A.corr_shift hz,neg_neg,zpow_one,sub_self]
  have same (v : D) : A.corr z y v = A.corr z w v := by
    conv => lhs; rw [e]
    unfold corr
    simp only [map_add,Pi.add_apply,mul_add]
    rw [(A.corr_sum z w v).tsum_add (A.corr_sum z (A.t (-1) u - z • u) v)]
    exact add_eq_left.mpr (cancel v)
  have hw' : A.corr z w w = 0 := by
    rw [← same,A.corr_sym hc,← same,hy,map_zero]
  have eq : A.corr z w w = A.F w w := by
    unfold corr
    rw [tsum_eq_single (0 : ℤ),A.t0,zpow_zero,one_mul]
    intro i hi
    rw [A.window w hw w hw i hi,mul_zero]
  rw [eq] at hw'
  exact ⟨u,by simpa [A.definite w hw'] using e⟩

lemma tail_eq {x y : D} (u : D) :
    ∃ n : ℤ, n ≤ 0 ∧ ∀ m ≤ n, A.L x (A.t m u) = A.F y (A.t m u) := by
  obtain ⟨a,ha⟩ := (A.compact y u).bddAbove
  obtain ⟨b,hb⟩ := eventually_atBot.1 (A.tail x u)
  refine ⟨min 0 (min b (-a-1)),min_le_left _ _,fun m hm => ?_⟩
  rw [← A.hankel,hb m (by omega),show m = - -m by omega,← A.translate]
  by_contra h
  have := ha (show -m ∈ support (fun n => A.F (A.t n y) u) from Ne.symm h)
  omega

theorem divideL {x y : D} (a : ℂ) {i : ℤ} (hi : i = 1 ∨ i = -1) (ha : a ≠ 0)
    (h : A.L (A.t i x - a • x) = A.F (A.t (-i) y - a • y)) :
    A.L x = A.F y := by
  funext u
  obtain ⟨n,hn,hn'⟩ := A.tail_eq (x := x) (y := y) u
  have step (m : ℤ) : A.L x (A.t (i+m) u) - A.F y (A.t (i+m) u) =
      a * (A.L x (A.t m u) - A.F y (A.t m u)) := by
    have e := congrFun h (A.t m u)
    simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,A.translate,A.hankel,
      neg_neg,A.tt] at e
    rw [mul_sub]
    linear_combination e
  have all (j : ℕ) : A.L x (A.t (n + j) u) = A.F y (A.t (n + j) u) := by
    induction j with
    | zero => simpa using hn' n le_rfl
    | succ j ih =>
      apply sub_eq_zero.mp
      rcases hi with rfl | rfl
      · rw [show n + (↑(j+1 : ℕ) : ℤ) = 1 + (n+j) by omega,step,ih,sub_self,mul_zero]
      · apply (mul_eq_zero.mp (show a * _ = 0 from ?_)).resolve_left ha
        rw [← step,show -1 + (n + (↑(j+1 : ℕ) : ℤ)) = n + j by omega,ih,sub_self]
  have last := all (-n).toNat
  rwa [show n + ((-n).toNat : ℤ) = 0 by omega,A.t0] at last

theorem saturated {z : ℂ} (hz : z ≠ 0) (hc : conj z = z⁻¹) (x : D)
    (h : A.t 1 x - z • x ∈ A.good) : x ∈ A.good := by
  obtain ⟨y,hy⟩ := h
  have cy := A.corr_link hy z
  rw [A.corr_sub,A.corr_shift (inv_ne_zero hz),zpow_neg,zpow_one,inv_inv,sub_self] at cy
  obtain ⟨u,rfl⟩ := A.corr_div hz hc cy
  refine ⟨u,A.divideL z (.inl rfl) hz hy.1,A.divideL z (Or.inr rfl : (-1:ℤ) = 1 ∨ _ = -1) hz ?_⟩
  rw [neg_neg]
  exact hy.2

end ShiftSpace
end
end Packet

/-!
Finite-dimensional reduction modulo the outgoing end. The minimal polynomial of
the inverse shift on the quotient supplies the common denominator. No estimate
on the location of its roots is needed away from the unit circle.
-/
namespace Packet.ShiftSpace
open Function Polynomial
open scoped ComplexConjugate
noncomputable section
variable {D : Type} [AddCommGroup D] [Module ℂ D] (A : ShiftSpace D)

abbrev V := D ⧸ A.good

def step (n : ℤ) : Module.End ℂ A.V :=
  A.good.mapQ A.good (A.t n) (fun _ h => A.stable n h)

lemma step_mk (n : ℤ) (x : D) : A.step n (A.good.mkQ x) = A.good.mkQ (A.t n x) := rfl

lemma step0 (v : A.V) : A.step 0 v = v := by
  obtain ⟨x,rfl⟩ := A.good.mkQ_surjective v
  rw [A.step_mk,A.t0]

lemma step_step (i j : ℤ) (v : A.V) : A.step i (A.step j v) = A.step (i+j) v := by
  obtain ⟨x,rfl⟩ := A.good.mkQ_surjective v
  rw [A.step_mk,A.step_mk,A.step_mk,A.tt]

def layer (i : ℤ) := A.W.map (A.good.mkQ.comp (A.t i))

theorem layers : (⨆ i : ℤ, A.layer i) = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨x,rfl⟩ := A.good.mkQ_surjective v
  suffices ⊤ ≤ Submodule.comap A.good.mkQ (⨆ i : ℤ, A.layer i) from this (Submodule.mem_top (x := x))
  rw [← A.generate]
  apply Submodule.span_le.mpr
  rintro _ ⟨n,u,hu,rfl⟩
  exact (le_iSup A.layer n) (show A.good.mkQ (A.t n u) ∈ A.layer n from ⟨u,hu,rfl⟩)

def FiniteCore := A.W.FG ∧ ∃ C : Submodule ℂ A.V, C.FG ∧
    ⊤ ≤ C ⊔ (⨆ i : ℤ, ⨆ _ : i ≤ 0, A.layer i)

theorem band (hc : A.FiniteCore) :
    ∃ a b : ℤ, a ≤ b ∧ A.layer (b+1) ≤ ⨆ i ∈ Finset.Icc a b, A.layer i := by
  obtain ⟨hw,C,hfg,hc⟩ := hc
  obtain ⟨s,hs⟩ := ((Submodule.fg_iff_compact _).mp hfg).exists_finset_of_le_iSup
    A.layer (by rw [A.layers]; exact le_top)
  obtain ⟨b,hb⟩ := (insert 0 s).bddAbove
  have hb0 : 0 ≤ b := hb (Finset.mem_insert_self _ _)
  have cov : ⊤ ≤ ⨆ i : ℤ, ⨆ _ : i ≤ b, A.layer i := by
    refine hc.trans (sup_le (hs.trans ?_) ?_)
    · exact iSup_le fun i => iSup_le fun h => le_iSup_of_le i
        (le_iSup_of_le (hb (Finset.mem_insert_of_mem h)) le_rfl)
    · exact iSup_le fun i => iSup_le fun h => le_iSup_of_le i (le_iSup_of_le (h.trans hb0) le_rfl)
  have hv : (A.layer (b+1)).FG := hw.map _
  obtain ⟨r,hr⟩ := ((Submodule.fg_iff_compact _).mp hv).exists_finset_of_le_iSup _
    ((le_top : A.layer (b+1) ≤ ⊤).trans cov)
  obtain ⟨a,ha⟩ := (insert b r).bddBelow
  refine ⟨a,b,ha (Finset.mem_insert_self _ _),hr.trans ?_⟩
  exact iSup_le fun i => iSup_le fun h => iSup_le fun hi =>
    le_iSup_of_le i (le_iSup_of_le (Finset.mem_Icc.mpr ⟨ha (Finset.mem_insert_of_mem h),hi⟩) le_rfl)

theorem finite_quotient (hc : A.FiniteCore) : FiniteDimensional ℂ A.V := by
  obtain ⟨a,b,hab,hb⟩ := A.band hc
  let B := ⨆ i ∈ Finset.Icc a b, A.layer i
  have hB : B.FG := Submodule.fg_biSup _ _ (fun i _ => hc.1.map _)
  have mem (i : ℤ) (h : a ≤ i) (k : i ≤ b) : A.layer i ≤ B :=
    le_iSup_of_le i (le_iSup_of_le (Finset.mem_Icc.mpr ⟨h,k⟩) le_rfl)
  have st : B ≤ B.comap (A.step 1) := by
    refine iSup_le fun i => iSup_le fun hi => ?_
    obtain ⟨ha,hi⟩ := Finset.mem_Icc.mp hi
    rintro _ ⟨x,hx,rfl⟩
    change A.step 1 (A.good.mkQ (A.t i x)) ∈ B
    rw [A.step_mk,A.tt,add_comm]
    have hz : A.layer (i+1) ≤ B := by
      rcases hi.eq_or_lt with hi|hi
      · rwa [hi]
      · exact mem _ (by omega) (by omega)
    exact hz (show A.good.mkQ (A.t (i+1) x) ∈ A.layer (i+1) from ⟨x,hx,rfl⟩)
  have rev : B ≤ B.comap (A.step (-1)) := by
    let : FiniteDimensional ℂ B := Module.Finite.iff_fg.mpr hB
    let r := (A.step 1).restrict (show ∀ x ∈ B, A.step 1 x ∈ B from fun _ h => st h)
    have hinj : Injective (A.step 1) :=
      Function.LeftInverse.injective (g := A.step (-1)) (fun x => by rw [A.step_step,neg_add_cancel,A.step0])
    have ri : Injective r := fun x y h => Subtype.ext (hinj (congrArg Subtype.val h))
    intro x hx
    obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective ri (⟨x,hx⟩ : B)
    have he : A.step 1 v.val = x := congrArg Subtype.val hv
    change A.step (-1) x ∈ B
    rw [← he,A.step_step,neg_add_cancel,A.step0]
    exact v.property
  have all (x : D) (hx : x ∈ A.W) (i : ℤ) : A.good.mkQ (A.t (b+i) x) ∈ B := by
    induction i using Int.induction_on with
    | zero =>
      rw [add_zero]
      exact mem _ hab le_rfl (show A.good.mkQ (A.t b x) ∈ A.layer b from ⟨x,hx,rfl⟩)
    | succ n ih =>
      have he : A.step 1 (A.good.mkQ (A.t (b+↑n) x)) ∈ B := st ih
      rwa [A.step_mk,A.tt,show (1 : ℤ) + (b+n) = b+(↑n+1) by omega] at he
    | pred n ih =>
      have he : A.step (-1) (A.good.mkQ (A.t (b + -↑n) x)) ∈ B := rev ih
      rwa [A.step_mk,A.tt,show (-1 : ℤ) + (b + -↑n) = b+(-↑n-1) by omega] at he
  have eq : B = ⊤ := by
    apply top_unique
    rw [← A.layers]
    refine iSup_le fun i => ?_
    rintro _ ⟨x,hx,rfl⟩
    change A.good.mkQ (A.t i x) ∈ B
    simpa only [add_comm b (i-b),sub_add_cancel] using all x hx (i-b)
  exact ⟨eq ▸ hB⟩

theorem annihilator (hc : A.FiniteCore) :
    ∃ Q : Polynomial ℂ, (∀ z : ℂ, z ≠ 0 → conj z = z⁻¹ → Q.eval z ≠ 0) ∧
      ∀ x, (∑ j ∈ Q.support, Q.coeff j • A.t (-(j : ℤ)) x) ∈ A.good := by
  let := A.finite_quotient hc
  let S := A.step (-1)
  let Q := minpoly ℂ S
  refine ⟨Q,?_,?_⟩
  · intro z hz hc he
    have eig := Module.End.hasEigenvalue_of_isRoot (show Q.IsRoot z from he)
    obtain ⟨u,hu⟩ := eig.exists_hasEigenvector
    obtain ⟨x,rfl⟩ := A.good.mkQ_surjective u
    apply hu.2
    have hv : A.step (-1) (A.good.mkQ x) = z • A.good.mkQ x := hu.apply_eq_smul
    have hv' := congrArg (A.step 1) hv
    rw [A.step_step,add_neg_cancel,A.step0,map_smul,A.step_mk] at hv'
    apply (Submodule.Quotient.mk_eq_zero A.good).mpr
    apply A.saturated (inv_ne_zero hz) (by rw [map_inv₀,hc])
    apply (Submodule.Quotient.mk_eq_zero A.good).mp
    change A.good.mkQ _ = 0
    rw [map_sub,map_smul,sub_eq_zero]
    exact (inv_smul_eq_iff₀ hz).mpr hv' |>.symm
  · intro x
    have power (n : ℕ) : (S ^ n) (A.good.mkQ x) = A.good.mkQ (A.t (-↑n) x) := by
      induction n with
      | zero => simp [A.t0]
      | succ n ih =>
        rw [pow_succ',mul_apply_eq_comp,ih]
        change A.step (-1) _ = _
        rw [A.step_mk,A.tt,show (-1 : ℤ) + -↑n = -↑(n+1 : ℕ) by omega]
    have he : aeval S Q (A.good.mkQ x) = 0 := by rw [show aeval S Q = 0 from minpoly.aeval ℂ S]; rfl
    rw [aeval_endomorphism,Polynomial.sum_def] at he
    apply (Submodule.Quotient.mk_eq_zero A.good).mp
    change A.good.mkQ _ = 0
    simpa only [map_sum,map_smul,power] using he

end
end Packet.ShiftSpace

/-!
Passing from a shift of period d to the original variable. One denominator
handles both central characters. All packet sums in this file are finite.
-/
namespace Packet
open Polynomial Function GlobalEis
open scoped ComplexConjugate
noncomputable section
variable {D : Type} [AddCommGroup D] [Module ℂ D]

def conv (Q : Polynomial ℂ) (c : ℤ → D) (n : ℤ) : D :=
  ∑ j ∈ Q.support, Q.coeff j • c (n - (j : ℤ))

lemma conv_map {Y : Type} [AddCommGroup Y] [Module ℂ Y] (U : D →ₗ[ℂ] Y)
    (Q : Polynomial ℂ) (c : ℤ → D) (n : ℤ) :
    U (conv Q c n) = conv Q (fun i => U (c i)) n := by
  simp only [conv,map_sum,map_smul]

def back (D : Type) [AddCommGroup D] [Module ℂ D] : Module.End ℂ (ℤ → D) where
  toFun f n := f (n-1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma back_pow (c : ℤ → D) (j : ℕ) (n : ℤ) :
    (back D ^ j) c n = c (n - (j : ℤ)) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp]
    change (back D ^ j) c (n-1) = _
    rw [ih,show n-1-j = n-↑(j+1 : ℕ) by omega]

lemma conv_eq (Q : Polynomial ℂ) (c : ℤ → D) :
    conv Q c = aeval (back D) Q c := by
  funext n
  rw [aeval_endomorphism,Polynomial.sum_def,Finset.sum_apply]
  simp only [conv,Pi.smul_apply,back_pow]

lemma conv_mul (P Q : Polynomial ℂ) (c : ℤ → D) :
    conv (P*Q) c = conv P (conv Q c) := by
  simp only [conv_eq,map_mul,mul_apply_eq_comp]

namespace ShiftSpace
variable (A : ShiftSpace D)

def Period (a : ℂ) (d : ℕ) (c : ℤ → D) :=
  ∀ i n : ℤ, c (n + (d : ℤ)*i) = a^i • A.t i (c n)

def factor (Q : Polynomial ℂ) (a : ℂ) (d : ℕ) :=
  Q.comp (C a * X^d)

lemma conv_period {a : ℂ} {d : ℕ} {c : ℤ → D} (hp : A.Period a d c) (Q : Polynomial ℂ) :
    A.Period a d (conv Q c) := by
  intro i n
  simp only [conv,map_sum,map_smul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show n + ↑d*i - ↑j = n - ↑j + ↑d*i by omega,hp,smul_comm]

lemma factor_apply {a : ℂ} {d : ℕ} {c : ℤ → D} (ha : a ≠ 0) (hp : A.Period a d c)
    (Q : Polynomial ℂ) (n : ℤ) :
    conv (factor Q a d) c n = ∑ j ∈ Q.support, Q.coeff j • A.t (-↑j) (c n) := by
  rw [conv_eq,factor,aeval_comp,aeval_endomorphism,Polynomial.sum_def,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Pi.smul_apply,map_mul,map_pow,aeval_X]
  have he : aeval (back D) (C a) = a • (1 : Module.End ℂ (ℤ → D)) := by
    rw [aeval_C,Algebra.smul_def,mul_one]
  have act (k : ℕ) : (((a • (back D ^ d)) ^ k : Module.End ℂ (ℤ → D)) c) n =
      a^k • c (n - (↑d:ℤ)*k) := by
    rw [smul_pow,← pow_mul,LinearMap.smul_apply,Pi.smul_apply,back_pow,Nat.cast_mul]
  rw [he,smul_mul_assoc,one_mul,act,show n - (↑d:ℤ)*j = n + ↑d * -↑j by ring,hp,zpow_neg,zpow_natCast]
  rw [smul_inv_smul₀ (pow_ne_zero _ ha)]

def Clear (Q : Polynomial ℂ) (c : ℤ → D) := ∀ n, conv Q c n ∈ A.good

lemma clear_mul {Q : Polynomial ℂ} {c : ℤ → D} (hc : A.Clear Q c) (P : Polynomial ℂ) :
    A.Clear (P*Q) c := by
  intro n
  rw [conv_mul]
  exact A.good.sum_mem fun i _ => A.good.smul_mem _ (hc _)

theorem common (hc : A.FiniteCore) (d : ℕ) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hca : conj a = a⁻¹) (hcb : conj b = b⁻¹) :
    ∃ Q : Polynomial ℂ, (∀ z : ℂ, z ≠ 0 → conj z = z⁻¹ → Q.eval z ≠ 0) ∧
      ∀ c : ℤ → D, A.Period a d c ∨ A.Period b d c → A.Clear Q c := by
  obtain ⟨P,hP,hX⟩ := A.annihilator hc
  have clean {r : ℂ} (hr : r ≠ 0) (hc : conj r = r⁻¹) (z : ℂ)
      (hz : z ≠ 0) (hc' : conj z = z⁻¹) : (factor P r d).eval z ≠ 0 := by
    rw [factor,eval_comp,eval_mul,eval_C,eval_pow,eval_X]
    apply hP _ (mul_ne_zero hr (pow_ne_zero _ hz))
    rw [map_mul,map_pow,hc,hc',mul_inv,inv_pow]
  refine ⟨factor P a d * factor P b d,fun z hz hcz => ?_,fun c h => ?_⟩
  · rw [eval_mul]
    exact mul_ne_zero (clean ha hca z hz hcz) (clean hb hcb z hz hcz)
  · rcases h with h|h
    · rw [mul_comm]
      apply A.clear_mul
      intro n
      rw [A.factor_apply ha h]
      exact hX _
    · apply A.clear_mul
      intro n
      rw [A.factor_apply hb h]
      exact hX _

end ShiftSpace
end
end Packet

namespace Packet
open Function Filter GlobalEis
open scoped ComplexConjugate
noncomputable section

lemma finite_by_residue {d : ℕ} (hd : 0 < d) (c : ℤ → ℂ)
    (hc : ∀ r : ℤ, HasFiniteSupport (fun n : ℤ => c (r + d*n))) : HasFiniteSupport c := by
  let B := Set.Ico (0:ℤ) (d:ℤ)
  apply (Set.Finite.biUnion (Set.finite_Ico (0:ℤ) (d:ℤ)) (fun r _ =>
    (hc r).image (fun n : ℤ => r+d*n))).subset
  intro i hi
  have h : (0:ℤ) < d := by exact_mod_cast hd
  refine Set.mem_biUnion (show i % d ∈ B from
    ⟨Int.emod_nonneg _ h.ne',Int.emod_lt_of_pos _ h⟩) ?_
  refine ⟨i / d,?_,Int.emod_add_mul_ediv i d⟩
  change c (i % d + d * (i/d)) ≠ 0
  rwa [Int.emod_add_mul_ediv]

lemma finite_ends (c : ℤ → ℂ) (lo : ∀ᶠ n in atBot, c n = 0)
    (hi : ∀ᶠ n in atTop, c n = 0) : HasFiniteSupport c := by
  obtain ⟨a,ha⟩ := eventually_atBot.1 lo
  obtain ⟨b,hb⟩ := eventually_atTop.1 hi
  exact (Set.finite_Ioo a b).subset fun n hn =>
    ⟨lt_of_not_ge fun h => hn (ha n h),lt_of_not_ge fun h => hn (hb n h)⟩

variable {D G I : Type} [AddCommGroup D] [Module ℂ D] {J : G → Type}

/-- The two linear maps E and M are the incomplete Eisenstein sum and its
normalized constant term minus the original packet, respectively. -/
structure Model (D G : Type) [AddCommGroup D] [Module ℂ D]
    (h : G → ℤ) (w : G → ℂ) (U : Bool → Submodule ℂ (G → ℂ)) where
  sys : ShiftSpace D
  core : sys.FiniteCore
  d : ℕ
  hd : 0 < d
  a : Bool → ℂ
  ha : ∀ e, a e ≠ 0
  unit : ∀ e, conj (a e) = (a e)⁻¹
  view : D →ₗ[ℂ] (G → ℂ)
  faithful : Injective view
  E : D →ₗ[ℂ] (G → ℂ)
  M : D →ₗ[ℂ] (G → ℂ)
  link : ∀ x y, sys.Link x y → M x = view y ∧ E x = E y
  compact : ∀ x g, HasFiniteSupport (fun n => view (sys.t n x) g)
  outgoing : ∀ x g, ∀ᶠ n in atBot, E (sys.t n x) g = 0
  packet : (G → ℂ) → ℤ → D
  cut : ∀ e f, f ∈ U e → ∀ n g, view (packet f n) g = if h g = n then f g else 0
  period : ∀ e f, f ∈ U e → sys.Period (a e) d (packet f)
  reflected : ∀ e f, f ∈ U e → ∀ i : ℤ, (fun g => M (packet f (i - h g)) g) ∈ U (!e)
  detect : ∀ e, ∃ X : Finset G, ∀ f ∈ U e, (∀ g ∈ X, f g = 0) → f = 0
  weight : ∀ g, w g ≠ 0

namespace Model
variable {h : G → ℤ} {w : G → ℂ} {U : Bool → Submodule ℂ (G → ℂ)}
  (A : Model D G h w U)

def Matches (lift : I → G → G) (tw : Family G) (move : ∀ g, J g → G) :=
  (∀ e f, f ∈ U e → ∀ n g, A.E (A.packet f n) g =
    shell (fun i => h (lift i g)) (fun i => tw f 0 (lift i g)) n) ∧
  (∀ g, Finite (J g)) ∧
  ∀ x g, mean (fun j => A.E x (move g j)) = w g * (A.view x g + A.M x g)

def smooth (Q : Polynomial ℂ) := ∀ e f, f ∈ U e → A.sys.Clear Q (A.packet f)

lemma denominator : ∃ Q : Polynomial ℂ,
    (∀ z : ℂ, z ≠ 0 → conj z = z⁻¹ → Q.eval z ≠ 0) ∧ A.smooth Q := by
  obtain ⟨Q,hQ,h⟩ := A.sys.common A.core A.d (A.ha false) (A.ha true) (A.unit false) (A.unit true)
  refine ⟨Q,hQ,fun e f hf => h _ ?_⟩
  cases e
  · exact Or.inl (A.period _ f hf)
  · exact Or.inr (A.period _ f hf)

def clean (Q : Polynomial ℂ) (f : G → ℂ) := conv Q (A.packet f)
def mirror (Q : Polynomial ℂ) (f : G → ℂ) (i : ℤ) : G → ℂ :=
  fun g => A.M (A.clean Q f (i - h g)) g

variable {Q : Polynomial ℂ} {f : G → ℂ} {e : Bool}

lemma compact_E (hq : A.smooth Q) (hf : f ∈ U e) (g : G) :
    HasFiniteSupport (fun n => A.E (A.clean Q f n) g) := by
  apply finite_by_residue A.hd
  intro r
  let x := A.clean Q f r
  obtain ⟨y,hy⟩ := hq _ _ hf r
  have formula (i : ℤ) : A.clean Q f (r + A.d*i) = A.a e ^ i • A.sys.t i x :=
    A.sys.conv_period (A.period e f hf) Q i r
  apply finite_ends
  · filter_upwards [A.outgoing x g] with i hi
    simp only [formula,map_smul,Pi.smul_apply,smul_eq_mul,hi,mul_zero]
  · obtain ⟨b,hb⟩ := eventually_atBot.1 (A.outgoing y g)
    filter_upwards [eventually_ge_atTop (-b)] with i hi
    have eq : A.E (A.sys.t i x) = A.E (A.sys.t (-i) y) :=
      (A.link _ _ (A.sys.shift hy i)).2
    simp only [formula,map_smul,Pi.smul_apply,smul_eq_mul,eq,hb _ (by omega : -i ≤ b),mul_zero]

lemma mirror_mem (hf : f ∈ U e) (Q : Polynomial ℂ) (i : ℤ) : A.mirror Q f i ∈ U (!e) := by
  have eq : A.mirror Q f i = ∑ j ∈ Q.support,
      Q.coeff j • (fun g => A.M (A.packet f (i - j - h g)) g) := by
    funext g
    simp only [mirror,clean,conv,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [show i - h g - j = i - j - h g by omega]
  rw [eq]
  exact (U (!e)).sum_mem fun j _ => (U (!e)).smul_mem _ (A.reflected e f hf _)

lemma compact_M (hq : A.smooth Q) (hf : f ∈ U e) (g : G) :
    HasFiniteSupport (fun n => A.mirror Q f n g) := by
  apply finite_by_residue A.hd
  intro r
  let x := A.clean Q f (r-h g)
  obtain ⟨y,hy⟩ := hq _ _ hf (r-h g)
  apply ((A.compact y g).image (fun i : ℤ => -i)).subset
  intro i hi
  refine ⟨-i,?_,neg_neg i⟩
  change A.view (A.sys.t (-i) y) g ≠ 0
  intro hv
  apply hi
  have eq : A.M (A.sys.t i x) = A.view (A.sys.t (-i) y) := (A.link _ _ (A.sys.shift hy i)).1
  have formula : A.clean Q f (r + A.d * i - h g) = A.a e ^ i • A.sys.t i x := by
    rw [show r + A.d * i - h g = r - h g + A.d * i by omega]
    exact A.sys.conv_period (A.period e f hf) Q i _
  change A.M (A.clean Q f (r + A.d * i - h g)) g = 0
  rw [formula,map_smul,Pi.smul_apply,smul_eq_mul,eq,hv,mul_zero]

lemma finite_mirror (hq : A.smooth Q) (hf : f ∈ U e) :
    HasFiniteSupport (A.mirror Q f) := by
  obtain ⟨X,hX⟩ := A.detect (!e)
  apply (X.finite_toSet.biUnion (fun g _ => A.compact_M hq hf g)).subset
  intro i hi
  by_contra hz
  apply hi
  apply hX _ (A.mirror_mem hf Q i)
  intro g hg
  by_contra hn
  exact hz (Set.mem_biUnion (show g ∈ (X : Set G) from hg) hn)

lemma link_sum (hq : A.smooth Q) (hf : f ∈ U e) (S : Finset ℤ)
    (hs : ∀ i ∉ S, A.mirror Q f i = 0) (n : ℤ) :
    A.E (A.clean Q f n) = ∑ i ∈ S, A.E (A.packet (A.mirror Q f i) (i-n)) := by
  classical
  obtain ⟨y,hy⟩ := hq _ _ hf n
  obtain ⟨he,he'⟩ := A.link _ _ hy
  have ey : y = ∑ i ∈ S, A.packet (A.mirror Q f i) (i-n) := by
    apply A.faithful
    funext g
    rw [map_sum,Finset.sum_apply,← he]
    simp only [A.cut (!e) _ (A.mirror_mem hf Q _)]
    rw [Finset.sum_eq_single (n + h g)]
    · rw [ite_eq_left (by omega : h g = n + h g - n)]
      simp only [mirror,add_sub_cancel_right,clean]
    · intro i _ hi
      rw [ite_eq_right (by omega : h g ≠ i-n)]
    · intro hn
      rw [hs _ hn]
      simp
  change A.E (conv Q (A.packet f) n) = _
  rw [he',ey,map_sum]

end Model
end
end Packet
