import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.SurfaceCore.LocalConst
import Conjectures.CenterManuscripts.SurfaceFilterProjection.Near
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxAltTransport

namespace SFP
noncomputable section
open Filter Topology Finset
open Polynomial
namespace Frame
variable (A : Frame)

lemma zcast (a : ℤ) : (a : A.Z) = A.z (fun _ => a) := by
  let φ : ℤ →+* A.Z := { toFun := fun b => A.z (fun _ => b),map_one' := rfl, map_zero' := rfl,map_mul' := fun _ _ => rfl,map_add' := fun _ _ => rfl }
  exact (map_intCast φ a).symm
lemma qcast (a : ℤ) : (a : A.Q) = A.q (fun _ => (a:ℚ)) := by
  rw [← map_intCast A.inc,A.zcast];rfl
lemma z1 {x : A.Z} (hx : x ≠ 0) : 1 ≤ |x| := by
  induction x using Germ.inductionOn with | _ x =>
  have hh : ∀ᶠ i in A.U.toFilter, x i ≠ 0 :=
    Ultrafilter.eventually_not.mpr (fun h => hx (A.zeq.mpr h))
  exact Germ.coe_le.mpr (hh.mono fun i hi => Int.one_le_abs hi)

lemma bofUnit {x : A.Z} (hx : IsUnit (A.iZ x)) : A.B x := by
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
  obtain ⟨n,d,hd,hn,he⟩ := A.rep y
  have heq : x*n = d := A.iZ_inj (by rw [map_mul,← he,← mul_assoc,hy,one_mul])
  have hn0 : n ≠ 0 := fun h => hn (by rw [← heq,h,mul_zero])
  obtain ⟨k,hk⟩ := hd
  rw [← heq,abs_mul] at hk
  exact ⟨k,(le_mul_of_one_le_right (abs_nonneg _) (A.z1 hn0)).trans hk⟩

lemma bc (a : ℤ) : A.B a := by
  induction a using Int.induction_on with
  | zero => simpa using A.b0
  | succ n ih => push_cast at ih ⊢;exact A.badd ih A.b1
  | pred n ih => push_cast at ih ⊢; rw [sub_eq_add_neg]; exact A.badd ih (A.bneg A.b1)

lemma huge {x : A.Z} (h : ¬ A.B x) (n : ℕ) : A.z A.N ^ n < |x| :=
  lt_of_not_ge (fun hx => h ⟨n,hx⟩)
lemma hugeMon {x y : A.Z} (h : ¬ A.B x) (hy : A.B y) : ¬ A.B (x-y) := fun hb =>
  h (by simpa using A.badd hb hy)

def quad (r c : ℤ) : A.K[X] := (X-C (c:A.K))^2 - C (r:A.K)

theorem irred (r c : ℤ) (hr : ¬ IsSquare r) : Irreducible (A.quad r c) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [quad,natDegree_sub_C,natDegree_pow,natDegree_X_sub_C];decide
  intro x hx
  rw [IsRoot,quad,eval_sub,eval_pow,eval_sub,eval_X,eval_C,eval_C,sub_eq_zero] at hx
  have hs : ∃ y : A.Q, y^2 = (r:A.Q) :=
    ⟨A.ks.subtype (x - c),by rw [← map_pow,hx,map_intCast]⟩
  obtain ⟨y,hy⟩ := hs
  rw [A.qcast] at hy
  induction y using Germ.inductionOn with | _ y =>
  change A.q (y^2) = _ at hy
  obtain ⟨i,hi⟩ := (A.qeq.mp hy).exists
  exact SurfaceCore.not_isSquare_rat_of_int hr ⟨y i,by simpa [pow_two] using hi.symm⟩

lemma qev (r c : ℤ) (t : A.Z) : aeval (A.iZ t) (A.quad r c) =
    A.iZ ((t - c)^2 - r) := by simp [quad]

lemma nonunit {t : A.Z} (h : ¬A.B t) (r c : ℤ) :
    ¬ A.B ((t - c)^2 - r) := by
  apply A.hugeMon _ (A.bc r)
  have ha := A.hugeMon h (A.bc c)
  intro hb
  obtain ⟨n,hn⟩ := hb
  have h1 : 1 ≤ |t-c| := by simpa using (A.huge ha 0).le
  rw [abs_pow,pow_two] at hn
  exact ha ⟨n,(le_mul_of_one_le_right (abs_nonneg _) h1).trans hn⟩

lemma refHom {K R : Type*} [Field K] [CommRing R]
    (f : K[X]) (hi : Irreducible f) (φ : K[X] →+* R) (hn : ¬ IsUnit (φ f)) (p : K[X]) (h : φ f ∣ φ p) :
    f ∣ p := by
  by_contra hp
  exact hn (((hi.coprime_iff_not_dvd.mpr hp).map φ).isUnit_of_dvd h)

lemma refC {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (t : R) (f : K[X]) : aeval (C t) f = C (aeval t f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_mul,aeval_C,aeval_C,map_pow,map_pow,
      aeval_X,aeval_X,map_mul,map_pow]
    rfl

lemma reflectGen {K R : Type*} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
    (f : K[X]) (hi : Irreducible f) (t : R) (hne : aeval t f ≠ 0) (hn : ¬IsUnit (aeval t f)) :
    SFD.Alt.Reflects (C t) f := by
  have hc := refC t f
  constructor
  · rw [hc];exact C_ne_zero.mpr hne
  intro p hd
  rw [hc,refC] at hd
  have he := eval_dvd (x:=0) hd
  rw [eval_C,eval_C] at he
  exact refHom f hi (aeval t : K[X] →ₐ[K] R).toRingHom hn p he

lemma reflects {t : A.Z} (h : ¬A.B t) (r c : ℤ) (hr : ¬IsSquare r) :
    SFD.Alt.Reflects (C (A.iZ t)) (A.quad r c) := by
  have hb := A.nonunit h r c
  have hn : A.iZ ((t - c)^2 - r) ≠ 0 :=
    (map_ne_zero_iff _ A.iZ_inj).mpr fun hz => hb (hz.symm ▸ A.b0)
  apply reflectGen _ (A.irred r c hr) (A.iZ t)
  · rwa [A.qev]
  · rw [A.qev];exact fun hu => hb (A.bofUnit hu)

end Frame

end
end SFP
