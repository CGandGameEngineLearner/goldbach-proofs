import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.ABC.Witt.WeightsBasic
import Conjectures.Erdos.P388.Part057
import Conjectures.Erdos.P388.Part073
import Conjectures.Erdos.P388.Part075
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.Coprime.Lemmas

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Rahil Banthia and the respective upstream authors.
Ported from https://github.com/anotb/equal-products
Revision 8885517ec4fddd377cb9ca5fcc01e72692c4d157
Includes work by OpenAI from revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Sources grouped for release 4.36, imports updated, local abbreviations
expanded, instances made explicit and names disambiguated where needed.
https://www.apache.org/licenses/LICENSE-2.0
-/

-- Runs.ElimSum
section FileElimSum
section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {m D n k : ℕ}

theorem fixed_sum_mv (B : MvPolynomial Bool F) (hB : B ≠ 0)
    (hX : B.degreeOf false ≤ D) (hY : B.degreeOf true ≤ m)
    (hchar : Function.Injective (fun i : Fin (D+1) => (i.val : F)))
    (hk : 0 < k) (hinj : Function.Injective (fun i : Fin k => (i.val : F)))
    (hn : (m+1)*D + k ≤ n) (t : F[X]) (ht : t.natDegree ≤ n) :
    ∃ VX VY : F[X], ∃ d : ℕ, ∃ R : Fin (k+m) → F[X],
      VX.natDegree ≤ n-k ∧ VY.natDegree ≤ m-1 ∧ (m = 0 → VY = 0) ∧ d ≤ m ∧
      (∀ j, (R j).natDegree ≤ n+k + m*D) ∧
      atX (t+VX) * atY (Polynomial.X^m + VY) =
        ∑ j, atX (R j) * X true ^ d * move (j.val : F) 0 B := by
  have hne : tower B ≠ 0 := by
    intro hz
    exact hB (tower_injective (hz.trans (map_zero tower).symm))
  obtain ⟨VX,VY,d,R,hdx,hdy,h0,hd,hR,h⟩ :=
    Consecutive.Detect.fixed_sum (tower B) hne ((tower_X_le B).mpr hX)
      ((tower_Y_le B).mpr hY) hchar hk hinj hn t ht
  refine ⟨VX,VY,d,R,hdx,hdy,h0,hd,hR,?_⟩
  apply tower_injective
  simpa only [map_mul, tower_atX, tower_atY, map_sum, tower_move_X, map_pow, tower_Y] using h

end Consecutive.Elim
end
end FileElimSum

-- Runs.ElimEuclidean
section FileElimEuclidean
section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {m D n k : ℕ}

theorem fixed_euclidean (B : MvPolynomial Bool F) (hB : B ≠ 0)
    (hX : B.degreeOf false ≤ D) (hY : B.degreeOf true ≤ m)
    (hchar : Function.Injective (fun i : Fin (D+1) => (i.val : F)))
    (hn : (m+1)*D + k ≤ n) (t : F[X]) (ht : t.natDegree ≤ n) :
    ∃ VX VY : F[X], ∃ d : ℕ, ∃ R : Fin (m+1) → F[X],
      VX.natDegree ≤ n-k ∧ VY.natDegree ≤ m-1 ∧ (m = 0 → VY = 0) ∧ d ≤ m ∧
      (∀ j, (R j).natDegree ≤ n + m*D) ∧
      atX (t+VX) * atY (Polynomial.X^m + VY) =
        ∑ j, atX (R j) * X true ^ d * move (j.val : F) 0 B := by
  obtain ⟨PX,PY,Q,hPX,hPY,hdx,hdy,hQ,heq⟩ := fixed_mv B hB hX hY hchar
  obtain ⟨VX,u,hVX,hu,he⟩ := Consecutive.Detect.euclidean (r:=k) hPX (by omega) ht
  obtain ⟨VY,hVY,h0,hp⟩ := Consecutive.Detect.monic_pad hPY hdy
  let d := m - PY.natDegree
  have hx : atY (Polynomial.X : F[X]) = X true := by simp [atY]
  refine ⟨VX,VY,d,fun j => u * Q j,hVX,hVY,h0,Nat.sub_le ..,
    fun j => Polynomial.natDegree_mul_le_of_le hu (hQ j),?_⟩
  rw [he, hp, map_mul, map_mul, map_pow, hx]
  calc
    _ = atX u * X true ^ d * (atX PX * atY PY) := by dsimp [d]; ring
    _ = _ := by
      rw [heq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul]
      ring

end Consecutive.Elim
end
end FileElimEuclidean

-- Runs.ElimPeriodic
section FileElimPeriodic
section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {P : MvPolynomial Bool F} {u v : F} {N : ℕ}

lemma cancel_Y (u : F) (hv : v ≠ 0) (B : MvPolynomial Bool F) :
    along u v (C (-v⁻¹) * X true) B =
      Polynomial.aeval (line 1 (u * -v⁻¹)) (cut false B) := by
  suffices along u v (C (-v⁻¹) * X true) =
      (Polynomial.aeval (line 1 (u * -v⁻¹))).comp (cut (F := F) false) by
    exact DFunLike.congr_fun this B
  apply algHom_ext
  intro i
  cases i
  · simp [along,line,mul_assoc]
  · simp only [along,aeval_X,ite_true,← mul_assoc,← map_mul,mul_neg,
      mul_inv_cancel₀ hv, map_neg, map_one, neg_mul, one_mul,add_neg_cancel]
    simp

lemma cancel_X_zero (hu : u ≠ 0) (B : MvPolynomial Bool F) :
    along u 0 (C (-u⁻¹) * X false) B = atY (cut true B) := by
  suffices along u 0 (C (-u⁻¹) * X false) = atY.comp (cut (F := F) true) by
    exact DFunLike.congr_fun this B
  apply algHom_ext
  intro i
  cases i
  · simp only [along,aeval_X,Bool.false_eq_true,ite_false]
    rw [← mul_assoc, ← map_mul, mul_neg, mul_inv_cancel₀ hu]
    simp
  · simp [along,atY]

lemma period_form (h : move u v P = P) (hv : v ≠ 0) (hd : bideg P < N)
    (hchar : Function.Injective (fun i : Fin N => (i.val : F)))
    {a b : F} (ha : a ≠ 0) (hab : a*u + b*v = 0) :
    ∃ f : F[X], P = Polynomial.aeval (line a b) f := by
  have e : a⁻¹*b = u * -v⁻¹ := by
    apply mul_left_cancel₀ ha
    apply mul_right_cancel₀ hv
    rw [← mul_assoc a a⁻¹, mul_inv_cancel₀ ha, one_mul]
    calc
      _ = -(a*u) := eq_neg_of_add_eq_zero_right hab
      _ = _ := by field_simp
  refine ⟨(cut false P).comp (Polynomial.C a⁻¹ * Polynomial.X), ?_⟩
  have ee : line 1 (u * -v⁻¹) = C a⁻¹ * line a b := by
    simp only [line,← e,mul_add,← mul_assoc,← map_mul,inv_mul_cancel₀ ha]
  rw [Polynomial.aeval_comp,map_mul,Polynomial.aeval_C,algebraMap_eq,Polynomial.aeval_X,← ee,
      ← cancel_Y u hv, invariant_along h hd hchar]

lemma period_X (h : move u 0 P = P) (hx : 0 < P.degreeOf false)
    (hd : bideg P < N) (hchar : Function.Injective (fun i : Fin N => (i.val : F))) :
    u = 0 := by
  by_contra hu
  have he := invariant_along h hd hchar (C (-u⁻¹) * X false)
  rw [cancel_X_zero hu] at he
  have b := eval_degree_le (X true) (cut true P) false
  change degreeOf false (atY (cut true P)) ≤ _ at b
  rw [he,degreeOf_X_of_ne (by decide : false ≠ true),mul_zero] at b
  exact hx.not_ge b

lemma period_Y (h : move 0 v P = P) (hy : 0 < P.degreeOf true)
    (hd : bideg P < N) (hchar : Function.Injective (fun i : Fin N => (i.val : F))) :
    v = 0 := by
  by_contra hv
  obtain ⟨f,hf⟩ := period_form h hv hd hchar (a:=1) (b:=0) one_ne_zero (by simp)
  rw [line_X] at hf
  have b := eval_degree_le (X false) f true
  rw [← hf,degreeOf_X_of_ne (by decide : true ≠ false),mul_zero] at b
  exact hy.not_ge b

lemma period_scale (h : move u v P = P) (hd : bideg P < N)
    (hchar : Function.Injective (fun i : Fin N => (i.val : F))) (z : F) :
    move (z*u) (z*v) P = P := by
  rw [← profile_constant, eval_profile, invariant_along h hd hchar]

lemma period_det {w z : F} (h : move u v P = P) (h' : move w z P = P)
    (hx : 0 < P.degreeOf false) (hd : bideg P < N)
    (hchar : Function.Injective (fun i : Fin N => (i.val : F))) :
    u*z - w*v = 0 := by
  refine period_X (P := P) ?_ hx hd hchar
  have e := congrArg (move (z*u) (z*v)) (period_scale h' hd hchar (-v))
  rw [move_move, period_scale h hd hchar z,
      show z*u + -v*w = u*z-w*v by ring,show z*v + -v*z = 0 by ring] at e
  exact e

end Consecutive.Elim
end
end FileElimPeriodic

-- Runs.ElimDirection
section FileElimDirection
section
namespace Consecutive.Elim

def admissible (A k l : ℕ) (ν : ℤ × ℤ) : Prop :=
  ν.1.natAbs ≤ A ∧ ν.2.natAbs ≤ A ∧ IsCoprime ν.1 ν.2 ∧
  (0 < ν.1 ∨ ν.1 = 0 ∧ ν.2 = 1) ∧
  (ν.1 = 0 ∨ ν.2 = 0 ∨ max k l ≤ A * min k l)

abbrev Direction (A k l : ℕ) := {ν : ℤ × ℤ // admissible A k l ν}

namespace Direction

variable {A k l : ℕ}

noncomputable def toPair : Direction A k l → Fin (2*A+1) × Fin (2*A+1) := fun ν =>
  (⟨(ν.val.1 + A).toNat, by have := ν.property.1; omega⟩,
   ⟨(ν.val.2 + A).toNat, by have := ν.property.2.1; omega⟩)

lemma toPair_injective : Function.Injective (toPair (A:=A) (k:=k) (l:=l)) := by
  rintro ⟨⟨a,b⟩,ha⟩ ⟨⟨c,d⟩,hc⟩ e
  simp only [toPair, Prod.mk.injEq, Fin.mk.injEq] at e
  apply Subtype.ext
  change (a,b) = (c,d)
  rw [Prod.mk.injEq]
  simp only [admissible] at ha hc
  omega

noncomputable instance : Fintype (Direction A k l) := Fintype.ofInjective toPair toPair_injective

lemma card_le : Fintype.card (Direction A k l) ≤ (2*A+1)*(2*A+1) := by
  simpa using Fintype.card_le_of_injective (toPair (A:=A) (k:=k) (l:=l)) toPair_injective

def axisX (hA : 1 ≤ A) : Direction A k l := ⟨(1,0), by simp [admissible,hA]; exact ⟨1,0,by simp⟩⟩
def axisY (hA : 1 ≤ A) : Direction A k l := ⟨(0,1), by simp [admissible,hA]; exact ⟨0,1,by simp⟩⟩

def length (ν : Direction A k l) : ℕ :=
  if ν.val.1 = 0 then l else if ν.val.2 = 0 then k else min k l

noncomputable def form (F : Type*) [Field F] (ν : Direction A k l) : MvPolynomial Bool F :=
  line (ν.val.1 : F) (ν.val.2 : F)

end Direction

abbrev Grid (k l : ℕ) := Fin l × Fin k × Fin (2*l)

def gridShift {k l : ℕ} (j : Grid k l) (b : Bool) : ℤ :=
  if b then (j.1.val:ℤ) - j.2.2.val else -(j.2.1.val:ℤ)

lemma gridShift_bound {k l : ℕ} (j : Grid k l) :
    (gridShift j false).natAbs ≤ k ∧ (gridShift j true).natAbs ≤ 2*l := by
  simp only [gridShift,Bool.false_eq_true,ite_false,ite_true]
  omega

end Consecutive.Elim
end
end FileElimDirection

-- Runs.ElimOrbit
section FileElimOrbit
section
namespace Consecutive.Elim
open MvPolynomial UniqueFactorizationMonoid

variable {F : Type*} [Field F] {P B : MvPolynomial Bool F}

lemma prime_move (u v : F) (hp : Prime P) : Prime (move u v P) := by
  refine ⟨(move_eq_zero _ _ _).not.mpr hp.ne_zero, ?_, ?_⟩
  · intro h
    apply hp.not_isUnit
    simpa using IsUnit.map (move (-u) (-v)) h
  · intro A D h
    have e := map_dvd (move (-u) (-v)) h
    rw [move_move_neg,map_mul] at e
    rcases hp.dvd_or_dvd e with ha|hd
    · left
      simpa [move_move] using map_dvd (move u v) ha
    · right
      simpa [move_move] using map_dvd (move u v) hd

noncomputable def mixed (P : MvPolynomial Bool F) : Prop :=
  0 < degreeOf false P ∧ 0 < degreeOf true P

lemma mixed_degree (P : MvPolynomial Bool F) (h : mixed P) (i : Bool) :
    1 ≤ degreeOf i P := by cases i; exact h.1; exact h.2

open scoped Classical in
lemma mixed_filter (s : Multiset (MvPolynomial Bool F)) (hs : ∀ p ∈ s, Prime p) (i : Bool) :
    (s.filter mixed).card ≤ degreeOf i s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    have hp := hs p (by simp)
    have ht : ∀ q ∈ s, Prime q := fun q hq => hs q (by simp [hq])
    specialize ih ht
    rw [Multiset.prod_cons,degreeOf_mul_eq hp.ne_zero (bideg_prod_ge _ ht).1]
    by_cases hm : mixed p
    · rw [Multiset.filter_cons_of_pos s hm,Multiset.card_cons]
      have hb := mixed_degree p hm i
      omega
    · rw [Multiset.filter_cons_of_neg s hm]
      omega

theorem orbit_labels {A k l : ℕ} (hB : B ≠ 0) (hX : B.degreeOf false ≤ A*k)
    (hY : B.degreeOf true ≤ A*l) (hp : Prime P) (hm : mixed P)
    (hd : ∀ i : Fin k, ∀ j : Fin l, move (i.val:F) (j.val:F) P ∣ B) :
    ∃ f : Fin k → Fin l → Fin (A*min k l), ∀ i j s t, f i j = f s t →
      move ((s.val:F)-i.val) ((t.val:F)-j.val) P = P := by
  classical
  let S := ((factors B).filter mixed).toFinset
  have hS (i : Bool) : S.card ≤ degreeOf i B :=
    (Multiset.toFinset_card_le _).trans
      ((mixed_filter (factors B) prime_of_factor i).trans
        (degree_le_of_dvd i (factors_prod hB).dvd hB))
  have hs : Fintype.card S ≤ A * min k l := by
    rw [Fintype.card_coe,← Nat.mul_min_mul_left]
    exact le_min ((hS false).trans hX) ((hS true).trans hY)
  have sel (i : Fin k) (j : Fin l) :
      ∃ p : S, Associated (move (i.val:F) (j.val:F) P) p.val := by
    obtain ⟨p,hp',a⟩ := factor_associated hB (prime_move _ _ hp) (hd i j)
    have hne := (prime_of_factor p hp').ne_zero
    have hm' (b : Bool) : 1 ≤ degreeOf b p := by
      apply le_trans _ (degree_le_of_dvd b a.dvd hne)
      rw [move_degree]
      exact mixed_degree P hm b
    exact ⟨⟨p,Multiset.mem_toFinset.mpr
      (Multiset.mem_filter.mpr ⟨hp',hm' false,hm' true⟩)⟩,a⟩
  choose g hg using sel
  refine ⟨fun i j => Fin.castLE hs ((Fintype.equivFin S) (g i j)),?_⟩
  intro i j s t he
  have eq := (Fintype.equivFin S).injective (Fin.castLE_injective hs he)
  apply associated_move_sub
  exact (hg i j).trans (by rw [eq]; exact (hg s t).symm)

end Consecutive.Elim
end
end FileElimOrbit

-- Runs.ElimNodes
section FileElimNodes
section
namespace Consecutive.Elim

variable {F : Type*} [Field F] {M N : ℕ}

lemma nodes_mono (hn : M ≤ N)
    (h : Function.Injective (fun i : Fin N => (i.val : F))) :
    Function.Injective (fun i : Fin M => (i.val : F)) := by
  exact h.comp (Fin.castLE_injective hn)

lemma cast_short {u : ℤ} (hu : u.natAbs < N)
    (h : Function.Injective (fun i : Fin N => (i.val : F))) (hz : (u : F) = 0) : u = 0 := by
  have h0 : (u.natAbs : F) = 0 := by
    rcases Int.natAbs_eq u with e|e
    · rw [e,Int.cast_natCast] at hz
      exact hz
    · rw [e,Int.cast_neg,Int.cast_natCast,neg_eq_zero] at hz
      exact hz
  have hi : (⟨u.natAbs,hu⟩ : Fin N) = ⟨0,by omega⟩ := h (by simpa using h0)
  simpa using congrArg Fin.val hi

lemma determinant_bound {u v w z : ℤ} {k l : ℕ}
    (hu : u.natAbs ≤ k) (hv : v.natAbs ≤ l) (hw : w.natAbs ≤ k) (hz : z.natAbs ≤ l) :
    (u*z-w*v).natAbs ≤ 2*k*l := by
  rw [mul_assoc, two_mul]
  apply (Int.natAbs_sub_le _ _).trans
  rw [Int.natAbs_mul, Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul hu hz) (Nat.mul_le_mul hw hv)

lemma short_normal {u v w z : ℤ} {A : ℕ}
    (hu : u ≠ 0) (hv : v ≠ 0) (hz : z ≠ 0)
    (hu' : u.natAbs ≤ A) (hz' : z.natAbs ≤ A) (he : u*z-w*v = 0) :
    ∃ a b : ℤ, 0 < a ∧ b ≠ 0 ∧ a.natAbs ≤ A ∧ b.natAbs ≤ A ∧
      IsCoprime a b ∧ a*u + b*v = 0 := by
  have hg := Int.gcd_pos_of_ne_zero_left (-u) hv
  obtain ⟨a,b,hab,hv',hu''⟩ := Int.exists_gcd_one hg
  have hc := Int.isCoprime_iff_gcd_eq_one.mpr hab
  let g := (v.gcd (-u) : ℤ)
  have hgn : g ≠ 0 := by unfold g; omega
  change v = a*g at hv'
  change -u = b*g at hu''
  have ha : a ≠ 0 := fun h => hv (hv'.trans (by rw [h,zero_mul]))
  have hb : b ≠ 0 := fun h => hu (neg_eq_zero.mp (hu''.trans (by rw [h,zero_mul])))
  have h1 : a*u + b*v = 0 := by
    rw [hv',← neg_neg u,hu'']
    ring
  have h2 : a*w+b*z = 0 := by
    apply mul_right_cancel₀ hgn
    rw [zero_mul]
    calc
      _ = w*(a*g) + z*(b*g) := by ring
      _ = 0 := by rw [← hv',← hu'']; linarith
  have hza : a ∣ z := hc.dvd_of_dvd_mul_left (show a ∣ b*z from
    ⟨-w,by rw [mul_neg]; exact eq_neg_of_add_eq_zero_right h2⟩)
  have hub : b ∣ u := ⟨-g,by rw [mul_neg,← hu'',neg_neg]⟩
  have ha' := (Int.natAbs_le_of_dvd_ne_zero hza hz).trans hz'
  have hb' := (Int.natAbs_le_of_dvd_ne_zero hub hu).trans hu'
  rcases lt_or_gt_of_ne ha with h|h
  · exact ⟨-a,-b,by omega,neg_ne_zero.mpr hb,by simpa,by simpa,hc.neg_left.neg_right,
      by rw [neg_mul,neg_mul,← neg_add,h1,neg_zero]⟩
  · exact ⟨a,b,h,hb,ha',hb',hc,h1⟩

end Consecutive.Elim
end
end FileElimNodes

-- Runs.ElimStrip
section FileElimStrip
section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {P B : MvPolynomial Bool F}
variable {k l N M A d e : ℕ}

lemma strip_collision (hm : mixed P)
    (hd : bideg P < N) (hk : k ≤ N) (hl : l ≤ N)
    (hchar : Function.Injective (fun i : Fin N => (i.val : F)))
    (f : Fin k → Fin l → Fin M) (horb : ∀ i j s t, f i j = f s t →
      move ((s.val:F)-i.val) ((t.val:F)-j.val) P = P)
    (hu : d ≤ k) (hv : e ≤ l) (hsize : M < d*e) :
    ∃ u v : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ u.natAbs < d ∧ v.natAbs < e ∧
      move (u : F) (v : F) P = P := by
  let g (s : Fin d × Fin e) := f (Fin.castLE hu s.1) (Fin.castLE hv s.2)
  obtain ⟨⟨i,j⟩,⟨s,t⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simpa using hsize)
  let u := (s.val:ℤ) - i.val
  let v := (t.val:ℤ) - j.val
  have h1 : u.natAbs < d := by dsimp [u]; omega
  have h2 : v.natAbs < e := by dsimp [v]; omega
  have hp : move (u:F) (v:F) P = P := by
    simp only [u,v,Int.cast_sub,Int.cast_natCast]
    exact horb (Fin.castLE hu i) (Fin.castLE hv j) (Fin.castLE hu s) (Fin.castLE hv t) he
  have hne' : ¬ (u = 0 ∧ v = 0) := by
    rintro ⟨h,h'⟩
    apply hne
    dsimp [u] at h
    dsimp [v] at h'
    simp only [Prod.mk.injEq, Fin.ext_iff]
    omega
  refine ⟨u,v,?_,?_,h1,h2,hp⟩
  · intro h
    rw [h,Int.cast_zero] at hp
    exact hne' ⟨h,cast_short (by omega) hchar (period_Y hp hm.2 hd hchar)⟩
  · intro h
    rw [h,Int.cast_zero] at hp
    exact hne' ⟨cast_short (by omega) hchar (period_X hp hm.1 hd hchar),h⟩

theorem mixed_form (hm : mixed P) (hA : A < k) (hA' : A < l)
    (hd : bideg P < N) (hk : k ≤ N) (hl : l ≤ N) (hdet : 2*k*l < N)
    (hchar : Function.Injective (fun i : Fin N => (i.val : F)))
    (f : Fin k → Fin l → Fin (A*min k l)) (horb : ∀ i j s t, f i j = f s t →
      move ((s.val:F)-i.val) ((t.val:F)-j.val) P = P) :
    ∃ ν : Direction A k l, ∃ q : F[X], P = Polynomial.aeval (Direction.form F ν) q := by
  have hcomp : max k l ≤ A * min k l := by
    apply max_le
    · by_contra! h
      obtain ⟨u,v,_,hv,_,hv',_⟩ := strip_collision hm hd hk hl hchar f horb
        (le_refl k) (by omega : 1 ≤ l) (by simpa using h)
      omega
    · by_contra! h
      obtain ⟨u,v,hu,_,hu',_,_⟩ := strip_collision hm hd hk hl hchar f horb
        (by omega : 1 ≤ k) (le_refl l) (by simpa using h)
      omega
  have h1 : A * min k l < (A+1) * l := by
    rw [add_mul,one_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left A (min_le_right _ _)) (by omega)
  have h2 : A * min k l < k * (A+1) := by
    rw [mul_comm k,add_mul,one_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left A (min_le_left _ _)) (by omega)
  obtain ⟨u,v,hu,hv,hu',hv',h⟩ := strip_collision hm hd hk hl hchar f horb
    (Nat.succ_le_of_lt hA) (le_refl l) h1
  obtain ⟨w,z,_,hz,hw',hz',h'⟩ := strip_collision hm hd hk hl hchar f horb
    (le_refl k) (Nat.succ_le_of_lt hA') h2
  have he : u*z - w*v = 0 := by
    apply cast_short ((determinant_bound (by omega : u.natAbs ≤ k) hv'.le hw'.le
      (by omega : z.natAbs ≤ l)).trans_lt hdet) hchar
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul]
    exact period_det h h' hm.1 hd hchar
  obtain ⟨a,b,ha,hb,ha',hb',hab,hp⟩ := short_normal hu hv hz
    (Nat.le_of_lt_succ hu') (Nat.le_of_lt_succ hz') he
  let ν : Direction A k l :=
    ⟨(a,b),ha',hb',hab,Or.inl ha,Or.inr (Or.inr hcomp)⟩
  refine ⟨ν,period_form h (fun hv0 => hv (cast_short (hv'.trans_le hl) hchar hv0))
    hd hchar (fun ha0 => ha.ne' (cast_short (ha'.trans_lt (hA.trans_le hk)) hchar ha0)) ?_⟩
  change (a:F)*u + (b:F)*v = 0
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_zero] using congrArg (Int.cast : ℤ → F) hp

end Consecutive.Elim
end
end FileElimStrip

-- Runs.ElimClassify
section FileElimClassify
section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {P B : MvPolynomial Bool F} {A k l N : ℕ}

lemma axis_form (i : Bool) (h : P.degreeOf (!i) = 0) :
    P = Polynomial.aeval (X i) (cut i P) := by
  rw [P.as_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have h0 := Nat.eq_zero_of_le_zero ((le_degreeOf_of_mem_support (!i) hd).trans h.le)
  rw [cut,aeval_monomial,Finsupp.prod_fintype, Fintype.prod_bool,
    Polynomial.algebraMap_eq,monomial_eq]
  · rw [Finsupp.prod_fintype,Fintype.prod_bool]
    · cases i <;> simp_all [algebraMap_eq]
    · simp
  · simp

theorem prime_form (hA : 1 ≤ A) (hak : A < k) (hal : A < l)
    (hB : B ≠ 0) (hX : B.degreeOf false ≤ A*k) (hY : B.degreeOf true ≤ A*l)
    (hk : k ≤ N) (hl : l ≤ N) (hdet : 2*k*l < N) (hd : A*k + A*l < N)
    (hchar : Function.Injective (fun i : Fin N => (i.val : F)))
    (hp : Prime P) (h : ∀ i : Fin k, ∀ j : Fin l, move (i.val:F) (j.val:F) P ∣ B) :
    ∃ ν : Direction A k l, ∃ q : F[X], P = Polynomial.aeval (Direction.form F ν) q := by
  by_cases hx : degreeOf false P = 0
  · refine ⟨Direction.axisY hA,cut true P,?_⟩
    simpa [Direction.form,Direction.axisY] using axis_form true (P := P) hx
  by_cases hy : degreeOf true P = 0
  · refine ⟨Direction.axisX hA,cut false P,?_⟩
    simpa [Direction.form,Direction.axisX] using axis_form false (P := P) hy
  have hm : mixed P := ⟨Nat.pos_of_ne_zero hx, Nat.pos_of_ne_zero hy⟩
  have hdiv : P ∣ B := by simpa using h ⟨0,by omega⟩ ⟨0,by omega⟩
  have hb : bideg P < N := (bideg_le_of_dvd hdiv hB).trans_lt
    ((Nat.add_le_add hX hY).trans_lt hd)
  obtain ⟨f,hf⟩ := orbit_labels hB hX hY hp hm h
  exact mixed_form hm hak hal hb hk hl hdet hchar f hf

end Consecutive.Elim
end
end FileElimClassify

-- Runs.ElimProduct
section FileElimProduct
section
namespace Consecutive.Elim
open MvPolynomial UniqueFactorizationMonoid
open scoped Polynomial

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι]

lemma insert_factor (L : ι → MvPolynomial Bool F) (q : ι → F[X])
    (hq : ∀ i, (q i).Monic) (j : ι) (r : F[X]) (hr : r.Monic) :
    ∃ Q : ι → F[X], (∀ i, (Q i).Monic) ∧ Q j = r * q j ∧ (∀ i, i ≠ j → Q i = q i) ∧
      (∏ i, Polynomial.aeval (L i) (Q i)) =
        Polynomial.aeval (L j) r * ∏ i, Polynomial.aeval (L i) (q i) := by
  classical
  refine ⟨fun i => (if j = i then r else 1) * q i, fun i => ?_, by simp, ?_, ?_⟩
  · exact Polynomial.Monic.mul (by split; exact hr; exact Polynomial.monic_one) (hq i)
  · intro i hi
    simp [hi.symm]
  · simp only [map_mul,apply_ite,map_one, Finset.prod_mul_distrib,Fintype.prod_ite_eq]

lemma normalize_eval (L : MvPolynomial Bool F) (q : F[X]) (h : Polynomial.aeval L q ≠ 0) :
    ∃ r : F[X], r.Monic ∧ Associated (Polynomial.aeval L q) (Polynomial.aeval L r) := by
  have hq : q ≠ 0 := by intro e; exact h (by rw [e,map_zero])
  let v := q.leadingCoeff⁻¹
  have hu : IsUnit (Polynomial.aeval L (Polynomial.C v)) :=
    IsUnit.map (Polynomial.aeval L) (IsUnit.map Polynomial.C (isUnit_iff_ne_zero.mpr
      (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hq))))
  refine ⟨q * Polynomial.C v, Polynomial.monic_mul_leadingCoeff_inv hq, ?_⟩
  rw [map_mul]
  exact ⟨hu.unit,rfl⟩

lemma group_factors (L : ι → MvPolynomial Bool F) (s : Multiset (MvPolynomial Bool F))
    (hs : ∀ p ∈ s, p ≠ 0 ∧ ∃ i, ∃ q : F[X], p = Polynomial.aeval (L i) q) :
    ∃ Q : ι → F[X], (∀ i, (Q i).Monic) ∧
      Associated s.prod (∏ i, Polynomial.aeval (L i) (Q i)) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => Polynomial.monic_one, by simp⟩
  | cons p s ih =>
    obtain ⟨Q,hQ,e⟩ := ih (fun t ht => hs t (by simp [ht]))
    obtain ⟨hp,i,q,hq⟩ := hs p (by simp)
    obtain ⟨r,hr,ha⟩ := normalize_eval (L i) q (hq ▸ hp)
    obtain ⟨W,hW,_,_,he⟩ := insert_factor L Q hQ i r hr
    exact ⟨W,hW,by rw [Multiset.prod_cons,he,hq]; exact ha.mul_mul e⟩

theorem decompose (L : ι → MvPolynomial Bool F) {G : MvPolynomial Bool F}
    (hg : G ≠ 0) (h : ∀ p, Prime p → p ∣ G → ∃ i, ∃ q : F[X], p = Polynomial.aeval (L i) q) :
    ∃ Q : ι → F[X], (∀ i, (Q i).Monic) ∧
      Associated G (∏ i, Polynomial.aeval (L i) (Q i)) := by
  obtain ⟨Q,hQ,e⟩ := group_factors L (factors G)
    (fun p hp => ⟨(prime_of_factor p hp).ne_zero,
      h p (prime_of_factor p hp) (dvd_of_mem_factors hp)⟩)
  exact ⟨Q,hQ,(factors_prod hg).symm.trans e⟩

end Consecutive.Elim
end
end FileElimProduct

-- Runs.ElimSplit
section FileElimSplit
section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {B G : MvPolynomial Bool F} {A k l N : ℕ}

namespace Direction

lemma degree_le (ν : Direction A k l) (q : F[X])
    (hB : B ≠ 0) (hX : B.degreeOf false ≤ A*k) (hY : B.degreeOf true ≤ A*l)
    (hd : Polynomial.aeval (form F ν) q ∣ B)
    (hA : A < N) (hchar : Function.Injective (fun i : Fin N => (i.val : F))) :
    q.natDegree ≤ A * ν.length := by
  have hx (he : ν.val.1 ≠ 0) : q.natDegree ≤ A*k := by
    have ha : (ν.val.1:F) ≠ 0 :=
      fun hz => he (cast_short (ν.property.1.trans_lt hA) hchar hz)
    rw [← degree_line (ν.val.1:F) (ν.val.2:F) false ha]
    exact (degree_le_of_dvd false hd hB).trans hX
  have hy (he : ν.val.2 ≠ 0) : q.natDegree ≤ A*l := by
    have hb : (ν.val.2:F) ≠ 0 :=
      fun hz => he (cast_short (ν.property.2.1.trans_lt hA) hchar hz)
    rw [← degree_line (ν.val.1:F) (ν.val.2:F) true hb]
    exact (degree_le_of_dvd true hd hB).trans hY
  unfold length
  split
  · apply hy
    have := ν.property.2.2.2.1
    omega
  · next h =>
    split
    · exact hx h
    · next h' =>
      rw [← Nat.mul_min_mul_left]
      exact le_min (hx h) (hy h')

@[simp] lemma length_axisX (hA : 1 ≤ A) :
    (axisX (k:=k) (l:=l) hA).length = k := by simp [length,axisX]

@[simp] lemma length_axisY (hA : 1 ≤ A) :
    (axisY (k:=k) (l:=l) hA).length = l := by simp [length,axisY]

@[simp] lemma form_axisX (hA : 1 ≤ A) :
    form F (axisX (k:=k) (l:=l) hA) = X false := by simp [form,axisX]

@[simp] lemma form_axisY (hA : 1 ≤ A) :
    form F (axisY (k:=k) (l:=l) hA) = X true := by simp [form,axisY]

end Direction

theorem split_directions (hA : 1 ≤ A) (hak : A < k) (hal : A < l)
    (hB : B ≠ 0) (hX : B.degreeOf false ≤ A*k) (hY : B.degreeOf true ≤ A*l)
    (hk : k ≤ N) (hl : l ≤ N) (hdet : 2*k*l < N) (hd : A*k + A*l < N)
    (hchar : Function.Injective (fun i : Fin N => (i.val : F)))
    (h : ∀ i : Fin k, ∀ j : Fin l, move (i.val:F) (j.val:F) G ∣ B) :
    ∃ Q : Direction A k l → F[X], (∀ ν, (Q ν).Monic) ∧
      (∀ ν, (Q ν).natDegree ≤ A*ν.length) ∧
      Associated G (∏ ν, Polynomial.aeval (Direction.form F ν) (Q ν)) := by
  have hg : G ∣ B := by simpa using h ⟨0,by omega⟩ ⟨0,by omega⟩
  have hn : G ≠ 0 := by intro hz; rw [hz, zero_dvd_iff] at hg; exact hB hg
  obtain ⟨Q,hQ,he⟩ := decompose (Direction.form (A:=A) (k:=k) (l:=l) F) hn
    (fun p hp hp' => prime_form hA hak hal hB hX hY hk hl hdet hd hchar hp
      (fun i j => (map_dvd (move (i.val:F) (j.val:F)) hp').trans (h i j)))
  refine ⟨Q,hQ,fun ν => ?_,he⟩
  apply Direction.degree_le ν _ hB hX hY _ (hak.trans_le hk) hchar
  exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ ν)).trans (he.symm.dvd.trans hg)

theorem insert_residual (hA : 1 ≤ A) (Q : Direction A k l → F[X])
    (hQ : ∀ ν, (Q ν).Monic) (hd : ∀ ν, (Q ν).natDegree ≤ A*ν.length)
    (R : F[X]) (hr : R.Monic) (hrd : R.natDegree ≤ 2*A*A*k) :
    ∃ P : Direction A k l → F[X], (∀ ν, (P ν).Monic) ∧
      (∀ ν, (P ν).natDegree ≤ (2*A*A + A)*ν.length) ∧
      (∏ ν, Polynomial.aeval (Direction.form F ν) (P ν)) =
        atX R * ∏ ν, Polynomial.aeval (Direction.form F ν) (Q ν) := by
  obtain ⟨P,hP,hx,he,hprod⟩ := insert_factor (Direction.form F) Q hQ (Direction.axisX hA) R hr
  refine ⟨P,hP,fun ν => ?_,by simpa [atX] using hprod⟩
  by_cases hv : ν = Direction.axisX hA
  · subst ν
    rw [hx,add_mul,Direction.length_axisX]
    exact Polynomial.natDegree_mul_le_of_le hrd (by simpa using hd (Direction.axisX hA))
  · rw [he ν hv]
    exact (hd ν).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

end Consecutive.Elim
end
end FileElimSplit

-- Runs.ElimGCD
section FileElimGCD
section
namespace Consecutive.Elim
open MvPolynomial

variable {F : Type*} [Field F] {B G : MvPolynomial Bool F} {k l : ℕ}

abbrev Core (k l : ℕ) := Fin k × Fin (2*l)

noncomputable def reflected (B : MvPolynomial Bool F) (j : Core k l) : MvPolynomial Bool F :=
  move (-(j.1.val : F)) (-(j.2.val : F)) B

lemma reflected_ne (hB : B ≠ 0) (j : Core k l) : reflected B j ≠ 0 := by
  simp [reflected,hB]

theorem clear_grid (hB : B ≠ 0) (hk : 0 < k) (hl : 0 < l) :
    ∃ g G : MvPolynomial Bool F, ∃ D : Core k l → MvPolynomial Bool F,
      (∀ j, reflected B j = g * D j) ∧
      (∀ u, (∀ j, u ∣ D j) → IsUnit u) ∧
      (∀ v : Fin l, move 0 (v.val:F) g ∣ G) ∧
      (∀ i : Fin k, ∀ j : Fin l, move (i.val:F) (j.val:F) G ∣ B) := by
  classical
  let := Classical.arbitrary (NormalizedGCDMonoid (MvPolynomial Bool F))
  let g := Finset.univ.gcd (reflected (k:=k) (l:=l) B)
  let G := Finset.univ.lcm (fun v : Fin l => move 0 (v.val:F) g)
  have hg (j : Core k l) : g ∣ reflected B j := Finset.gcd_dvd (Finset.mem_univ _)
  choose D hD using hg
  have hne : g ≠ 0 := by
    let j : Core k l := (⟨0,hk⟩,⟨0,by omega⟩)
    exact left_ne_zero_of_mul (show g * D j ≠ 0 by rw [← hD]; exact reflected_ne hB _)
  refine ⟨g,G,D,hD,?_,fun v => Finset.dvd_lcm (Finset.mem_univ _),?_⟩
  · intro u hd
    have h : g*u ∣ g := by
      refine Finset.dvd_gcd ?_
      intro j _
      rw [hD]
      exact mul_dvd_mul_left _ (hd j)
    exact isUnit_iff_dvd_one.mpr ((mul_dvd_mul_iff_left hne).mp (by simpa using h))
  · intro i j
    have h : G ∣ move (-(i.val:F)) (-(j.val:F)) B := by
      apply Finset.lcm_dvd
      intro v _
      let t : Core k l := (i,⟨j.val+v.val,by omega⟩)
      have ht := map_dvd (move (0:F) (v.val:F)) (show g ∣ reflected B t from ⟨D t,hD t⟩)
      simp only [t,reflected,move_move,Nat.cast_add,zero_add] at ht
      rwa [show (v.val:F) + -(j.val + (v.val:F)) = -(j.val:F) by ring] at ht
    simpa [move_move] using map_dvd (move (i.val:F) (j.val:F)) h

lemma core_degree {g : MvPolynomial Bool F} {D : Core k l → MvPolynomial Bool F}
    (hB : B ≠ 0) (hD : ∀ j, reflected B j = g * D j) (i : Bool) (j : Core k l) :
    (D j).degreeOf i = B.degreeOf i - g.degreeOf i := by
  have hn : g * D j ≠ 0 := by rw [← hD]; exact reflected_ne hB _
  have e := degreeOf_mul_eq (n:=i) (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
  rw [← hD,reflected, move_degree] at e
  omega

lemma core_ne {g : MvPolynomial Bool F} {D : Core k l → MvPolynomial Bool F}
    (hB : B ≠ 0) (hD : ∀ j, reflected B j = g * D j) (j : Core k l) : D j ≠ 0 :=
  right_ne_zero_of_mul (show g * D j ≠ 0 by rw [← hD]; exact reflected_ne hB _)

lemma shifted_core (B : MvPolynomial Bool F) (v : Fin l) (j : Core k l) :
    move 0 (v.val:F) (reflected B j) =
      move (gridShift (v,j) false : F) (gridShift (v,j) true : F) B := by
  simp [reflected,move_move,gridShift,sub_eq_add_neg]

end Consecutive.Elim
end
end FileElimGCD

-- Runs.ElimJoin
section FileElimJoin
section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {A k l a b d : ℕ} {B G g : MvPolynomial Bool F}

theorem clear_residual {D : Core k l → MvPolynomial Bool F}
    (hB : B ≠ 0) (hX : B.degreeOf false ≤ A*k) (hY : B.degreeOf true ≤ A*l)
    (hD : ∀ j, reflected B j = g*D j) (hG : G ∣ B)
    (h : ∀ v : Fin l, move 0 (v.val:F) g ∣ G)
    (R : F[X]) (U : Fin l → Core k l → MvPolynomial Bool F)
    (hU : ∀ i j, U i j ∈ rect F a b)
    (he : atX R = ∑ i, ∑ j, U i j * move 0 (i.val : F) (D j)) :
    ∃ Q : Grid k l → MvPolynomial Bool F, (∀ j, Q j ∈ rect F (a+A*k) (b+A*l)) ∧
      atX R * G =
        ∑ j, Q j * move (gridShift j false : F) (gridShift j true : F) B := by
  choose T hT using h
  have htd (v : Fin l) : T v ∣ B := by
    apply dvd_trans _ hG
    rw [hT v]
    exact dvd_mul_left _ _
  have ht (v : Fin l) : T v ∈ rect F (A*k) (A*l) :=
    mem_rect.mpr ⟨(degree_le_of_dvd false (htd v) hB).trans hX,
      (degree_le_of_dvd true (htd v) hB).trans hY⟩
  refine ⟨fun j => U j.1 j.2 * T j.1, fun j => rect_mul (hU _ _) (ht _), ?_⟩
  rw [he, Finset.sum_mul,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← shifted_core,hD,map_mul,hT i]
  ring

lemma residual_degree (ha : a ≤ A*k) (hb : b ≤ A*l) :
    2*a*b/l ≤ 2*A*A*k := by
  apply Nat.div_le_of_le_mul
  calc
    _ ≤ 2*(A*k)*(A*l) := Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
    _ = _ := by ring

theorem residual_grid {N : ℕ} {D : Core k l → MvPolynomial Bool F}
    (hB : B ≠ 0) (hX : B.degreeOf false ≤ A*k) (hY : B.degreeOf true ≤ A*l)
    (hk : 0 < k) (hl : 0 < l) (hln : l ≤ N) (hcard : A*k + A*l < N)
    (hchar : Function.Injective (fun i : Fin N => (i.val : F)))
    (hD : ∀ j, reflected B j = g*D j) (hcop : ∀ u, (∀ j, u ∣ D j) → IsUnit u)
    (hG : G ∣ B) (h : ∀ v : Fin l, move 0 (v.val:F) g ∣ G) :
    ∃ R : F[X], ∃ Q : Grid k l → MvPolynomial Bool F,
      R.Monic ∧ R.natDegree ≤ 2*A*A*k ∧
      (∀ j, (Q j).degreeOf false ≤ (2*A*A + 2*A)*k) ∧
      (∀ j, (Q j).degreeOf true ≤ (2*A+1)*l) ∧
      atX R * G = ∑ j, Q j * move (gridShift j false : F) (gridShift j true : F) B := by
  let j₀ : Core k l := (⟨0,hk⟩,⟨0,by omega⟩)
  let a := B.degreeOf false - g.degreeOf false
  let b := B.degreeOf true - g.degreeOf true
  have ha : a ≤ A*k := (Nat.sub_le _ _).trans hX
  have hb : b ≤ A*l := (Nat.sub_le _ _).trans hY
  obtain ⟨R,U,hR,hd,hU,he⟩ := residual D j₀ (core_ne hB hD j₀) (core_degree hB hD false)
    (core_degree hB hD true) hcop hl (nodes_mono hln hchar)
    ((Nat.add_le_add ha hb).trans_lt hcard) hchar
  obtain ⟨Q,hQ,heq⟩ := clear_residual hB hX hY hD hG h R U hU he
  have hres := residual_degree ha hb
  refine ⟨R,Q,hR,hd.trans hres,fun j => ?_,fun j => ?_,heq⟩
  · apply (mem_rect.mp (hQ j)).1.trans
    change a + 2*a*b/l + A*k ≤ _
    rw [add_mul, mul_assoc 2 A k, two_mul (A*k)]
    omega
  · apply (mem_rect.mp (hQ j)).2.trans
    change b + (l-1) + A*l ≤ _
    rw [add_mul,one_mul,mul_assoc 2 A l,two_mul]
    omega

end Consecutive.Elim
end
end FileElimJoin

-- Runs.ElimGeneral
section FileElimGeneral
section
namespace Consecutive.Elim
open MvPolynomial
open scoped Polynomial

variable {F : Type*} [Field F] {A k l : ℕ}

theorem general (hA : 1 ≤ A) (hak : A < k) (hal : A < l)
    (B : MvPolynomial Bool F) (hB : B ≠ 0)
    (hX : B.degreeOf false ≤ A*k) (hY : B.degreeOf true ≤ A*l)
    (hchar : Function.Injective
      (fun i : Fin (2*k*l + A*k + A*l + k + l + 1) => (i.val : F))) :
    ∃ P : Direction A k l → F[X], ∃ Q : Grid k l → MvPolynomial Bool F,
      (∀ ν, (P ν).Monic) ∧ (∀ ν, (P ν).natDegree ≤ (2*A*A+A)*ν.length) ∧
      (∀ j, (Q j).degreeOf false ≤ (2*A*A+2*A)*k) ∧
      (∀ j, (Q j).degreeOf true ≤ (2*A+1)*l) ∧
      (∏ ν, Polynomial.aeval (Direction.form F ν) (P ν)) =
        ∑ j, Q j * move (gridShift j false : F) (gridShift j true : F) B := by
  let N := 2*k*l + A*k + A*l + k + l + 1
  have hk : 0 < k := by omega
  have hl : 0 < l := by omega
  have hnk : k ≤ N := by unfold N; omega
  have hnl : l ≤ N := by unfold N; omega
  have hdet : 2*k*l < N := by unfold N; omega
  have hcard : A*k + A*l < N := by unfold N; omega
  obtain ⟨g,G,D,hD,hcop,hg,hG⟩ := clear_grid hB hk hl
  obtain ⟨U,hU,hd,he⟩ := split_directions hA hak hal hB hX hY hnk hnl hdet hcard hchar hG
  have hGb : G ∣ B := by simpa using hG ⟨0,hk⟩ ⟨0,hl⟩
  obtain ⟨R,Q,hR,hRd,hQx,hQy,hrep⟩ :=
    residual_grid hB hX hY hk hl hnl hcard hchar hD hcop
      (he.symm.dvd.trans hGb) (fun v => (hg v).trans he.dvd)
  obtain ⟨P,hP,hPd,hprod⟩ := insert_residual hA U hU hd R hR hRd
  exact ⟨P,Q,hP,hPd,hQx,hQy,hprod.trans hrep⟩

end Consecutive.Elim
end
end FileElimGeneral

-- Runs.ElimGeometry
section FileElimGeometry
section
namespace Consecutive.Elim.Direction
open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {A k l : ℕ}

lemma single_degree_X (F : Type*) [Field F] (ν : Direction A k l) :
    ν.length * degreeOf false (form F ν) ≤ k := by
  by_cases h : ν.val.1 = 0
  · have e : degreeOf false (form F ν) = 0 := by
      simp only [form,line,h,Int.cast_zero,map_zero,zero_mul,zero_add]
      exact Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans
        (degreeOf_X_of_ne (by decide : false ≠ true)).le)
    simp [e]
  · have hl : ν.length ≤ k := by unfold length; rw [ite_eq_right h]; split <;> omega
    exact (Nat.mul_le_mul_left _ (line_degree_le _ _ false)).trans (by simpa using hl)

lemma degree_sum_X (F : Type*) [Field F] (U : ℕ) :
    (∑ ν : Direction A k l, U * ν.length * degreeOf false (form F ν)) ≤
      (2*A+1)*(2*A+1)*U*k := by
  calc
    _ ≤ ∑ _ : Direction A k l, U*k := by
      apply Finset.sum_le_sum
      intro ν _
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (single_degree_X F ν)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_le)

lemma single_degree_Y (F : Type*) [Field F] (ν : Direction A k l) :
    ν.length * degreeOf true (form F ν) ≤ l := by
  by_cases h : ν.val.2 = 0
  · have e : degreeOf true (form F ν) = 0 := by
      simp only [form,line,h,Int.cast_zero,map_zero,zero_mul,add_zero]
      exact Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans
        (degreeOf_X_of_ne (by decide : true ≠ false)).le)
    simp [e]
  · have hl : ν.length ≤ l := by unfold length; rw [ite_eq_right h]; split <;> omega
    exact (Nat.mul_le_mul_left _ (line_degree_le _ _ true)).trans (by simpa using hl)

lemma degree_sum_Y (F : Type*) [Field F] (U : ℕ) :
    (∑ ν : Direction A k l, U * ν.length * degreeOf true (form F ν)) ≤
      (2*A+1)*(2*A+1)*U*l := by
  calc
    _ ≤ ∑ _ : Direction A k l, U*l := by
      apply Finset.sum_le_sum
      intro ν _
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (single_degree_Y F ν)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ card_le)

noncomputable def cost (ν : Direction A k l) (wx wy : ℝ) : ℝ :=
  if ν.val.1 = 0 then wy else if ν.val.2 = 0 then wx else max wx wy

lemma cost_nonneg (ν : Direction A k l) {wx wy : ℝ} (hx : 0 ≤ wx) (hy : 0 ≤ wy) :
    0 ≤ ν.cost wx wy := by
  unfold cost
  split
  · exact hy
  · split
    · exact hx
    · exact hx.trans (le_max_left _ _)

lemma form_deg (F : Type*) [Field F] (ν : Direction A k l) (wx wy : ℝ) :
    Deg (fun i : Bool => if i then wy else wx) (ν.cost wx wy) (form F ν) := by
  unfold cost form line
  split
  · next h =>
    rw [h,Int.cast_zero,map_zero,zero_mul,zero_add]
    exact Deg.C_mul (Deg.X le_rfl) _
  · split
    · next h =>
      rw [h,Int.cast_zero,map_zero,zero_mul,add_zero]
      exact Deg.C_mul (Deg.X le_rfl) _
    · exact Deg.add (Deg.C_mul (Deg.X (le_max_left wx wy)) _)
        (Deg.C_mul (Deg.X (le_max_right wx wy)) _)

lemma length_cost (ν : Direction A k l) {wx wy c C : ℝ} (hx : 0 ≤ wx) (hy : 0 ≤ wy)
    (hxl : c ≤ k*wx) (hxu : k*wx ≤ C) (hyl : c ≤ l*wy) (hyu : l*wy ≤ C) :
    c ≤ ν.length * ν.cost wx wy ∧ ν.length * ν.cost wx wy ≤ C := by
  unfold length cost
  split
  · exact ⟨hyl,hyu⟩
  · split
    · exact ⟨hxl,hxu⟩
    · constructor
      · rcases le_total k l with h | h
        · rw [min_eq_left h]
          exact hxl.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
        · rw [min_eq_right h]
          exact hyl.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      · rcases le_total wx wy with h | h
        · rw [max_eq_right h]
          exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hy).trans hyu
        · rw [max_eq_left h]
          exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) hx).trans hxu

end Consecutive.Elim.Direction
end
end FileElimGeometry
