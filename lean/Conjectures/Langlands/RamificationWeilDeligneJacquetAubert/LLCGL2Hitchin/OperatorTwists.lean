
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.NormalParameters
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.LLCResidueConverse
import Mathlib.Data.Nat.GCD.Basic


/-! Scalar twist on operators and a converse on isomorphism classes.
Gauss coefficients in the converse are finite-field sums. -/


noncomputable section
open Polynomial Module
namespace LanglandsGaloisGeo.LLCGL2Hitchin

open DepthZero
namespace WD.Datum

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {q : ℕ}

lemma scale_split {f : End K V} (h : Diagonalizable f) (a : K) :
    Diagonalizable (a • f) := by
  obtain ⟨v, w, r, s, hi, hv, hw⟩ := h
  exact ⟨v, w, a*r, a*s, hi, by simp [hv, smul_smul], by simp [hw, smul_smul]⟩

theorem tame_power (x : Tame q K) : x.2.val.val ^ q = x.2.val.val :=
  (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val x.2.prop)

def tensor (D : Datum K V q) (x : Tame q K) : Datum K V q where
  dim := D.dim
  size := D.size
  F := x.1.val • D.F
  T := x.2.val.val • D.T
  N := D.N
  frob := (smul_right_injective V x.1.ne_zero).comp D.frob
  inertia := (smul_right_injective V x.2.val.ne_zero).comp D.inertia
  tame := by
    obtain ⟨m, hm, hc, ht⟩ := D.tame
    have h := D.size
    have hu : x.2.val.val ^ (q - 1) = 1 := by
      apply mul_right_cancel₀ x.2.val.ne_zero
      rw [pow_sub_one_mul (by omega), tame_power, one_mul]
    refine ⟨m * (q-1), Nat.mul_pos hm (Nat.sub_pos_of_lt h), hc.mul_right
      ((Nat.coprime_self_sub_right h.le).mpr (Nat.coprime_one_right _)), ?_⟩
    rw [smul_pow, pow_mul' x.2.val.val, hu, one_pow, one_smul, pow_mul, ht, one_pow]
  semisimple := scale_split D.semisimple _
  inertiaSplit := scale_split D.inertiaSplit _
  frob_inertia := by
    intro v
    simp only [LinearMap.smul_apply, map_smul, smul_pow, tame_power, D.frob_inertia]
    rw [smul_comm]
  frob_monodromy := by
    intro v
    simp only [LinearMap.smul_apply, map_smul, D.frob_monodromy]
    rw [smul_comm]
  inertia_monodromy := by simp [D.inertia_monodromy]
  nil := D.nil

variable {b : Scale q K} {D : Datum K V q} {p : Parameter q K}

lemma pair_scale {v w : V} (h : LinearIndependent K ![v,w]) (r : Kˣ) :
    LinearIndependent K ![v, r.val • w] := by
  refine linearIndependent_fin2.mpr ⟨smul_ne_zero r.ne_zero (show w ≠ 0 from h.ne_zero 1), ?_⟩
  change ∀ a : K, a • r.val • w ≠ v
  intro a
  rw [smul_smul]
  exact (linearIndependent_fin2.mp h).2 _

theorem Realizes.tensor (h : D.Realizes b p) (z : Tame q K) :
    (D.tensor z).Realizes b (p.twist z) := by
  cases h with
  | split x y h =>
    obtain ⟨hn, v, w, hi, tv, fv, tw, fw⟩ := h
    refine .split (x * z) (y * z) ⟨hn, v, w, hi, ?_, ?_, ?_, ?_⟩
    all_goals simp [Datum.tensor, tv, fv, tw, fw, smul_smul, mul_comm]
  | special x h =>
    obtain ⟨v, hi, tv, fv⟩ := h
    refine .special (x * z) ⟨v, hi, ?_, ?_⟩
    all_goals simp [Datum.tensor, tv, fv, smul_smul, mul_comm, mul_left_comm]
  | induced r a ha hr h =>
    obtain ⟨hn, v, hi, tv, fv⟩ := h
    have hz : z.2.val ^ q = z.2.val := z.2.prop
    have ha' : ((a * z.2.val) ^ q) ^ q = a * z.2.val := by
      rw [mul_pow, hz, mul_pow, ha, hz]
    have hr' : (a * z.2.val) ^ q ≠ a * z.2.val := by
      rw [mul_pow, hz]
      exact fun he => hr (mul_right_cancel he)
    have eo : (DepthZero.orbit a ha hr).twist z.2 =
        DepthZero.orbit (a * z.2.val) ha' hr' := by
      apply Subtype.ext
      change s(a * z.2.val, a ^ q * z.2.val) = s(_, _)
      rw [mul_pow, hz]
    rw [Parameter.twist, Regular.twist, eo]
    refine .induced _ _ ha' hr' ⟨hn, v, pair_scale hi z.1, ?_, ?_⟩
    · simp [Datum.tensor, tv, smul_smul, mul_comm]
    · simp [Datum.tensor, map_smul, fv, smul_smul, sq, mul_comm, mul_left_comm]

theorem read_tensor [CharZero K] (D : Datum K V q) (b : Scale q K) (z : Tame q K) :
    (D.tensor z).readParameter b = (D.readParameter b).twist z :=
  ((D.tensor z).read_spec b).unique ((D.read_spec b).tensor z)

theorem label_tensor [CharZero K] {π : Label b} (h : D.Realizes b (correspond π))
    (z : Tame q K) (G : GaussData q K) :
    (D.tensor z).Realizes b (correspond (π.twist z)) ∧
    labelLInv G (π.twist z) = arithmeticLInv b G ((D.tensor z).readParameter b) ∧
    labelEpsilon G (π.twist z) = arithmeticEpsilon b G ((D.tensor z).readParameter b) := by
  rw [correspond_twist, read_tensor, (D.read_spec b).unique h]
  exact ⟨h.tensor z, match_twisted G π z⟩

open Fintype
variable {k L : Type*} [Field k] [Field L] [Fintype k] [Fintype L] [Algebra k L]
  [CharZero K] [HasEnoughRootsOfUnity K (Monoid.exponent kˣ)]
  {g : Lˣ} {ψ : AddChar k K}

/-- On actual operators, with local factors evaluated by the residue formulas. -/
theorem operator_converse (h₂ : finrank k L = 2) (hg : Converse.Generates g)
    (hψ : ψ ≠ 1) (b : Scale (card k) K)
    (D : Datum K V (card k)) (E : Datum K W (card k))
    (hT : LinearMap.det D.T = LinearMap.det E.T) (hF : LinearMap.det D.F = LinearMap.det E.F)
    (hL : ∀ z, arithmeticLInv b (Converse.residueData h₂ hg ψ) ((D.tensor z).readParameter b) =
      arithmeticLInv b (Converse.residueData h₂ hg ψ) ((E.tensor z).readParameter b))
    (hε : ∀ z, arithmeticEpsilon b (Converse.residueData h₂ hg ψ) ((D.tensor z).readParameter b) =
      arithmeticEpsilon b (Converse.residueData h₂ hg ψ) ((E.tensor z).readParameter b)) :
    D.Isomorphic E := by
  apply (isomorphic_iff b).mpr
  apply parameter_converse h₂ hg hψ b
  · rw [(D.read_spec b).det.1, (E.read_spec b).det.1] at hT
    rw [(D.read_spec b).det.2, (E.read_spec b).det.2] at hF
    exact tame_ext hT hF
  · simpa only [read_tensor] using hL
  · simpa only [read_tensor] using hε

end WD.Datum
end LanglandsGaloisGeo.LLCGL2Hitchin

