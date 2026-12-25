import Conjectures.Bsd.ClosureShaFaithfulV3.M01NsaCore

/-!
Pure no-sugar, transparent NSA Growth, Horizon, Scale, Residue, StdPart, and ScaleSeq layer
(faithful port of OAI.NumberTheory.RankCircuits.{Trop.Defs, NSA.{Sequences,Horizon,Scale,Coefficient,Residue,StdPart}, ScaleSeq}).
Replaces coefficientChoice and qBitsSpec with `Classical.choose` / explicit `def`.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaFaithfulV3.Growth

variable {K : Type*} [Field K] [LinearOrder K]

def Grow (g x y : K) : Prop := ∃ n : ℕ, |x| ≤ max 2 |g| ^ n * |y|
def Much (g x y : K) : Prop := ¬ Grow g y x
def AlmostLE (g x y : K) : Prop := Much g (max (x - y) 0) 1
def AlmostEq (g x y : K) : Prop := Much g (x - y) 1

def Grow2 (x y : K) : Prop := Grow 2 x y
def Much2 (x y : K) : Prop := Much 2 x y

end Conjectures.Bsd.ShaFaithfulV3.Growth

namespace Conjectures.Bsd.ShaFaithfulV3.NSA

open Filter Classical Growth

def idx : HNat := germ ShelfModel.Stage.first ShelfModel.Sample.idx

def horizonN : HNat := hyLift1 (fun i : ℕ => max i (horizonCount i)) idx

def underN (δ b : HNat) (n : ℕ) : Prop :=
  hyRel2 (fun x y : ℕ => x ≤ y ^ n) b δ

class Testable (A : Obj.{3}) : Prop where
  finite : HFinite A
  card : ∃ n : ℕ, underN horizonN (hcard A) n

structure Probe where
  obj : Obj.{3}
  test : Testable obj

def horizonH : HReal := hnatToReal horizonN

def BelowHorizon (x : HReal) : Prop := Much x 1 horizonH

def scaleSetoid : Setoid HReal where
  r x y := Grow y x 1 ∧ Grow x y 1
  iseqv := by
    constructor
    · intro x
      exact ⟨⟨1, by simp [pow_one, le_max_right]⟩, ⟨1, by simp [pow_one, le_max_right]⟩⟩
    · exact fun h => h.symm
    · intro x y z ⟨⟨n₁, h₁⟩, ⟨m₁, k₁⟩⟩ ⟨⟨n₂, h₂⟩, ⟨m₂, k₂⟩⟩
      constructor
      · refine ⟨n₁ * max n₂ 1, ?_⟩
        rw [abs_one, mul_one] at h₁ h₂ ⊢
        have hmy : max 2 |y| ≤ max 2 |z| ^ max n₂ 1 := by
          have h2 : (2 : HReal) ≤ max 2 |z| ^ max n₂ 1 :=
            (le_max_left (2 : HReal) |z|).trans
              (le_self_pow₀ (by linarith [le_max_left (2 : HReal) |z|]) (Nat.ne_of_gt (lt_of_lt_of_le Nat.one_pos (le_max_right _ _))))
          have hyz : |y| ≤ max 2 |z| ^ max n₂ 1 :=
            h₂.trans (pow_le_pow_right₀ (by linarith [le_max_left (2 : HReal) |z|]) (le_max_left _ _))
          exact max_le h2 hyz
        exact h₁.trans ((pow_le_pow_left₀ (by positivity) hmy n₁).trans_eq (by rw [← pow_mul, mul_comm]))
      · refine ⟨m₂ * max m₁ 1, ?_⟩
        rw [abs_one, mul_one] at k₁ k₂ ⊢
        have hmy : max 2 |y| ≤ max 2 |x| ^ max m₁ 1 := by
          have h2 : (2 : HReal) ≤ max 2 |x| ^ max m₁ 1 :=
            (le_max_left (2 : HReal) |x|).trans
              (le_self_pow₀ (by linarith [le_max_left (2 : HReal) |x|]) (Nat.ne_of_gt (lt_of_lt_of_le Nat.one_pos (le_max_right _ _))))
          have hyx : |y| ≤ max 2 |x| ^ max m₁ 1 :=
            k₁.trans (pow_le_pow_right₀ (by linarith [le_max_left (2 : HReal) |x|]) (le_max_left _ _))
          exact max_le h2 hyx
        exact k₂.trans ((pow_le_pow_left₀ (by positivity) hmy m₂).trans_eq (by rw [← pow_mul, mul_comm]))

structure Scale where
  cls : Quotient scaleSetoid
  bound : BelowHorizon cls.out

namespace Scale

def v (G : Scale) : HReal :=
  if G.cls = Quotient.mk scaleSetoid 2 then 2 else max 2 |G.cls.out|

def Mod (G : Scale) (x : HReal) : Prop :=
  Grow G.v x 1 ∧ (x = 0 ∨ Grow G.v 1 x)

def IsModField (G : Scale) (K : Subfield HReal) : Prop :=
  ∀ x ∈ K, G.Mod x

private lemma std_le_std_iff (a b : ℝ) : std a ≤ std b ↔ a ≤ b := by
  change (↑(fun _ : ShelfModel.World => a) : Germ ShelfModel.full ℝ) ≤ ↑(fun _ : ShelfModel.World => b) ↔ a ≤ b
  rw [Germ.coe_le]
  exact ⟨fun h => h.exists.choose_spec, fun h => Filter.Eventually.of_forall fun _ => h⟩

private lemma std_abs (x : ℝ) : |(std x : HReal)| = std |x| := by
  rw [abs_eq_max_neg, abs_eq_max_neg]
  have hneg : -(std x : HReal) = std (-x) :=
    hyVal_injective (by
      change hyVal (hyLift1 Neg.neg (std x)) = hyVal (std (-x))
      rw [hyVal_lift1, hyVal_std, hyVal_std]; rfl)
  rw [hneg]
  by_cases h : x ≤ -x
  · rw [max_eq_right ((std_le_std_iff x (-x)).mpr h), max_eq_right h]
  · have h' : -x ≤ x := le_of_not_ge h
    rw [max_eq_left ((std_le_std_iff (-x) x).mpr h'), max_eq_left h']

private lemma std_pow (x : ℝ) (n : ℕ) : (std x : HReal) ^ n = std (x ^ n) := by
  induction n with
  | zero => simp; rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    exact hyVal_injective (by
      change hyVal (hyLift2 (· * ·) (std (x ^ n)) (std x)) = hyVal (std (x ^ n * x))
      rw [hyVal_lift2, hyVal_std, hyVal_std]; rfl)

def mod_std (G : Scale) (x : ℝ) : G.Mod (std x) := by
  constructor
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |x| (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    have h2 : (2 : HReal) ≤ max 2 |G.v| := le_max_left ..
    have hq : |std x| ≤ (2 : HReal) ^ n := by
      rw [std_abs, show (2 : HReal) = std 2 from rfl, std_pow]
      exact (std_le_std_iff _ _).mpr hn.le
    rw [abs_one, mul_one]
    exact hq.trans (pow_le_pow_left₀ (by positivity) h2 n)
  · by_cases h0 : x = 0
    · left; simp [h0]; rfl
    · right
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt |x⁻¹| (by norm_num : (1 : ℝ) < 2)
      refine ⟨n, ?_⟩
      have h2 : (2 : HReal) ≤ max 2 |G.v| := le_max_left ..
      have hne : std x ≠ 0 := by
        intro eq
        have heq := (Germ.coe_eq.mp (congrArg hyVal eq)).exists.choose_spec
        exact h0 heq
      have hinv_eq : (std x : HReal)⁻¹ = std x⁻¹ :=
        hyVal_injective (by
          change hyVal (hyLift1 Inv.inv (std x)) = hyVal (std x⁻¹)
          rw [hyVal_lift1, hyVal_std, hyVal_std]; rfl)
      have hinv : |std x|⁻¹ ≤ (2 : HReal) ^ n := by
        rw [← abs_inv, hinv_eq, std_abs, show (2 : HReal) = std 2 from rfl, std_pow]
        exact (std_le_std_iff _ _).mpr hn.le
      have hpos : 0 < |std x| := abs_pos.mpr hne
      have hmul : (1 : HReal) ≤ (2 : HReal) ^ n * |std x| :=
        (inv_le_iff_one_le_mul₀ hpos).mp hinv
      rw [abs_one]
      exact hmul.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 n) hpos.le)

def stdRingHom : ℝ →+* HReal where
  toFun := std
  map_one' := rfl
  map_mul' a b := hyVal_injective (by
    change hyVal (std (a * b)) = hyVal (hyLift2 (· * ·) (std a) (std b))
    rw [hyVal_lift2, hyVal_std, hyVal_std]; rfl)
  map_zero' := rfl
  map_add' a b := hyVal_injective (by
    change hyVal (std (a + b)) = hyVal (hyLift2 (· + ·) (std a) (std b))
    rw [hyVal_lift2, hyVal_std, hyVal_std]; rfl)

def coefficientChoice (G : Scale) :
    {K : Subfield HReal // stdRingHom.fieldRange ≤ K ∧ Maximal G.IsModField K} :=
  Classical.indefiniteDescription _ <|
    zorn_le_nonempty₀ {K : Subfield HReal | G.IsModField K}
      (fun c h hc K hK => by
        haveI : Nonempty c := ⟨⟨K, hK⟩⟩
        refine ⟨⨆ x : c, x.val, ?_, fun x hx => le_iSup (ι := c) Subtype.val ⟨x, hx⟩⟩
        intro x hx
        obtain ⟨L, hL⟩ := (Subfield.mem_iSup_of_directed hc.directedOn.directed_val).mp hx
        exact h L.2 x hL)
      stdRingHom.fieldRange
      (by rintro _ ⟨x, rfl⟩; exact G.mod_std x)

def coefficient (G : Scale) : Subfield HReal := G.coefficientChoice.val

def R (G : Scale) : Type := ↥G.coefficient

instance (G : Scale) : Field G.R := inferInstanceAs (Field ↥G.coefficient)
instance (G : Scale) : LinearOrder G.R := inferInstanceAs (LinearOrder ↥G.coefficient)
instance (G : Scale) : IsStrictOrderedRing G.R := inferInstanceAs (IsStrictOrderedRing ↥G.coefficient)

def R.val {G : Scale} (x : G.R) : HReal := Subtype.val x
def ofReal (G : Scale) (x : ℝ) : G.R := ⟨std x, G.coefficientChoice.property.1 ⟨x, rfl⟩⟩

end Scale

class EmbedStd (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  up : ℝ → K
  mono : StrictMono up
  add (a b : ℝ) : up (a + b) = up a + up b
  mul (a b : ℝ) : up (a * b) = up a * up b
  zero : up 0 = 0
  one : up 1 = 1

instance : EmbedStd HReal where
  up := std
  mono a b hab := by
    refine lt_of_le_of_ne ?_ ?_
    · change hyVal (std a) ≤ hyVal (std b)
      exact Germ.coe_le.mpr (Eventually.of_forall fun _ => hab.le)
    · intro eq
      have := (Germ.coe_eq.mp (congrArg hyVal eq)).exists.choose_spec
      exact hab.ne this
  add a b := hyVal_injective (by
    change hyVal (std (a + b)) = hyVal (hyLift2 (· + ·) (std a) (std b))
    rw [hyVal_lift2, hyVal_std, hyVal_std]; rfl)
  mul a b := hyVal_injective (by
    change hyVal (std (a * b)) = hyVal (hyLift2 (· * ·) (std a) (std b))
    rw [hyVal_lift2, hyVal_std, hyVal_std]; rfl)
  zero := rfl
  one := rfl

def sts {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K] (x : K) : ℝ :=
  sSup {a : ℝ | EmbedStd.up a ≤ x}

def HasSt (x : HReal) (r : ℝ) : Prop :=
  (∀ a : ℝ, a < r → std a ≤ x) ∧ (∀ b : ℝ, r < b → x ≤ std b)

end Conjectures.Bsd.ShaFaithfulV3.NSA

namespace Conjectures.Bsd.ShaFaithfulV3.ScaleSeq

open Conjectures.Bsd.ShaFaithfulV3.NSA

def Qbits (i : ℕ) : HNat := hyLift1 (fun m : ℕ => 2 ^ (m ^ (i + 1))) idx
def QN (i : ℕ) : HNat := hyLift1 (fun b : ℕ => 2 ^ b) (Qbits i)
def Q (i : ℕ) : HReal := hnatToReal (QN i)

def Slackbits (i : ℕ) : HNat := hyLift2 (· / ·) (Qbits 510000000) (hyLift1 (fun m : ℕ => m ^ i) idx)
def SlackN (i : ℕ) : HNat := hyLift1 (fun b : ℕ => 2 ^ b) (Slackbits i)
def Slack (i : ℕ) : HReal := hnatToReal (SlackN i)

/-- Cloud cardinal surrogate with slack bits in its logarithm (verbatim OAI EllipticRank/Scale.lean:144). -/
def Cloud (i : ℕ) : HReal := hexp (Slack i)

end Conjectures.Bsd.ShaFaithfulV3.ScaleSeq
