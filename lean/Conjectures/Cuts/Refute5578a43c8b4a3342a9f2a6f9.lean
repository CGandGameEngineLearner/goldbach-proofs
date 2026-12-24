import Mathlib
import Conjectures.Bsd.ClosureExportErUpperMegaA

/- Counterexample to the exported Ballet.RunTheorem.
The hypotheses on the play test the two constant spins, but leave the vote
free. A gate for a constant reach relation makes the changed vote impossible.
The test uses the stated residue choice exactly, including its full predicate
on bounded arguments. No assumption on the selected residue is needed. -/
open Conjectures.Bsd.ErUpperMegaA
open Conjectures.Bsd.ErUpperMegaA.NSA
open Conjectures.Bsd.ErUpperMegaA.Growth
open Conjectures.Bsd.ErUpperMegaA.Ballet
open Conjectures.Bsd.ErUpperMegaA.ScaleSeq
open Filter

noncomputable section
namespace RunObstruction

/-- Take an intermediate power between the base and a far larger bound. -/
def betweenPow (x y : ℝ) : ℝ :=
  if h : 1 < x then
    x ^ Nat.sqrt (Nat.find (show ∃ j : ℕ, y ≤ x^j from
      let ⟨j,hj⟩ := pow_unbounded_of_one_lt y h
      ⟨j,hj.le⟩) - 1)
  else 0

lemma between_spec {x y : ℝ} (hx : 2 ≤ x) (n : ℕ)
    (h : x^((n+1)*(n+1)) < y) :
    x^n < betweenPow x y ∧ betweenPow x y ^ n < y := by
  have hx' : 1 < x := by linarith
  have e : ∃ j : ℕ, y ≤ x^j := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt y hx'
    exact ⟨j,hj.le⟩
  let k := Nat.find e
  have hk : (n+1)*(n+1) < k := by
    by_contra! hh
    exact h.not_ge ((Nat.find_spec e).trans (pow_le_pow_right₀ hx'.le hh))
  have hn : n + 1 ≤ Nat.sqrt (k-1) := Nat.le_sqrt.mpr (by omega)
  unfold betweenPow
  rw [dif_pos hx']
  refine ⟨pow_lt_pow_right₀ hx' hn, ?_⟩
  rw [← pow_mul]
  apply lt_of_not_ge
  apply Nat.find_min e
  have h1 := (Nat.mul_le_mul_left (Nat.sqrt (k-1)) (Nat.le_of_succ_le hn)).trans
    (Nat.sqrt_le (k-1))
  change Nat.sqrt (k-1) * n < k
  omega

lemma mapPow (x : HReal) (n : ℕ) :
    hyVal (x ^ n) = Germ.map (fun u : ℝ => u ^ n) (hyVal x) :=
  hyVal_lift1 (fun u : ℝ => u ^ n) x

lemma between_spec_hyper {x y : HReal} (hx : 2 ≤ x) (n : ℕ)
    (h : x^((n+1)*(n+1)) < y) :
    x^n < hyLift2 betweenPow x y ∧ hyLift2 betweenPow x y ^ n < y := by
  change hyVal (std (2 : ℝ)) ≤ hyVal x at hx
  change hyVal (x^((n+1)*(n+1))) < hyVal y at h
  change hyVal (x^n) < hyVal (hyLift2 betweenPow x y) ∧
    hyVal (hyLift2 betweenPow x y ^ n) < hyVal y
  rw [hyVal_std] at hx
  rw [mapPow] at h
  rw [mapPow, mapPow, hyVal_lift2]
  generalize hyVal x = a, hyVal y = b at *
  induction a using Germ.inductionOn with
  | h f =>
    induction b using Germ.inductionOn with
    | h g =>
      simp only [Germ.map_coe,Germ.map₂_coe,Germ.coe_lt] at h ⊢
      have hh := Germ.coe_le.mp hx
      constructor
      · exact (hh.and h).mono fun i hi => (between_spec hi.1 n hi.2).1
      · exact (hh.and h).mono fun i hi => (between_spec hi.1 n hi.2).2

lemma growChain {x y z : HReal} (a : Grow y x 1) (b : Grow z y 1) : Grow z x 1 := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  simp only [abs_one,mul_one] at hi hj
  have hz : (2 : HReal) ≤ max 2 |z| := le_max_left _ _
  have ho : (1 : HReal) ≤ max 2 |z| := by linarith
  have hy : max 2 |y| ≤ max 2 |z| ^ (j+1) :=
    max_le (hz.trans (le_self_pow₀ ho (Nat.succ_ne_zero _)))
      (hj.trans (pow_le_pow_right₀ ho (Nat.le_succ _)))
  refine ⟨(j+1)*i,?_⟩
  rw [abs_one,mul_one,pow_mul]
  exact hi.trans (pow_le_pow_left₀ (by positivity) hy i)

lemma growAtV (G : Scale) : Grow G.cls.out G.v 1 := by
  refine ⟨1,?_⟩
  rw [pow_one,abs_one,mul_one]
  unfold Scale.v
  split
  · rw [abs_of_pos (by norm_num)]
    exact le_max_left _ _
  · rw [abs_of_pos (by positivity)]

lemma outAtV (G : Scale) : Grow G.v G.cls.out 1 := by
  unfold Scale.v
  split
  · next he =>
      rw [he]
      exact (Quotient.exact (Quotient.out_eq (Quotient.mk scaleSetoid 2))).1
  · refine ⟨1,?_⟩
    rw [pow_one,abs_one,mul_one,abs_of_pos (by positivity : 0 < max (2 : HReal) |G.cls.out|)]
    exact (le_max_right _ _).trans (le_max_right _ _)

/-- Every scale here has a strictly larger scale below the same horizon. -/
lemma larger (G : Scale) : ∃ L, Scale.lt G L := by
  let x := max (2 : HReal) |G.v|
  have hx : 2 ≤ x := le_max_left _ _
  have hh (n : ℕ) : x^n < |horizonH| := by
    by_contra! he
    exact G.bound (growChain (y := G.v) ⟨n, by simpa only [abs_one,mul_one] using he⟩
      (growAtV G))
  let z := hyLift2 betweenPow x |horizonH|
  have hm (n : ℕ) : x^n < z ∧ z^n < |horizonH| :=
    between_spec_hyper hx n (hh _)
  have hz : 2 ≤ z := hx.trans (by simpa using (hm 1).1.le)
  have hb : BelowHorizon z := by
    rintro ⟨n,hn⟩
    rw [abs_one,mul_one,abs_of_pos (by linarith : 0 < z),max_eq_right hz] at hn
    exact (hm n).2.not_ge hn
  let c := Quotient.mk scaleSetoid z
  have hc : Grow z c.out 1 ∧ Grow c.out z 1 := Quotient.exact (Quotient.out_eq c)
  let L : Scale := ⟨c, fun he => hb (growChain he hc.1)⟩
  refine ⟨L,?_⟩
  intro hl
  obtain ⟨n,hn⟩ := growChain hc.2 (growChain (outAtV L) hl)
  rw [abs_one,mul_one,abs_of_pos (by linarith : 0 < z)] at hn
  exact (hm n).1.not_ge hn

lemma growDiff {g x y : HReal} (a : Grow g x 1) (b : Grow g y 1) : Grow g (x-y) 1 := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  simp only [abs_one,mul_one] at hi hj
  let c := max 2 |g|
  have hc : 2 ≤ c := le_max_left _ _
  have ho : 1 ≤ c := by linarith
  have u : |x| ≤ c^(i+j) := hi.trans (pow_le_pow_right₀ ho (Nat.le_add_right _ _))
  have v : |y| ≤ c^(i+j) := hj.trans (pow_le_pow_right₀ ho (Nat.le_add_left _ _))
  refine ⟨i+j+1,?_⟩
  rw [abs_one,mul_one,pow_succ]
  apply le_trans (abs_sub _ _)
  change _ ≤ c^(i+j)*c
  calc
    _ ≤ c^(i+j)+c^(i+j) := add_le_add u v
    _ = c^(i+j)*2 := (mul_two _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hc ((abs_nonneg _).trans u)

lemma boundedRes (G : Scale) {x : HReal} (hx : Grow 2 x 1) :
    G.res |x| = G.res 0 := by
  have same : (fun r : G.R => Grow G.v (abs (r.val - |x|)) 1) =
      (fun r : G.R => Grow G.v |r.val - 0| 1) := by
    funext r
    have hm := (G.coefficientChoice.property.2.1 r.val r.property).1
    have h1 : Grow G.v |x| 1 := by
      obtain ⟨n,hn⟩ := growChain hx (z := G.v) ⟨1,by
        rw [pow_one,abs_one,mul_one,abs_of_pos (by norm_num : (0:HReal)<2)]
        exact le_max_left _ _⟩
      exact ⟨n,by rwa [abs_abs]⟩
    have hg {y : HReal} (h : Grow G.v y 1) : Grow G.v |y| 1 := by
      obtain ⟨n,hn⟩ := h
      exact ⟨n,by rwa [abs_abs]⟩
    simp only [sub_zero]
    exact propext (iff_of_true (hg (growDiff hm h1)) (hg hm))
  unfold Scale.res
  rw [same]

lemma tiny : Much (2 : HReal) 0 1 := by
  rintro ⟨n,hn⟩
  simp at hn
  exact one_pos.not_ge hn

lemma std_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ (std a : HReal) := by
  change hyVal (std (0 : ℝ)) ≤ hyVal (std a)
  rw [hyVal_std,hyVal_std]
  exact Germ.coe_le.mpr (Eventually.of_forall fun _ => ha)

def sig (G : Scale) : HX.Sig G := ⟨fixed Unit,1,one_pos⟩

def space (G : Scale) : HX.SpaceObj G (sig G) where
  Carrier := fixed Unit
  dim := max 0 (G.res G.v⁻¹)
  dim_nonneg := le_max_left _ _
  volumeUnit := 1
  mass := 1
  Sub := Unit
  Flag := Bool
  Aut := Unit
  cut _ _ := ()
  subDim _ := 0
  subLe _ _ := True
  subInf _ _ := ()
  subTop := ()
  subBot := ()
  subDelta _ _ := 0
  subLeak _ _ := 0
  box _ _ := True
  nd x y := if x = y then (if x then G.res 0 else 0) else 1
  npair _ _ := 0
  ntail _ _ _ := 0
  ntr _ := 0
  nudged _ _ _ := True
  fits _ _ := True
  scaleFlag _ x := x
  addFlag x _ := x
  segFlag x _ _ := x
  moveAut _ x := x
  zeroFlag := false
  unitPt _ := (0,0)

def recipe : Recipe := ⟨false,1,1,by decide,one_pos,le_rfl⟩
def strip : Strip := ⟨0,fun _ => 1,1,fun _ => 1,fun _ => 1,le_rfl,
  fun _ => one_pos,one_pos,fun _ => one_pos⟩

def game (G : Scale) : Play recipe strip 1 (space G) where
  P := false
  y := ⟨false,fun _ => false⟩
  x := ⟨true,fun _ => true⟩
  M _ := ()
  vote _ := true

lemma angle (G : Scale) : (game G).Angle 1 where
  line := by
    refine ⟨0, le_rfl, zero_le_one, ?_⟩
    intro u v _ _
    change AlmostEq 2 0 ((std (0 * strip.δ recipe) : HReal) * _)
    rw [zero_mul,show (std (0 : ℝ) : HReal) = 0 from rfl,zero_mul]
    exact show Much (2 : HReal) (0 - 0) 1 by rw [sub_zero]; exact tiny
  tail := by
    intro s c _ _
    constructor <;> apply std_nonneg <;> change (0:ℝ) ≤ 1 * (1 / (1+c)^2) <;> positivity
  lipschitz := by
    intro u v hu hv
    rw [boundedRes G (growDiff hu hv)]
    change AlmostLE 2 (G.res 0).val ((std (1 * 1 : ℝ) : HReal) * (G.res 0).val)
    rw [one_mul,show (std (1 : ℝ) : HReal) = 1 from rfl,one_mul]
    unfold AlmostLE
    rw [sub_self,max_self]
    exact tiny
  switch := by
    intro j _
    change (1:HReal)^2 - 1^2 ≤ std (1 * (1:ℝ)^2)
    rw [sub_self]
    exact std_nonneg (by norm_num)

lemma isFit (G : Scale) (h : Scale.lt (QS 400000) G) :
    Fit (game G) (1 : G.R) 1 where
  small := ⟨0,by simp⟩
  large := h
  wide := show G.res G.v⁻¹ ≤ max 0 (G.res G.v⁻¹) from le_max_right _ _
  pack := {
    box := trivial
    y_zero := rfl
    x_zero := rfl
    y_trace := fun _ _ => rfl
    x_trace := fun _ _ => rfl
    y_neutral := fun _ _ => tiny
    x_neutral := fun _ _ => tiny
    z_pos := one_pos }
  angle := angle G
  one := le_rfl

lemma gate (G : Scale) : (game G).Gate 1 false where
  box := trivial
  nonneg_npair := le_rfl
  size_bound := by
    intro D
    change (0:HReal) ≤ std (8 * (1 + 0) * 1 + D.b .main * 0)
    exact std_nonneg (by norm_num)

/-- A singleton set of reachable flags stays constant in time.  The vote
changes the first component, at unit cost, independently of the next state. -/
lemma fails (G : Scale) (S : ℕ → (space G).Flag) : ¬ (game G).Run 1 S := by
  intro hs
  have hz : S 0 = false := by
    have h := hs.zero
    generalize S 0 = x at *
    change Bool at x
    cases x
    · rfl
    · exact (show ¬ (1:HReal) ≤ 0 from one_pos.not_ge) h |>.elim
  let B := HX.prodObj (space G) (space G)
  let t : B.Flag := (false,false)
  have start : ∃ X : B.Flag, X = t ∧ Span B X
      (HX.prodFlag ((space G).moveAut ((game G).M 1) (game G).y.base)
        ((space G).moveAut ((game G).M 0) (S 0))) 0 := by
    refine ⟨t,rfl,?_⟩
    rw [hz]
    change (0:HReal) + 0 ≤ 0
    simp
  obtain ⟨X,hX,hend⟩ := hs.approach ⟨0,recipe.pos⟩ false (gate G)
    (fun _ X => X = t) start (fun _ _ _ _ h => h) (1/2) (by norm_num)
  subst X
  let y : Bool := S 1
  change (1:HReal) + ((space G).nd false y).val ≤ std (1/2:ℝ) at hend
  have hsmall : (std (1/2:ℝ) : HReal) < 1 := by
    change hyVal (std (1/2:ℝ)) < hyVal (std (1:ℝ))
    rw [hyVal_std,hyVal_std]
    exact Germ.coe_lt.mpr (Eventually.of_forall fun _ => by norm_num)
  have hy : (0:HReal) ≤ ((space G).nd false y).val := by
    cases y
    · exact le_rfl
    · exact zero_le_one
  exact hsmall.not_ge (le_trans (le_add_of_nonneg_right hy) hend)

end RunObstruction
end

theorem Conjectures.Cuts.Refute5578a43c8b4a3342a9f2a6f9 : ¬ (
Conjectures.Bsd.ErUpperMegaA.Targets.BalletRunway
) := by
  intro h
  obtain ⟨G,hg⟩ := RunObstruction.larger (QS 400000)
  obtain ⟨S,hs⟩ := h (RunObstruction.game G) (RunObstruction.isFit G hg)
  exact RunObstruction.fails G S hs

