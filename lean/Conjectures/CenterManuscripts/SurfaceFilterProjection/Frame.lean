import Mathlib

namespace SFP
noncomputable section
open Filter Topology Finset

/-- A family of putative exceptions at parameters exceeding every fixed power of N. -/
structure Frame where
  I : Type
  U : Ultrafilter I
  N : I → ℤ
  big : ∀ i, 2 ≤ N i

namespace Frame
variable (A : Frame)

abbrev Z := Germ A.U.toFilter ℤ
abbrev Q := Germ A.U.toFilter ℚ
def z (x : A.I → ℤ) : A.Z := x
def q (x : A.I → ℚ) : A.Q := x

lemma zeq {x y : A.I → ℤ} : A.z x = A.z y ↔ ∀ᶠ i in A.U.toFilter, x i = y i :=
  Germ.coe_eq
lemma qeq {x y : A.I → ℚ} : A.q x = A.q y ↔ ∀ᶠ i in A.U.toFilter, x i = y i :=
  Germ.coe_eq

def inc : A.Z →+* A.Q where
  toFun := Germ.map (fun n => (n:ℚ))
  map_zero' := A.qeq.mpr (Eventually.of_forall fun i => Int.cast_zero)
  map_one' := A.qeq.mpr (Eventually.of_forall fun i => Int.cast_one)
  map_add' := fun x y => by
    induction x,y using Germ.inductionOn₂ with | _ x y =>
    exact (A.qeq (x:=fun i => ((x i+y i:ℤ):ℚ)) (y:=fun i => x i + (y i:ℚ))).mpr
      (Eventually.of_forall fun i => Int.cast_add _ _)
  map_mul' := fun x y => by
    induction x,y using Germ.inductionOn₂ with | _ x y =>
    exact (A.qeq (x:=fun i => ((x i*y i:ℤ):ℚ)) (y:=fun i => x i * (y i:ℚ))).mpr
      (Eventually.of_forall fun i => Int.cast_mul _ _)
lemma inj : Function.Injective A.inc := by
  intro x y h
  induction x,y using Germ.inductionOn₂ with | _ x y =>
  change A.q (fun i => (x i:ℚ)) = A.q (fun i => (y i:ℚ)) at h
  exact A.zeq.mpr ((A.qeq.mp h).mono fun i hi => by exact_mod_cast hi)

def B (x : A.Z) := ∃ n : ℕ, |x| ≤ A.z A.N ^ n
lemma N2 : 2 ≤ A.z A.N := by
  change A.z (fun _ => 1+1) ≤ A.z A.N
  exact Eventually.of_forall A.big
lemma N1 : 1 ≤ A.z A.N := le_trans (by norm_num) A.N2
lemma N0 : 0 ≤ A.z A.N := le_trans zero_le_one A.N1

lemma b0 : A.B 0 := ⟨0,by simp⟩
lemma b1 : A.B 1 := ⟨0,by simp⟩
lemma bneg {x : A.Z} (hx : A.B x) : A.B (-x) := by simpa [B] using hx
lemma bmul {x y : A.Z} (hx : A.B x) (hy : A.B y) : A.B (x*y) := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hy
  refine ⟨n+m,?_⟩
  rw [abs_mul,pow_add]
  exact mul_le_mul hn hm (abs_nonneg _) ((abs_nonneg _).trans hn)
lemma badd {x y : A.Z} (hx : A.B x) (hy : A.B y) : A.B (x+y) := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨m,hm⟩ := hy
  refine ⟨n+m+1,?_⟩
  rw [pow_succ]
  apply (abs_add_le _ _).trans
  have h1 := hn.trans (pow_le_pow_right₀ A.N1 (by omega : n ≤ n+m))
  have h2 := hm.trans (pow_le_pow_right₀ A.N1 (by omega : m ≤ n+m))
  have h := add_le_add h1 h2
  rw [← mul_two] at h
  exact h.trans (mul_le_mul_of_nonneg_left A.N2 (pow_nonneg A.N0 _))

def frac (b : Bool) (x : A.Q) := ∃ n d : A.Z, (b = true → A.B n) ∧ A.B d ∧ d ≠ 0 ∧ x * A.inc d = A.inc n

lemma fi (b : Bool) (x : A.Z) (hx : b = true → A.B x) : A.frac b (A.inc x) :=
  ⟨x,1,hx,A.b1,one_ne_zero,by simp⟩

def fs (b : Bool) : Subring A.Q :=
  { carrier := {x | A.frac b x}, add_mem' := by
      rintro x y ⟨n,d,hn,hd,h0,he⟩ ⟨m,c,hm,hc,h1,hf⟩
      refine ⟨n*c+m*d,d*c,fun h => A.badd (A.bmul (hn h) hc) (A.bmul (hm h) hd),
        A.bmul hd hc,mul_ne_zero h0 h1,?_⟩
      rw [map_add,map_mul,map_mul,map_mul,← he,← hf];ring
    zero_mem' := by show A.frac b 0; simpa using A.fi b 0 (fun _ => A.b0)
    one_mem' := by show A.frac b 1; simpa using A.fi b 1 (fun _ => A.b1)
    neg_mem' := by
      rintro x ⟨n,d,hn,hd,h0,he⟩
      exact ⟨-n,d,fun h => A.bneg (hn h),hd,h0,by rw [neg_mul,he,map_neg]⟩
    mul_mem' := by
      rintro x y ⟨n,d,hn,hd,h0,he⟩ ⟨m,c,hm,hc,h1,hf⟩
      refine ⟨n*m,d*c,fun h => A.bmul (hn h) (hm h),A.bmul hd hc,mul_ne_zero h0 h1,?_⟩
      rw [map_mul,map_mul,← he,← hf];ring }

def ks : Subfield A.Q where
  __ := A.fs true
  inv_mem' := by
    rintro x ⟨n,d,hn,hd,h0,he⟩
    by_cases hx : x = 0
    · rw [hx,inv_zero];exact (A.fs true).zero_mem
    have hn0 : n ≠ 0 := fun h => (mul_ne_zero hx ((map_ne_zero_iff A.inc A.inj).mpr h0))
      (he.trans (by rw [h,map_zero]))
    exact ⟨d,n,fun _ => hd,hn rfl,hn0,by rw [← he,inv_mul_cancel_left₀ hx]⟩

abbrev R := ↥(A.fs false)
abbrev K := ↥A.ks

def emb : A.K →+* A.R where
  toFun x := ⟨x.val,by
    obtain ⟨n,d,_,h⟩ := (show A.frac true x.val from x.property)
    exact ⟨n,d,by simp,h⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance : Algebra A.K A.R := A.emb.toAlgebra

def iZ : A.Z →+* A.R := A.inc.codRestrict (A.fs false) (fun x => A.fi false x (by simp))
def zz (x : A.I → ℤ) := A.iZ (A.z x)
lemma iZ_inj : Function.Injective A.iZ := fun _ _ h => A.inj (congrArg Subtype.val h)
lemma rep (x : A.R) : ∃ n d : A.Z, A.B d ∧ d ≠ 0 ∧ x * A.iZ d = A.iZ n := by
  obtain ⟨n,d,_,hd,h0,he⟩ := (show A.frac false x.val from x.property)
  exact ⟨n,d,hd,h0,Subtype.ext he⟩
lemma repK (x : A.K) : ∃ n d : A.Z, A.B n ∧ A.B d ∧ d ≠ 0 ∧
    algebraMap A.K A.R x * A.iZ d = A.iZ n := by
  obtain ⟨n,d,hn,hd,h0,he⟩ := (show A.frac true x.val from x.property)
  exact ⟨n,d,hn rfl,hd,h0,Subtype.ext he⟩

end Frame

end
end SFP
