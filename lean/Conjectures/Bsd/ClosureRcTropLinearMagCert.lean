import Mathlib
import Conjectures.Bsd.ClosureExportRcSqVfMega


namespace TropDecodeProof
open Conjectures.Bsd.RcSqVfMega
open Tropic Growth

variable {A : Type} [AddCommGroup A] {b : ℕ} {f : ℕ → A} {c d : Pack} {x y : A}

lemma plus (h : Decode b f c x) (j : Decode b f d y) :
    Decode b f (c.plus d) (x+y) := by
  induction h generalizing d y with
  | nil env =>
    simpa [Pack.plus,Pack.zero,Nat.add_eq] using j
  | @cons env p n t z e ih =>
    cases j with
    | nil => simpa [Pack.plus,Pack.zero,Nat.add_eq] using Decode.cons env p n e
    | @cons _ q m u w eu =>
      have k := Decode.cons env (p+q) (n+m) (ih eu)
      simp only [Pack.plus,Nat.add_eq,add_smul,mul_add] at k ⊢
      convert k using 1
      · congr 1 <;> abel
      · abel

lemma swap (h : Decode b f c x) : Decode b f c.swap (-x) := by
  induction h with
  | nil env => simpa [Pack.zero,Pack.swap] using Decode.nil (b:=b) env
  | cons env p n e ih =>
    have k := Decode.cons env n p ih
    simp only [Pack.swap] at k ⊢
    convert k using 2 <;> abel

lemma times (n : ℕ) (h : Decode b f c x) : Decode b f (c.times n) (n • x) := by
  induction n with
  | zero => simpa [Pack.times, Pack.zero,Nat.mul_eq] using Decode.nil (b:=b) f
  | succ n ih =>
    simpa [Pack.times,Pack.plus,Nat.mul_eq,Nat.add_eq,Nat.succ_mul,succ_nsmul] using plus ih h

lemma spot (i : ℕ) : Decode b f (Pack.spot (b ^ i)) (f i) := by
  induction i generalizing f with
  | zero =>
    simpa [Pack.zero,Pack.spot] using
      Decode.cons f 1 0 (Decode.nil (b:=b) (fun i => f (i+1)))
  | succ i ih =>
    simpa [Pack.spot,pow_succ',mul_one] using
      Decode.cons f 0 0 (ih (f:=fun i => f (i+1)))

lemma ble_test {p q : ℕ} : p.ble q = false ↔ q < p := by
  constructor
  · intro h
    exact Nat.lt_of_not_ge (fun hle => Bool.false_ne_true (h.symm.trans (by rw [Nat.ble_eq]; exact hle)))
  · intro h
    exact Bool.eq_false_iff.mpr (fun e => (not_le_of_gt h) (Nat.le_of_ble_eq_true e))

lemma zero (h : Decode b f c x) (ch : c.check b = true) : x = 0 := by
  induction h with
  | nil => rfl
  | @cons env p n t y e ih =>
    have eq : p + b * t.pos = n + b * t.neg := by
      simpa using (Bool.and_eq_true_iff.mp ch).1
    have lt : p + n + t.mass < b := by
      simpa [ble_test] using (Bool.and_eq_true_iff.mp ch).2
    have u := congrArg (· % b) eq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt
      (show p < b by omega), Nat.mod_eq_of_lt (show n < b by omega)] at u
    subst n
    have v := Nat.eq_of_mul_eq_mul_left (show 0 < b by omega) (Nat.add_left_cancel eq)
    have ct : t.check b = true := by
      simp [Pack.check,v,ble_test,show t.mass < b by omega]
    rw [ih ct, sub_self,add_zero]

end TropDecodeProof
open Conjectures.Bsd.RcSqVfMega
open Tropic Growth

namespace TropDecodeProof

lemma finish (k : Kit.{0}) (b : Basis k) (signed minus : Bool) (t : k.K)
    (c d : Pack) (n : ℕ) (hs : Spot k b c t) (hd : Lin.NN k b signed t d)
    (hc : Checked k b (d.plus (((cond minus c.swap c).times (n + 1)).swap)))
    (no : ¬ Good k signed minus t) : False := by
  let _ := k.field
  let _ := k.order
  let _ := k.strict
  obtain ⟨i,rfl,rfl⟩ := hs
  obtain ⟨x,hx,hgood⟩ := hd
  let u := cond minus (-b.env i) (b.env i)
  have h : Decode b.base b.env
      (cond minus (Pack.spot (b.base ^ i)).swap (Pack.spot (b.base ^ i))) u := by
    cases minus
    · exact spot i
    · exact swap (spot i)
  have he := zero (plus hx (swap (times (n+1) h))) hc
  rw [← sub_eq_add_neg,sub_eq_zero,nsmul_eq_mul] at he
  have hn : 0 < ((n+1 : ℕ) : k.K) := by positivity
  rcases hgood with hgood | hgood
  · apply no
    rw [he] at hgood
    cases signed with
    | false =>
      have heq : ((n+1 : ℕ) : k.K) * u = 0 := hgood
      have eu := (mul_eq_zero.mp heq).resolve_left hn.ne'
      cases minus <;> simpa [Good,u] using eu
    | true =>
      have hp : 0 ≤ ((n+1 : ℕ) : k.K) * u := hgood
      have eu := (mul_nonneg_iff_of_pos_left hn).mp hp
      cases minus <;> simpa [Good,u] using eu
  · apply hgood
    refine ⟨0,?_⟩
    have eq : |u| = |b.env i| := by cases minus <;> simp [u]
    rw [pow_zero,one_mul,he,abs_mul,eq,abs_of_pos hn]
    exact le_mul_of_one_le_left (abs_nonneg _) (by simp)

end TropDecodeProof
open Conjectures.Bsd.RcSqVfMega
open Tropic Growth

namespace TropDecodeProof

lemma tagged (k : Kit.{0}) (b : Basis k) (c : Pack) (x : k.K)
    (hs : Spot k b c x) (hn : letI := k.field; x ≠ 0) : Mag.Val k b c x := by
  let _ := k.field
  obtain ⟨i,rfl,rfl⟩ := hs
  refine ⟨Mag.unitOf (b.env i),by simp [Mag.unitOf, hn],?_⟩
  exact spot (f := fun j => Additive.ofMul (Mag.unitOf (b.env j))) i

lemma shuffle {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {y x v G : K} (e : y * v = x) (h : Grow G 1 v) : Grow G y x := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  calc
    |y| = |y| * |(1 : K)| := by simp
    _ ≤ |y| * (max 2 |G| ^ n * |v|) := mul_le_mul_of_nonneg_left hn (abs_nonneg _)
    _ = max 2 |G| ^ n * |x| := by rw [mul_left_comm, ← abs_mul,e]

lemma mark (k : Kit.{0}) (b : Basis k) (G g : k.K) (c d : Pack) :
    letI := k.field
    letI := k.order
    Spot k b c (scale g) → Mag.LB k b G d → Checked k b (c.plus d) → Mag.Mark k G g := by
  let _ := k.field
  let _ := k.order
  let _ := k.strict
  intro hs h hc
  have ne : scale g ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : k.K) < 2) (le_max_left _ |g|)).ne'
  obtain ⟨u,hu,du⟩ := tagged k b c (scale g) hs ne
  obtain ⟨v,⟨w,hw,dw⟩,hv⟩ := h
  have e : u*w = 1 := congrArg Additive.toMul (zero (plus du dw) hc)
  have eq : scale g * v = 1 := by
    rw [←hu,←hw,←Units.val_mul,e,Units.val_one]
  exact shuffle eq hv

lemma force (k : Kit.{0}) (b : Basis k) (G g x y : k.K) (c d e : Pack) :
    letI := k.field
    letI := k.order
    Spot k b c x → Spot k b d y → ¬ Cmp k g y x → x ≠ 0 →
    Mag.LB k b G e → Checked k b ((d.plus c.swap).plus e) → Mag.Out k G g := by
  let _ := k.field
  let _ := k.order
  let _ := k.strict
  intro hx hy hn nx lb hc eq
  change g = G at eq
  subst g
  have ny : y ≠ 0 := by
    intro h
    apply hn
    exact ⟨0, by rw [h,abs_zero,pow_zero,one_mul]; exact abs_nonneg _⟩
  obtain ⟨u,hu,du⟩ := tagged k b c x hx nx
  obtain ⟨v,hv,dv⟩ := tagged k b d y hy ny
  obtain ⟨z,⟨w,hw,dw⟩,hz⟩ := lb
  have h : v*u⁻¹*w = 1 := congrArg Additive.toMul (zero (plus (plus dv (swap du)) dw) hc)
  have he : v*w = u := by
    rw [mul_right_comm] at h
    exact mul_inv_eq_one.mp h
  have mult : y*z = x := by rw [←hu,←hv,←hw,←Units.val_mul,he]
  exact hn (shuffle mult hz)

end TropDecodeProof
theorem Conjectures.Bsd.ClosureRcTropLinearMagCert : (Conjectures.Bsd.RcSqVfMega.Targets.TropLinearMagCertTheory) := by
  exact ⟨@TropDecodeProof.plus, @TropDecodeProof.swap, @TropDecodeProof.times,
    @TropDecodeProof.spot, @TropDecodeProof.zero, TropDecodeProof.finish,
    TropDecodeProof.mark, TropDecodeProof.force⟩
