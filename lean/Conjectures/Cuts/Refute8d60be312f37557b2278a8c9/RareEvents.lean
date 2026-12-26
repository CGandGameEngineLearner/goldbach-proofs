import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Entropy2

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.Book.Rare -/
noncomputable section FromC02BookRare

noncomputable section

namespace Conjectures.Bsd.BookModel.BookData
open Conjectures.Bsd.SeedC03.HeckeWeil Ent AR
open scoped Real Classical

def kick (G : Geo .single) (A B : Reg .single)
    (f : A () → B ()) : ℝ :=
  disp (0 : G A) (fun _ => f) (anch G B 1)

variable {G : Geo .single} {A B C : Reg .single}

lemma control (x : G A) (w : A () → C ()) (read : C () → B ())
    {f : A () → B ()} (h : ∀ a, read (w a) = f a) :
    disp x (fun _ => f) (anch G B 1) ≤ 4 * disp x (fun _ => w) (anch G C 1) := by
  rw [← funext h]
  exact OneTable.control x (fun _ => w) (fun _ c => Equiv.addRight (read c)) 1

lemma temper (x : G A) {t : ℝ} (hx : Lower x t) (f : Value A B) :
    disp x f (anchor 1) ≤ 2 * (√(Real.log (Nat.card (B ()))) * |1-t|) := by
  have h := disp_le x f (anchor 1) x (anchor t)
  rwa [(hx.emit_anchor f).disp, dist_self, zero_add, zero_add,
    dist_anchor, Geo.rate_eq, Reg.rate_single] at h

lemma kick_le (G : Geo .single) (A B C : Reg .single)
    {f : A () → B ()} (w : A () → C ()) (read : C () → B ())
    (h : ∀ a, read (w a) = f a) :
    kick G A B f ≤ 8 * √(Real.log (Nat.card (C ()))) := by
  refine (control (0 : G A) w read h).trans ?_
  refine (mul_le_mul_of_nonneg_left (temper _ lower_zero _)
    (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  rw [sub_zero, abs_one, mul_one]
  exact le_of_eq (by ring)

lemma withBit (x : G A) (hx : Lower x (-1))
    (w : Value A C) (hw : disp x w (anchor 1) = 0)
    {f : A () → B ()} (read : C () → B ())
    (h : ∀ a, f a ≠ 0 → read (w () a) = f a) :
    disp x (fun _ => f) (anch G B 1) ≤ 16 * √(Real.log 2) := by
  let D := Reg.make Bool
  let bit : Value A D := fun _ a => if f a = 0 then false else true
  let r : ((Reg.prod C D)) () → B () := fun p => if p.2 = true then read p.1 else 0
  have hr (a) : r ((w.pair bit) () a) = f a := by
    by_cases he : f a = 0
    · simp [r, bit, he]
    · simpa [r, bit, he] using h a he
  refine (control (C := (Reg.prod C D)) x _ r hr).trans ?_
  have hh := disp_pair x w (anchor 1) (anchor 1) bit
  rw [tensor_anchor, hw, zero_add] at hh
  refine (mul_le_mul_of_nonneg_left (hh.trans (temper x hx _))
    (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  rw [show Nat.card (D ()) = 2 by change Nat.card Bool = _; simp]
  norm_num
  exact le_of_eq (by ring)

lemma intersection (G : Geo .single) (A C B : Reg .single)
    (f : ((Reg.prod A C)) () → B ()) (r : A () → B ()) (s : C () → B ())
    (h : ∀ a, f a ≠ 0 → r a.1 = f a ∧ s a.2 = f a) :
    kick G ((Reg.prod A C)) B f ≤ 16 * √(Real.log 2) := by
  let x := (tensor (anch G A 1) (anch G C (-1)))
  let y := (tensor (anch G A (-1)) (anch G C 1))
  have hx : disp x (fun _ => f) (anch G B 1) ≤ 16 * √(Real.log 2) := by
    refine withBit x ((lower_anchor (by norm_num)).tensor (lower_anchor le_rfl))
      ((Value.comp (Value.id A) (Value.fst A C))) ?_ r (fun a ha => (h a ha).1)
    unfold x; rw [disp_fst]
    exact ((lower_anchor le_rfl).emit_anchor _).disp
  have hy : disp y (fun _ => f) (anch G B 1) ≤ 16 * √(Real.log 2) := by
    refine withBit y ((lower_anchor le_rfl).tensor (lower_anchor (by norm_num)))
      ((Value.comp (Value.id C) (Value.snd A C))) ?_ s (fun a ha => (h a ha).2)
    unfold y; rw [disp_snd]
    exact ((lower_anchor le_rfl).emit_anchor _).disp
  let t : unitInterval := ⟨1/2, by norm_num⟩
  have hh := disp_chord x (fun _ => f) (anch G B 1) y (anch G B 1) t
  have hc : chord x y t = 0 := by
    unfold x y anch; rw [chord_tensor, chord_anchor, chord_anchor]
    norm_num [t, anchor_zero]
  rw [hc, show chord (anch G B 1) (anch G B 1) t = anch G B 1 from by simp] at hh
  refine hh.trans ?_
  dsimp [t]
  linarith only [hx, hy]

lemma kick_pad (G : Geo .single) (A B C : Reg .single) (f : A () → B ()) :
    kick G ((Reg.prod A C)) B (fun a => f a.1) = kick G A B f := by
  have h := disp_fst (0 : G A) (fun _ => f) (anch G B 1) (0 : G C)
  rw [tensor_zero] at h
  exact h

lemma kick_equiv (G : Geo .single) (A B C : Reg .single)
    (e : C () ≃ A ()) (f : A () → B ()) :
    kick G C B (fun c => f (e c)) = kick G A B f := by
  have h := disp_act (B := A) (fun _ => e) (0 : G C) (fun _ => f) (anch G B 1)
  rw [Gate.act_zero] at h
  exact h.symm

lemma kick_rare (G : Geo .single) (A B C : Reg .single)
    (f : A () → B ()) (w : A () → C ()) (r : C () → B ())
    (q : A () → Prop)
    (rare : Nat.card {a // q a} * Nat.card (C ()) ^ 2 ≤ Nat.card (A ()))
    (read : ∀ a, f a ≠ 0 → q a ∧ r (w a) = f a) :
    kick G A B f ≤ 16 * √(Real.log 2) := by
  let D := (Reg.prod (((Reg.prod A C))) C)
  let S := ({a // q a} × C ()) × C ()
  obtain ⟨key⟩ : Nonempty (S ↪ A ()) := by
    let := Fintype.ofFinite S
    let := Fintype.ofFinite (A ())
    apply Function.Embedding.nonempty_of_card_le
    simp only [← Nat.card_eq_fintype_card]
    unfold S; rwa [Nat.card_prod, Nat.card_prod, mul_assoc, ← sq]
  let i : S → D () := fun a => ((a.1.1.1, a.1.2), a.2)
  let j : S → D () := fun a => ((key a, w a.1.1.1), w a.1.1.1)
  have hi : Function.Injective i := by
    intro x y h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    obtain ⟨h3,h4⟩ := Prod.mk.inj h1
    exact Prod.ext (Prod.ext (Subtype.ext h3) h4) h2
  have hj : Function.Injective j := fun _ _ h =>
    key.injective (Prod.mk.inj (Prod.mk.inj h).1).1
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair i j hi hj
  rw [← kick_pad G A B C, ← kick_pad G _ B C, ← kick_equiv G D B D (Equiv.symm e)]
  apply intersection G ((Reg.prod A C)) C B _ (fun row => r row.2) r
  intro a
  obtain ⟨x,rfl⟩ := e.surjective a
  simp only [Equiv.symm_apply_apply]
  intro hx
  obtain ⟨hq,hr⟩ := read _ hx
  let s : S := ((⟨x.1.1,hq⟩, x.1.2),x.2)
  rw [show e x = j s from he s]
  exact ⟨hr,hr⟩

variable (G)

lemma kick_add (A B : Reg .single) (f g : A () → B ()) :
    kick G A B (f + g) ≤ kick G A B f + kick G A B g :=
  disp_add (0 : G A) (fun _ => f) (fun _ => g) (anch G B 1)

lemma kick_zero (A B : Reg .single) : kick G A B 0 = 0 :=
  disp_zero (0 : G A) (anch G B 1)

lemma kick_sum (A B : Reg .single) {ι : Type} (s : Finset ι)
    (f : ι → A () → B ()) :
    kick G A B (∑ i ∈ s, f i) ≤ ∑ i ∈ s, kick G A B (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [kick_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (kick_add ..).trans (add_le_add le_rfl ih)

lemma kick_iso (A B C D : Reg .single) (f : A () → B ()) (g : C () → D ())
    (e : A () ≃ C ()) (p : B () ≃ D ()) (hp : ∀ a b, p (a+b) = p a + p b)
    (h : ∀ a, p (f a) = g (e a)) :
    kick G A B f = kick G C D g := by
  rw [← kick_equiv G C D A e, ← funext h]
  let q : RIso B D := fun _ => ⟨p,hp⟩
  have hx := disp_iso q (0 : G A) (fun _ => f) (anchor 1)
  rw [Gate.act_anchor] at hx
  exact hx.symm

lemma kick_prod (A B C D : Reg .single) (f : A () → B ()) (g : C () → D ()) :
    kick G ((Reg.prod A C)) ((Reg.prod B D)) (fun a => (f a.1,g a.2)) ^ 2 =
      kick G A B f ^ 2 + kick G C D g ^ 2 := by
  let vf : Value A B := fun _ => f
  let vg : Value C D := fun _ => g
  let p := (Gate.shear vf).prod (Gate.shear vg)
  unfold kick disp anch
  rw [← tensor_zero (G := G) (A := A) (B := C), ← tensor_anchor]
  rw [Gate.disp_congr _ _ (Gate.inter A C B D) p (by rfl) _ (Gate.act_inter ..)]
  unfold Gate.disp p
  rw [Gate.act_prod, dist_sq_tensor]

abbrev RegPi (ι : Type) [Finite ι] (A : Reg .single) :=
  Reg.of (ι → A ())

lemma kick_pi (A B : Reg .single) (f : A () → B ()) (ι : Type) [Fintype ι] :
    kick G (RegPi ι A) (RegPi ι B) (fun a i => f (a i)) ^ 2 =
      Fintype.card ι * kick G A B f ^ 2 := by
  revert ι; apply Fintype.induction_empty_option
  · intro α β _ e ih
    let := Fintype.ofEquiv β e.symm
    rw [kick_iso G _ _ (RegPi α A) (RegPi α B) _ (fun a i => f (a i))
      (e.symm.arrowCongr (Equiv.refl _)) (e.symm.arrowCongr (Equiv.refl _))
      (fun _ _ => rfl) (fun _ => rfl)]
    rw [ih, Fintype.card_congr e]
  · rw [show (fun a i => f (a i) : (PEmpty → A ()) → PEmpty → B ()) = 0
        from funext fun _ => funext fun i => i.elim, kick_zero]
    simp
  · intro α _ ih
    rw [kick_iso G _ _ ((Reg.prod A (RegPi α A))) ((Reg.prod B (RegPi α B)))
        _ (fun a => (f a.1,fun i => f (a.2 i)))
        Equiv.piOptionEquivProd Equiv.piOptionEquivProd
        (fun _ _ => rfl) (fun _ => rfl),
      kick_prod G A B (RegPi α A) (RegPi α B) f (fun a i => f (a i)),
      ih, Fintype.card_option, Nat.cast_add, Nat.cast_one]
    ring

end Conjectures.Bsd.BookModel.BookData

end
end FromC02BookRare

/- C02.Book.Info -/
noncomputable section FromC02BookInfo

noncomputable section

namespace Conjectures.Bsd.BookModel.BookData
open Conjectures.Bsd.SeedC03.HeckeWeil Ent Information
open Finset Filter Real
open scoped Classical BigOperators

section

variable {A B : Type} [Fintype A] [Nonempty A]

def factor (f : A → B) (h t : ℝ) (a : A) :=
  exp (t * (-log (mass f (f a)) - h))

lemma moment (f : A → B) {h : ℝ} (hh : info f < h) :
    ∃ t : ℝ, 0 < t ∧ (𝔼 a, factor f h t a) < 1 := by
  let g (a : A) := -log (mass f (f a)) - h
  have der : HasDerivAt (fun t => 𝔼 a, factor f h t a) (𝔼 a, g a) 0 := by
    simp_rw [Fintype.expect_eq_sum_div_card]
    apply HasDerivAt.div_const
    refine HasDerivAt.fun_sum (A := fun a t => exp (t * g a)) (fun a _ => ?_)
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (g a)).exp
  have dn : (𝔼 a, g a) < 0 := by
    simpa [g, expect_sub_distrib, info_eq_expect] using sub_neg.mpr hh
  obtain ⟨t, he, ht⟩ := ((der.tendsto_slope_zero_right.eventually
    (gt_mem_nhds dn)).and eventually_mem_nhdsWithin).exists
  change 0 < t at ht
  change t⁻¹ * (_ - _) < 0 at he
  have hz : (𝔼 a, factor f h 0 a) = 1 := by simp [factor]
  rw [hz, zero_add] at he
  exact ⟨t, ht, sub_neg.mp (neg_of_mul_neg_right he (by positivity))⟩

variable {ι : Type} [Fintype ι]

def Good (f : A → B) (h : ℝ) (b : ι → B) : Prop :=
  1 ≤ exp (Fintype.card ι * h) * ∏ i, mass f (b i)

lemma good_card [Fintype B] (f : A → B) (h : ℝ) :
    (Nat.card {b : ι → B // Good f h b} : ℝ) ≤ exp (Fintype.card ι * h) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole]
  calc
    _ ≤ ∑ b : ι → B, exp (Fintype.card ι * h) * ∏ i, mass f (b i) := by
      refine sum_le_sum fun b _ => ?_
      split
      · assumption
      · exact mul_nonneg (exp_pos _).le (prod_nonneg fun _ _ => mass_nonneg ..)
    _ = _ := by
      rw [← mul_sum, ← Fintype.prod_sum (fun (_ : ι) b => mass f b)]
      simp [sum_mass_of]

omit [Nonempty A] in
lemma bad_prob (f : A → B) (h : ℝ) {t : ℝ} (ht : 0 < t) :
    prob (fun a : ι → A => ¬Good f h (fun i => f (a i))) ≤
      (𝔼 a, factor f h t a) ^ Fintype.card ι := by
  rw [prob_eq_expect]
  calc
    _ ≤ 𝔼 a : ι → A, ∏ i, factor f h t (a i) := by
      refine expect_le_expect fun a _ => ?_
      simp only [factor, ← exp_sum, ← mul_sum]
      split
      case isFalse => exact (exp_pos _).le
      next hb =>
        have hp : 0 < ∏ i, mass f (f (a i)) := prod_pos fun _ _ => mass_pos ..
        have l : log (exp (Fintype.card ι * h) * ∏ i, mass f (f (a i))) < 0 :=
          log_neg (mul_pos (exp_pos _) hp) (lt_of_not_ge hb)
        rw [log_mul (exp_pos _).ne' hp.ne', log_exp,
          log_prod (fun _ _ => (mass_pos _ _).ne')] at l
        refine one_le_exp_iff.mpr (mul_nonneg ht.le ?_)
        rw [sum_sub_distrib, sum_neg_distrib, sum_const, card_univ, nsmul_eq_mul]
        linarith only [l]
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow,
        ← Fintype.prod_sum (fun (_ : ι) a => factor f h t a)]
      simp

def Bad (f : A → B) (h : ℝ) (a : ι → A) : Prop :=
  ¬Good f h (fun i => f (a i))

def Thin (f : A → B) (h : ℝ) (L m : ℕ) : Prop :=
  Nat.card {a : Fin L × Fin m → A // Bad f h a} * Nat.card (Fin m → B) ^ 2 ≤
    Nat.card (Fin L × Fin m → A)

lemma thin (f : A → B) {h : ℝ} (hh : info f < h) :
    ∃ L, 0 < L ∧ ∀ m, Thin f h L m := by
  obtain ⟨t,ht,he⟩ := moment f hh
  let r := 𝔼 a, factor f h t a
  have nn : 0 ≤ r := expect_nonneg fun _ _ => (exp_pos _).le
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one nn he).mul_const
    ((Nat.card B : ℝ) ^ 2)
  rw [zero_mul] at lim
  obtain ⟨L,hl,hL⟩ := ((lim.eventually (ge_mem_nhds zero_lt_one)).and
    (eventually_gt_atTop 0)).exists
  refine ⟨L,hL,fun m => ?_⟩
  let I := Fin L × Fin m
  have hs : prob (fun a : I → A => Bad f h a) * (Nat.card (Fin m → B) : ℝ)^2 ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (bad_prob (ι := I) f h ht) (sq_nonneg _)).trans ?_
    rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, ← pow_mul,
       Nat.mul_comm m 2, pow_mul, show Fintype.card I = L*m by simp [I],
       pow_mul, ← mul_pow]
    exact pow_le_one₀ (mul_nonneg (pow_nonneg nn _) (sq_nonneg _)) hl
  rw [prob, div_mul_eq_mul_div,
    div_le_one (by exact_mod_cast Nat.card_pos)] at hs
  unfold Thin; exact_mod_cast hs

end

variable (G : Geo .single) (A B : Reg .single)

def mainPart {ι : Type} [Fintype ι] (f : A () → B ()) (h : ℝ) (a : ι → A ()) : ι → B () :=
  if Good f h (fun j => f (a j)) then fun i => f (a i) else 0

lemma mainBound (ι : Type) [Fintype ι] (f : A () → B ()) {h : ℝ} (hh : 0 < h) :
    kick G (RegPi ι A) (RegPi ι B) (mainPart A B f h) ≤
      8 * √(Fintype.card ι * h + log 2) := by
  let := Fintype.ofFinite (A ())
  let := Fintype.ofFinite (B ())
  let S := {b : ι → B () // Good f h b}
  let w (a : ι → A ()) : Option S :=
    if ha : Good f h (fun j => f (a j)) then some ⟨_,ha⟩ else none
  have read (a) : ((w a).elim 0 (fun b => b.1)) = mainPart A B f h a := by
    unfold w mainPart; split <;> rfl
  refine (kick_le G (RegPi ι A) (RegPi ι B) (Reg.make (Option S)) w
    (fun b : Option S => b.elim 0 Subtype.val) read).trans ?_
  refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (by norm_num)
  change log (Nat.card (Option S)) ≤ _
  rw [log_le_iff_le_exp (by exact_mod_cast Nat.card_pos), exp_add, exp_log (by norm_num),
    Nat.card_eq_fintype_card, Fintype.card_option, Nat.cast_add, Nat.cast_one,
    ← Nat.card_eq_fintype_card, mul_two]
  exact add_le_add (good_card f h) (one_le_exp (by positivity))

variable {L m : ℕ}

def tail (f : A () → B ()) (h : ℝ) (k : Fin L)
    (a : Fin L × Fin m → A ()) : Fin L × Fin m → B () :=
  if Bad f h a then fun i => if i.1 = k then f (a i) else 0 else 0

lemma tailBound (f : A () → B ()) {h : ℝ} (th : Thin f h L m) (k : Fin L) :
    kick G (RegPi (Fin L × Fin m) A) (RegPi (Fin L × Fin m) B)
        (tail A B f h k) ≤ 16 * √(log 2) := by
  refine kick_rare G _ _ (RegPi (Fin m) B) _
    (fun a j => f (a (k,j))) (fun b i => if i.1 = k then b i.2 else 0)
    (Bad f h) th ?_
  intro a
  unfold tail
  split
  next ha =>
    refine fun _ => ⟨ha, funext ?_⟩
    rintro ⟨k',j⟩
    simp only
    split
    · subst k'; rfl
    · rfl
  next => exact fun hn => (hn rfl).elim

lemma split_word (L m : ℕ) (f : A () → B ()) (h : ℝ) :
    (fun (a : Fin L × Fin m → A ()) i => f (a i)) =
      mainPart A B f h + ∑ k, tail A B f h k := by
  funext a i
  simp only [Pi.add_apply, Finset.sum_apply]
  by_cases ha : Good f h (fun j => f (a j)) <;>
    simp [mainPart, tail, Bad, ha]

lemma kick_block (f : A () → B ()) {h : ℝ} (hp : 0 < h) (th : Thin f h L m) :
    √(L*m) * kick G A B f ≤
      8 * √(L*m*h + log 2) + L * (16 * √(log 2)) := by
  let I := Fin L × Fin m
  have nn : 0 ≤ kick G A B f := disp_nonneg _ _ _
  have e := congrArg sqrt (kick_pi G A B f I)
  rw [sqrt_sq (show 0 ≤ kick .. from disp_nonneg _ _ _),
    sqrt_mul (by positivity), sqrt_sq nn, show Fintype.card I = L*m by simp [I],
    Nat.cast_mul] at e
  rw [← e, split_word A B L m f h]
  refine (kick_add ..).trans (add_le_add ?_ ?_)
  · simpa [I] using mainBound G A B I f hp
  · refine ((kick_sum ..).trans (sum_le_sum fun k _ => tailBound G A B f th k)).trans ?_
    simp

lemma kick_base (f : A () → B ()) {h : ℝ} (hh : info f < h) :
    kick G A B f ≤ 8 * √h := by
  let := Fintype.ofFinite (A ())
  obtain ⟨L,hL,th⟩ := thin f hh
  have hp := (info_nonneg f).trans_lt hh
  have big : Tendsto (fun m : ℕ => (L:ℝ)*m) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have sq : Tendsto (fun m : ℕ => √(L*m)) atTop atTop := tendsto_sqrt_atTop.comp big
  have lim := (((big.const_div_atTop (log 2)).const_add h).sqrt.const_mul 8).add
    (sq.const_div_atTop (L * (16 * √(log 2))))
  rw [add_zero, add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with m hm
  have pos : 0 < (L:ℝ)*m := by positivity
  apply (mul_le_mul_iff_right₀ (sqrt_pos_of_pos pos)).mp
  rw [mul_add, mul_div_cancel₀ _ (sqrt_pos_of_pos pos).ne',
    mul_left_comm _ (8:ℝ), ← sqrt_mul pos.le, mul_add, mul_div_cancel₀ _ pos.ne']
  exact kick_block G A B f hp (th m)

lemma kick_info (f : A () → B ()) :
    kick G A B f ≤ 8 * √(info f) := by
  have lim : Tendsto (fun t => t) (nhdsWithin (info f) (Set.Ioi (info f))) (nhds (info f)) :=
    tendsto_id'.mpr nhdsWithin_le_nhds
  exact ge_of_tendsto (lim.sqrt.const_mul 8)
    (eventually_mem_nhdsWithin.mono fun _ ht => kick_base G A B f ht)

lemma tag_close [Conical G] {α : Type} [AddCommGroup α]
    {f g : A () → α} (hf : Uniform f) (hg : Uniform g) :
    dist (tag G A f) (tag G A g) ≤ 8 * √(info (fun a => f a - g a)) := by
  have := hf.finite
  exact (dist_tag (B := Reg.of α) G hf hg).trans (kick_info G A (Reg.of α) (fun a => f a - g a))

end Conjectures.Bsd.BookModel.BookData

end
end FromC02BookInfo
