import Mathlib

namespace SplitConicPunctures

open Polynomial

noncomputable section

def lin (R : Type) [CommRing R] (b : ℕ) : R[X] := C (b : R) * X + C 2

def Qp (R : Type) [CommRing R] (s : Multiset ℕ) : R[X] := (s.map (lin R)).prod

def emb : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (mapRingHom (Int.castRingHom ℚ))

lemma emb_injective : Function.Injective emb :=
  (RatFunc.algebraMap_injective ℚ).comp
    (Polynomial.map_injective _ (Int.castRingHom ℚ).injective_int)

lemma emb_lin (b : ℕ) : emb (lin ℤ b) = (b : RatFunc ℚ) * RatFunc.X + 2 := by
  simp [emb, lin]
  exact map_ofNat _ 2

lemma emb_X : emb X = RatFunc.X := by simp [emb]

lemma emb_int (r : ℤ) : emb (C r) = (r : RatFunc ℚ) := by simp [emb]

lemma Qp_cons (R : Type) [CommRing R] (a : ℕ) (s : Multiset ℕ) :
    Qp R (a ::ₘ s) = lin R a * Qp R s := by simp [Qp]

lemma Qp_add (R : Type) [CommRing R] (s t : Multiset ℕ) :
    Qp R (s + t) = Qp R s * Qp R t := by simp [Qp]

lemma lin_ne_zero (b : ℕ) : lin ℤ b ≠ 0 := by
  intro h
  have := congrArg (fun q => q.coeff 0) h
  simp [lin] at this

lemma Qp_ne_zero (s : Multiset ℕ) : Qp ℤ s ≠ 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [Qp]
  | cons a s ih => rw [Qp_cons]; exact mul_ne_zero (lin_ne_zero a) ih

lemma emb_Qp_ne_zero (s : Multiset ℕ) : emb (Qp ℤ s) ≠ 0 := by
  rw [Ne, ← map_zero emb]
  exact fun h => Qp_ne_zero s (emb_injective h)

lemma lin_prime {b : ℕ} (hb : Odd b) : Prime (lin ℤ b) := by
  have hb0 : (b : ℤ) ≠ 0 := by
    have := hb.pos
    omega
  have hrel : IsRelPrime (b : ℤ) (2 : ℤ) := by
    apply IsCoprime.isRelPrime
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Int.gcd (b : ℤ) ((2 : ℕ) : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]; exact Nat.coprime_two_right.mpr hb
    simpa using this
  exact (irreducible_C_mul_X_add_C hb0 hrel).prime

lemma dvd_Qp (s : Multiset ℕ) (hs : ∀ b ∈ s, Odd b) (g : ℤ[X]) (hg : g ∣ Qp ℤ s) :
    ∃ t ≤ s, Associated g (Qp ℤ t) := by
  induction s using Multiset.induction_on generalizing g with
  | empty =>
    refine ⟨0, le_rfl, ?_⟩
    have hu : IsUnit g := isUnit_of_dvd_one (by simpa [Qp] using hg)
    simpa [Qp] using associated_one_iff_isUnit.mpr hu
  | cons a s ih =>
    have hs' : ∀ b ∈ s, Odd b := fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have hpa : Prime (lin ℤ a) := lin_prime (hs a (Multiset.mem_cons_self a s))
    rw [Qp_cons] at hg
    by_cases hd : lin ℤ a ∣ g
    · obtain ⟨g', rfl⟩ := hd
      have h' : g' ∣ Qp ℤ s := (mul_dvd_mul_iff_left hpa.ne_zero).mp hg
      obtain ⟨t, ht, hass⟩ := ih hs' g' h'
      refine ⟨a ::ₘ t, Multiset.cons_le_cons a ht, ?_⟩
      rw [Qp_cons]
      exact hass.mul_left _
    · obtain ⟨c, hc⟩ := hg
      have h1 : lin ℤ a ∣ g * c := ⟨Qp ℤ s, hc.symm⟩
      rcases hpa.dvd_or_dvd h1 with h | h
      · exact absurd h hd
      · obtain ⟨c', rfl⟩ := h
        have h2 : Qp ℤ s = g * c' := by
          apply mul_left_cancel₀ hpa.ne_zero
          rw [hc]; ring
        obtain ⟨t, ht, hass⟩ := ih hs' g ⟨c', h2⟩
        exact ⟨t, ht.trans (Multiset.le_cons_self s a), hass⟩

lemma map_Qp (p : ℕ) (s : Multiset ℕ) :
    (Qp ℤ s).map (Int.castRingHom (ZMod p)) = Qp (ZMod p) s := by
  simp only [Qp, Polynomial.map_multiset_prod, Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro b _
  rw [Function.comp_apply]
  simp only [lin, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
    map_natCast, map_ofNat, Polynomial.map_natCast, Polynomial.map_ofNat]

lemma Q_props {F : Type} [Field F] (s : Multiset ℕ) (hs : ∀ b ∈ s, (b : F) ≠ 0) :
    Qp F s ≠ 0 ∧ (Qp F s).natDegree = Multiset.card s ∧
      (Qp F s).eval 0 = 2 ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp [Qp]
  | cons a s ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
    have ha := hs a (Multiset.mem_cons_self a s)
    have hdeg : (lin F a).natDegree = 1 := natDegree_linear ha
    have hl : lin F a ≠ 0 := by
      intro h
      rw [h] at hdeg
      simp at hdeg
    rw [Qp_cons]
    refine ⟨mul_ne_zero hl h1, ?_, ?_⟩
    · rw [natDegree_mul hl h1, hdeg, h2, Multiset.card_cons]
      ring
    · simp [lin, h3, pow_succ]
      ring

lemma core (p : ℕ) [hp : Fact p.Prime] (hp3 : p ≠ 3) (s s2 : Multiset ℕ)
    (hodd : ∀ b ∈ s + s2, Odd b) (hnd : ∀ b ∈ s + s2, ¬ p ∣ b)
    (m : ℕ) (hpm : p ∣ m) (g3 g2 : ℤ[X])
    (h : (2 * Qp ℤ s + (m : ℤ[X]) * g3) * g2 = Qp ℤ s * Qp ℤ s2) : False := by
  have hm : (m : ℤ[X]).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_natCast]
    obtain ⟨k, rfl⟩ := hpm
    rw [Nat.cast_mul, CharP.cast_eq_zero, zero_mul]
  have hnz : ∀ b ∈ s + s2, (b : ZMod p) ≠ 0 := fun b hb h =>
    hnd b hb ((ZMod.natCast_eq_zero_iff b p).mp h)
  have hnzs : ∀ b ∈ s, (b : ZMod p) ≠ 0 := fun b hb =>
    hnz b (Multiset.mem_add.mpr (Or.inl hb))
  have hnzs2 : ∀ b ∈ s2, (b : ZMod p) ≠ 0 := fun b hb =>
    hnz b (Multiset.mem_add.mpr (Or.inr hb))
  obtain ⟨hs0, hsd, hse⟩ := Q_props s hnzs
  obtain ⟨hs20, -, -⟩ := Q_props s2 hnzs2
  have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) h
  simp only [Polynomial.map_mul, Polynomial.map_add, hm, Polynomial.map_ofNat, map_Qp,
    zero_mul, add_zero] at hmap
  by_cases hp2 : p = 2
  · subst hp2
    have h2 : (2 : (ZMod 2)[X]) = 0 := by
      have := CharP.cast_eq_zero (ZMod 2)[X] 2
      exact_mod_cast this
    rw [h2, zero_mul, zero_mul] at hmap
    exact mul_ne_zero hs0 hs20 hmap.symm
  have two_ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)
  have hdvd : 2 * Qp ℤ s + (m : ℤ[X]) * g3 ∣ Qp ℤ (s + s2) := by
    rw [Qp_add]; exact ⟨g2, h.symm⟩
  obtain ⟨t, ht, u, hu⟩ := dvd_Qp (s + s2) hodd _ hdvd
  have hnzt : ∀ b ∈ t, (b : ZMod p) ≠ 0 := fun b hb => hnz b (Multiset.mem_of_le ht hb)
  obtain ⟨-, htd, hte⟩ := Q_props t hnzt
  obtain ⟨r, hr, hrC⟩ := Polynomial.isUnit_iff.mp u.isUnit
  have hmap2 := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hu
  rw [← hrC] at hmap2
  simp only [Polynomial.map_mul, Polynomial.map_add, hm, Polynomial.map_ofNat, map_Qp,
    zero_mul, add_zero, Polynomial.map_C] at hmap2
  have hr' : ((Int.castRingHom (ZMod p)) r) ≠ 0 := by
    rcases Int.isUnit_iff.mp hr with rfl | rfl <;> simp
  have hdeg := congrArg natDegree hmap2
  rw [htd, show (2 : (ZMod p)[X]) * Qp (ZMod p) s * C ((Int.castRingHom (ZMod p)) r) =
      C (2 * (Int.castRingHom (ZMod p)) r) * Qp (ZMod p) s by
        rw [C_mul]; simp only [map_ofNat]; ring,
    natDegree_C_mul (mul_ne_zero two_ne hr'), hsd] at hdeg
  have hev := congrArg (eval 0) hmap2
  simp only [eval_mul, eval_ofNat, eval_C, hse, hte, ← hdeg] at hev
  have hpow : (2 : ZMod p) ^ Multiset.card s ≠ 0 := pow_ne_zero _ two_ne
  have key : (2 : ZMod p) * (Int.castRingHom (ZMod p)) r = 1 := by
    apply mul_left_cancel₀ hpow
    linear_combination hev
  rcases Int.isUnit_iff.mp hr with rfl | rfl
  · simp at key
    have : ((1 : ℕ) : ZMod p) = 0 := by
      have : (2 : ZMod p) = 1 + 1 := by norm_num
      push_cast
      linear_combination key
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)
  · simp at key
    have : ((3 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -key
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp this)

open Nat.Partrec

lemma lin_emb_ne_zero (b : ℕ) : (b : RatFunc ℚ) * RatFunc.X + 2 ≠ 0 := by
  rw [← emb_lin]
  intro h
  exact lin_ne_zero b (emb_injective (h.trans (map_zero emb).symm))

def good (c : Code) (b : ℕ) : Prop :=
  0 < b ∧ ∀ q < b + 1, q.Prime → q ∣ b → q = 3 ∨ ∃ n < b + 1, (Code.evaln n c q).isSome = true

def Dset (c : Code) (x : ℤ × ℕ) : Prop := x.1 = -2 ∧ good c x.2

def gen (ab : ℤ × ℕ) : RatFunc ℚ := ((ab.2 : RatFunc ℚ) * RatFunc.X - (ab.1 : RatFunc ℚ))⁻¹

def Lset (c : Code) : Subalgebra ℤ (RatFunc ℚ) :=
  Algebra.adjoin ℤ (insert RatFunc.X (gen '' {s | Dset c s}))

lemma isSome_mono {c : Code} {k k' q : ℕ} (hk : k ≤ k') (h : (Code.evaln k c q).isSome = true) :
    (Code.evaln k' c q).isSome = true := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  exact Option.isSome_iff_exists.mpr ⟨x, Code.evaln_mono hk hx⟩

lemma code_of_re {P : ℕ → Prop} (hP : REPred P) :
    ∃ c : Code, ∀ n, P n ↔ ∃ k, (Code.evaln k c n).isSome = true := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp hP
  refine ⟨c, fun n => ?_⟩
  have h1 : P n ↔ (Code.eval c n).Dom := by
    rw [hc]
    simp only [Encodable.decode_nat, Part.coe_some, Part.bind_some, Part.map_Dom]
    exact ⟨fun h => ⟨h, trivial⟩, fun ⟨h, _⟩ => h⟩
  rw [h1, Part.dom_iff_mem]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hx
    exact ⟨k, Option.isSome_iff_exists.mpr ⟨x, hk⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hk
    exact ⟨x, Code.evaln_sound hx⟩

lemma bound {c : Code} {P : ℕ → Prop}
    (hc : ∀ n, P n ↔ ∃ k, (Code.evaln k c n).isSome = true) (m : ℕ) :
    ∃ K, ∀ q ≤ m, P q → (Code.evaln K c q).isSome = true := by
  induction m with
  | zero =>
    by_cases h0 : P 0
    · obtain ⟨k, hk⟩ := (hc 0).mp h0
      refine ⟨k, fun q hq _ => ?_⟩
      rw [Nat.le_zero.mp hq]
      exact hk
    · refine ⟨0, fun q hq hq' => ?_⟩
      rw [Nat.le_zero.mp hq] at hq'
      exact absurd hq' h0
  | succ m ih =>
    obtain ⟨K, hK⟩ := ih
    by_cases h1 : P (m + 1)
    · obtain ⟨k, hk⟩ := (hc _).mp h1
      refine ⟨max K k, fun q hq hPq => ?_⟩
      rcases Nat.lt_or_ge q (m + 1) with h | h
      · exact isSome_mono (le_max_left _ _) (hK q (by omega) hPq)
      · have hq1 : q = m + 1 := by omega
        subst hq1
        exact isSome_mono (le_max_right _ _) hk
    · refine ⟨K, fun q hq hPq => ?_⟩
      rcases Nat.lt_or_ge q (m + 1) with h | h
      · exact hK q (by omega) hPq
      · have hq1 : q = m + 1 := by omega
        subst hq1
        exact absurd hPq h1

lemma prime_iff' (q : ℕ) : q.Prime ↔ 2 ≤ q ∧ ∀ r < q, ¬ (2 ≤ r ∧ q % r = 0) := by
  rw [Nat.prime_def_lt']
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun r hr ⟨h2r, hmod⟩ => h r h2r hr (Nat.dvd_of_mod_eq_zero hmod)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun r h2r hr hd => h r hr ⟨h2r, Nat.mod_eq_zero_of_dvd hd⟩⟩

lemma primrec_good (c : Code) : PrimrecPred (good c) := by
  have hR : PrimrecRel (fun r q : ℕ => ¬ (2 ≤ r ∧ q % r = 0)) :=
    PrimrecPred.not (PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 2) Primrec.fst)
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)))
  have hpr : PrimrecPred (fun x : ℕ × ℕ => 2 ≤ x.1 ∧ ∀ r < x.1, ¬ (2 ≤ r ∧ x.1 % r = 0)) :=
    PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 2) Primrec.fst)
      (hR.forall_lt.comp Primrec.fst Primrec.fst)
  have hdv : PrimrecPred (fun x : ℕ × ℕ => x.2 % x.1 = 0) :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)
  have hS : PrimrecRel (fun (n : ℕ) (x : ℕ × ℕ) => (Code.evaln n c x.1).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp (Code.primrec_evaln.comp
      (Primrec.pair (Primrec.pair Primrec.fst (Primrec.const c))
        (Primrec.fst.comp Primrec.snd)))) (Primrec.const true)
  have hhalt : PrimrecPred (fun x : ℕ × ℕ =>
      ∃ n < x.2 + 1, (Code.evaln n c x.1).isSome = true) := by
    have h' := PrimrecRel.exists_mem_list hS
    exact (h'.comp (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
      Primrec.id).of_eq (fun x => by simp [List.mem_range])
  have hRq : PrimrecRel (fun q b : ℕ =>
      ¬ ((2 ≤ q ∧ ∀ r < q, ¬ (2 ≤ r ∧ q % r = 0)) ∧ b % q = 0) ∨
        (q = 3 ∨ ∃ n < b + 1, (Code.evaln n c q).isSome = true)) :=
    PrimrecPred.or (PrimrecPred.not (PrimrecPred.and hpr hdv))
      (PrimrecPred.or (Primrec.eq.comp Primrec.fst (Primrec.const 3)) hhalt)
  have hG : PrimrecPred (fun b : ℕ => 0 < b ∧ ∀ q < b + 1,
      ¬ ((2 ≤ q ∧ ∀ r < q, ¬ (2 ≤ r ∧ q % r = 0)) ∧ b % q = 0) ∨
        (q = 3 ∨ ∃ n < b + 1, (Code.evaln n c q).isSome = true)) :=
    PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0) Primrec.id)
      (hRq.forall_lt.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) Primrec.id)
  refine hG.of_eq fun b => ?_
  unfold good
  apply and_congr Iff.rfl
  apply forall_congr'
  intro q
  apply forall_congr'
  intro _
  rw [prime_iff', Nat.dvd_iff_mod_eq_zero]
  tauto

lemma computable_D (c : Code) : ComputablePred (Dset c) :=
  (PrimrecPred.and (Primrec.eq.comp Primrec.fst (Primrec.const (-2 : ℤ)))
    ((primrec_good c).comp Primrec.snd)).computablePred

lemma normal_form (c : Code) (f : RatFunc ℚ) (hf : f ∈ Lset c) :
    ∃ g : ℤ[X], ∃ s : Multiset ℕ, (∀ b ∈ s, good c b) ∧ f * emb (Qp ℤ s) = emb g := by
  unfold Lset at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    · exact ⟨X, 0, by simp, by simp [Qp, emb_X]⟩
    · refine ⟨1, {b}, by simpa using hb, ?_⟩
      simp only at ha
      subst ha
      have hne := lin_emb_ne_zero b
      simp only [Qp, Multiset.map_singleton, Multiset.prod_singleton, emb_lin, map_one, gen]
      push_cast
      rw [sub_neg_eq_add]
      exact inv_mul_cancel₀ hne
  | algebraMap r => exact ⟨C r, 0, by simp, by simp [Qp]⟩
  | add x y _ _ hx hy =>
    obtain ⟨g1, s1, h1, e1⟩ := hx
    obtain ⟨g2, s2, h2, e2⟩ := hy
    refine ⟨g1 * Qp ℤ s2 + g2 * Qp ℤ s1, s1 + s2, ?_, ?_⟩
    · intro b hb
      rcases Multiset.mem_add.mp hb with h | h
      exacts [h1 b h, h2 b h]
    · rw [Qp_add, map_mul, map_add, map_mul, map_mul]
      linear_combination emb (Qp ℤ s2) * e1 + emb (Qp ℤ s1) * e2
  | mul x y _ _ hx hy =>
    obtain ⟨g1, s1, h1, e1⟩ := hx
    obtain ⟨g2, s2, h2, e2⟩ := hy
    refine ⟨g1 * g2, s1 + s2, ?_, ?_⟩
    · intro b hb
      rcases Multiset.mem_add.mp hb with h | h
      exacts [h1 b h, h2 b h]
    · rw [Qp_add, map_mul, map_mul]
      linear_combination (y * emb (Qp ℤ s2)) * e1 + emb g1 * e2

lemma good_odd {P : ℕ → Prop} (hPp : ∀ p, P p → Nat.Prime p ∧ 3 < p) {c : Code}
    (hc : ∀ n, P n ↔ ∃ k, (Code.evaln k c n).isSome = true) {b : ℕ} (hb : good c b) :
    Odd b := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  have hle : 2 ≤ b := Nat.le_of_dvd hb.1 h2
  rcases hb.2 2 (by omega) Nat.prime_two h2 with h | ⟨n, _, hn⟩
  · omega
  · have := (hPp 2 ((hc 2).mpr ⟨n, hn⟩)).2
    omega

lemma necessity {P : ℕ → Prop} (hPp : ∀ p, P p → Nat.Prime p ∧ 3 < p) {c : Code}
    (hc : ∀ n, P n ↔ ∃ k, (Code.evaln k c n).isSome = true) (m : ℕ)
    (v : RatFunc ℚ × RatFunc ℚ) (h1 : v.1 ∈ Lset c) (h2 : v.2 ∈ Lset c)
    (heq : (2 + (m : RatFunc ℚ) * v.1) * v.2 = 1) :
    ∀ p : ℕ, Nat.Prime p → p ∣ m → P p ∨ p = 3 := by
  intro p hp hpm
  by_contra hcon
  push Not at hcon
  obtain ⟨hPn, hp3⟩ := hcon
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g3, s, hs, e3⟩ := normal_form c v.1 h1
  obtain ⟨g2, s2, hs2, e2⟩ := normal_form c v.2 h2
  have hgood : ∀ b ∈ s + s2, good c b := by
    intro b hb
    rcases Multiset.mem_add.mp hb with h | h
    exacts [hs b h, hs2 b h]
  have hodd : ∀ b ∈ s + s2, Odd b := fun b hb => good_odd hPp hc (hgood b hb)
  have hnd : ∀ b ∈ s + s2, ¬ p ∣ b := by
    intro b hb hpb
    have hg := hgood b hb
    have hle : p ≤ b := Nat.le_of_dvd hg.1 hpb
    rcases hg.2 p (by omega) hp hpb with h | ⟨n, _, hn⟩
    · exact hp3 h
    · exact hPn ((hc p).mpr ⟨n, hn⟩)
  have key : (2 * Qp ℤ s + (m : ℤ[X]) * g3) * g2 = Qp ℤ s * Qp ℤ s2 := by
    apply emb_injective
    simp only [map_mul, map_add, map_ofNat, map_natCast]
    linear_combination (-(m : RatFunc ℚ) * emb g2) * e3 +
      (-(2 * emb (Qp ℤ s) + (m : RatFunc ℚ) * v.1 * emb (Qp ℤ s))) * e2 +
      emb (Qp ℤ s) * emb (Qp ℤ s2) * heq
  exact core p hp3 s s2 hodd hnd m hpm g3 g2 key

lemma sufficiency {P : ℕ → Prop} {c : Code}
    (hc : ∀ n, P n ↔ ∃ k, (Code.evaln k c n).isSome = true) (m : ℕ) (hm : 0 < m)
    (hcrit : ∀ p : ℕ, Nat.Prime p → p ∣ m → P p ∨ p = 3) :
    {v : RatFunc ℚ × RatFunc ℚ | v.1 ∈ Lset c ∧ v.2 ∈ Lset c ∧
      (2 + (m : RatFunc ℚ) * v.1) * v.2 = 1}.Infinite := by
  obtain ⟨K, hK⟩ := bound hc m
  have hgood : ∀ j : ℕ, good c (m * 3 ^ (K + j)) := by
    intro j
    have h3 : 0 < 3 ^ (K + j) := by positivity
    refine ⟨Nat.mul_pos hm h3, fun q _ hq hqd => ?_⟩
    rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
    · rcases hcrit q hq h with hP | h3'
      · right
        refine ⟨K, ?_, hK q (Nat.le_of_dvd hm h) hP⟩
        have hK1 : K < 3 ^ K := Nat.lt_pow_self (by norm_num)
        have hK2 : 3 ^ K ≤ 3 ^ (K + j) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hK3 : 3 ^ (K + j) ≤ m * 3 ^ (K + j) := Nat.le_mul_of_pos_left _ hm
        omega
      · exact Or.inl h3'
    · left
      exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)
  let f : ℕ → RatFunc ℚ × RatFunc ℚ := fun j =>
    (((3 ^ (K + j) : ℕ) : RatFunc ℚ) * RatFunc.X,
      (((m * 3 ^ (K + j) : ℕ) : RatFunc ℚ) * RatFunc.X + 2)⁻¹)
  apply Set.infinite_of_injective_forall_mem (f := f)
  · intro j k hjk
    have h1 := congrArg Prod.fst hjk
    simp only [f] at h1
    have h2 := mul_right_cancel₀ RatFunc.X_ne_zero h1
    have h3 : 3 ^ (K + j) = 3 ^ (K + k) := by exact_mod_cast h2
    have h4 : K + j = K + k := Nat.pow_right_injective (show 2 ≤ 3 by norm_num) h3
    omega
  · intro j
    refine ⟨?_, ?_, ?_⟩
    · exact Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ _)
        (Algebra.subset_adjoin (Set.mem_insert _ _))
    · apply Algebra.subset_adjoin
      apply Set.mem_insert_of_mem
      refine ⟨((-2 : ℤ), m * 3 ^ (K + j)), ⟨rfl, hgood j⟩, ?_⟩
      simp only [gen, f]
      congr 1
      push_cast
      ring
    · simp only [f]
      have hne := lin_emb_ne_zero (m * 3 ^ (K + j))
      rw [show (2 + (m : RatFunc ℚ) * (((3 ^ (K + j) : ℕ) : RatFunc ℚ) * RatFunc.X)) =
        (((m * 3 ^ (K + j) : ℕ) : RatFunc ℚ) * RatFunc.X + 2) by push_cast; ring]
      exact mul_inv_cancel₀ hne

end

end SplitConicPunctures

theorem Conjectures.CenterManuscripts.SplitConicPunctures : (by
  classical
  exact ∀ P : ℕ → Prop, REPred P → (∀ p, P p → Nat.Prime p ∧ 3 < p) → ∃ D : ℤ × ℕ → Prop, ComputablePred D ∧ (∀ a b, D (a,b) → a ≠ 0 ∧ 0 < b ∧ Nat.Coprime a.natAbs b) ∧ let T : RatFunc ℚ := RatFunc.X; let L := Algebra.adjoin ℤ (insert T ((fun ab : ℤ × ℕ => ((ab.2: RatFunc ℚ)*T-ab.1)⁻¹) '' {s | D s})); ∀ m : ℕ, 0 < m → let Z := {v : RatFunc ℚ × RatFunc ℚ | v.1 ∈ L ∧ v.2 ∈ L ∧ (2+m*v.1)*v.2=1}; (Z.Nonempty ↔ (∀ p : ℕ, Nat.Prime p → p ∣ m → P p ∨ p=3)) ∧ (Z.Nonempty → Z.Infinite)) := by
  intro P hP hPp
  obtain ⟨c, hc⟩ := SplitConicPunctures.code_of_re hP
  refine ⟨SplitConicPunctures.Dset c, SplitConicPunctures.computable_D c, ?_, ?_⟩
  · rintro a b ⟨rfl, hb⟩
    refine ⟨by norm_num, hb.1, ?_⟩
    have := SplitConicPunctures.good_odd hPp hc hb
    simpa using Nat.coprime_two_left.mpr this
  · intro T L m hm Z
    have hnec : Z.Nonempty → ∀ p : ℕ, Nat.Prime p → p ∣ m → P p ∨ p = 3 := by
      rintro ⟨v, h1, h2, heq⟩
      exact SplitConicPunctures.necessity hPp hc m v h1 h2 heq
    have hinf : (∀ p : ℕ, Nat.Prime p → p ∣ m → P p ∨ p = 3) → Z.Infinite :=
      SplitConicPunctures.sufficiency hc m hm
    exact ⟨⟨hnec, fun h => (hinf h).nonempty⟩, fun h => hinf (hnec h)⟩
