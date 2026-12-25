import Conjectures.BenGreen.InverseSieveExceptions.SievePart001

-- SPDX-License-Identifier: Apache-2.0
/-
The inverse large sieve, after Severin Everglaise, On the inverse large sieve
(18 December 2026), https://hexagonmath.org/abs/2612.04483v1.
Formalization for the Ben Green desk. We use the registered Ostmann
quadratic sieve, character sum and abc libraries.
-/

-- Compact
/-!
A uniform finite-window exception count passes to a single quadratic over all natural inputs. Inspired by §13 of Everglaise, On the inverse large sieve, Hexagon 2612.04483v1.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open Filter Polynomial

def Fits (A : Set ℕ) (k N : ℕ) (P : ℕ → Prop) : Prop :=
  ({x ∈ A | ¬ P x} ∩ Set.Iic N).ncard ≤ k

def LocalFits (A : Set ℕ) (k : ℕ) : Prop :=
  ∃ᶠ N : ℕ in atTop, ∃ t c : ℚ, c ≠ 0 ∧ Fits A k N (Covers t c)

lemma fits_mono {A : Set ℕ} {N k : ℕ} {P Q : ℕ → Prop}
    (h : Fits A k N P) (hp : ∀ x, P x → Q x) : Fits A k N Q := by
  apply le_trans _ h
  exact Set.ncard_le_ncard (fun x hx => ⟨⟨hx.1.1,fun e => hx.1.2 (hp x e)⟩,hx.2⟩)
    ((Set.finite_Iic N).inter_of_right _)

lemma fits_global {A : Set ℕ} {k : ℕ} {P : ℕ → Prop}
    (h : ∃ᶠ N : ℕ in atTop, Fits A k N P) :
    {x ∈ A | ¬ P x}.Finite ∧ {x ∈ A | ¬ P x}.ncard ≤ k := by
  have hf : {x ∈ A | ¬ P x}.Finite := by
    by_contra hin
    obtain ⟨u,hu,huf,huc⟩ := Set.Infinite.exists_subset_ncard_eq hin (k+1)
    obtain ⟨n,hn⟩ := huf.bddAbove
    obtain ⟨N,hN,hf⟩ := frequently_atTop.mp h n
    have hh : u.ncard ≤ k := le_trans (Set.ncard_le_ncard (t:={x ∈ A | ¬ P x} ∩ Set.Iic N)
      (fun x hx => ⟨hu hx, le_trans (hn hx) hN⟩) ((Set.finite_Iic N).inter_of_right _)) hf
    omega
  obtain ⟨n,hn⟩ := hf.bddAbove
  obtain ⟨N,hN,he⟩ := frequently_atTop.mp h n
  exact ⟨hf, le_trans (Set.ncard_le_ncard (t:={x ∈ A | ¬ P x} ∩ Set.Iic N) (fun _ hx => ⟨hx, le_trans (hn hx) hN⟩)
    ((Set.finite_Iic N).inter_of_right _)) he⟩

lemma chooseSix {A : Set ℕ} {k N : ℕ} {P : ℕ → Prop}
    {m : Finset ℕ} (hm : (m : Set ℕ) ⊆ A) (hk : m.card = k+6)
    (hN : m.sup id ≤ N) (h : Fits A k N P) :
    ∃ s ∈ m.powersetCard 6, ∀ x ∈ s, P x := by
  have he : (m.filter (fun x => ¬ P x)).card ≤ k := by
    rw [← Set.ncard_coe_finset]
    apply le_trans _ h
    apply Set.ncard_le_ncard _ ((Set.finite_Iic N).inter_of_right _)
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact ⟨⟨hm hx,hx'⟩,(le_sup (f:=id) hx).trans hN⟩
  have hc := card_filter_add_card_filter_not (s:=m) P
  obtain ⟨s,hs,hs'⟩ := Finset.exists_subset_card_eq (show 6 ≤ (m.filter P).card by omega)
  exact ⟨s,mem_powersetCard.mpr ⟨hs.trans (filter_subset _ _),hs'⟩,
    fun _ hx => (mem_filter.mp (hs hx)).2⟩

lemma oftenSix {A : Set ℕ} {k : ℕ} (ha : A.Infinite) (h : LocalFits A k) :
    ∃ s : Finset ℕ, s.card = 6 ∧ (∀ a ∈ s, 0 < a) ∧
      ∃ᶠ N : ℕ in atTop, ∃ t c : ℚ, c ≠ 0 ∧ Fits A k N (Covers t c) ∧
        ∀ x ∈ s, Covers t c x := by
  obtain ⟨m,hm,hk⟩ := (ha.sdiff (Set.finite_singleton 0)).exists_subset_card_eq (k+6)
  have h' : ∃ᶠ N : ℕ in atTop, ∃ s ∈ m.powersetCard 6,
      ∃ t c : ℚ, c ≠ 0 ∧ Fits A k N (Covers t c) ∧ ∀ x ∈ s, Covers t c x := by
    refine (Frequently.and_eventually h (eventually_ge_atTop (m.sup id))).mono ?_
    rintro N ⟨⟨t,c,hc,hf⟩,hN⟩
    obtain ⟨s,hs,hS⟩ := chooseSix (fun _ hx => (hm hx).1) hk hN hf
    exact ⟨s,hs,t,c,hc,hf,hS⟩
  obtain ⟨s,hs,hS⟩ := (frequently_exists_finset _).mp h'
  obtain ⟨hsm,hsc⟩ := mem_powersetCard.mp hs
  exact ⟨s,hsc,fun _ hx => Nat.pos_of_ne_zero (hm (hsm hx)).2,hS⟩

theorem global_quadratic {A : Set ℕ} {k : ℕ} (ha : A.Infinite) (h : LocalFits A k) :
    ∃ P : ℚ[X], P.degree = 2 ∧ {x ∈ A | ¬ Hits P x}.Finite ∧
      {x ∈ A | ¬ Hits P x}.ncard ≤ k := by
  obtain ⟨s,hs,hn,hS⟩ := oftenSix ha h
  have hf := finiteShifts hs hn
  have h' : ∃ᶠ N : ℕ in atTop, ∃ t ∈ {t : ℚ | IsSquare (∏ a ∈ s, (t+(a:ℚ)))},
      ∃ c : ℚ, c ≠ 0 ∧ Fits A k N (Covers t c) ∧ ∀ x ∈ s, Covers t c x := by
    refine hS.mono ?_
    rintro N ⟨t,c,hc,hh,hx⟩
    exact ⟨t,shifts_square hs hc hx,c,hc,hh,hx⟩
  obtain ⟨t,_,ht⟩ := (frequently_exists_finite hf).mp h'
  obtain ⟨a,ha',ha''⟩ := pick_base hs t
  refine ⟨model t a,model_degree ha'',fits_global (ht.mono ?_)⟩
  rintro N ⟨c,hc,hh,hx⟩
  exact fits_mono hh fun _ hq => model_hits ha'' (pair_square hc hq (hx a ha'))

end
end Inverse47

-- Window
/-!
Translate and dilate the set so that it is positive and satisfies the residue count at every prime. A failure of the stated big-O estimate yields dense dilated windows.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open Filter

def Residues (A : Set ℕ) (p : ℕ) : Prop :=
  (Set.image (fun a : ℕ => (a : ZMod p)) A).ncard ≤ (p+1)/2

def threshold (X : ℕ) : ℝ := Real.sqrt X / (Real.log X)^100

def Sparse (A : Set ℕ) : Prop :=
  Asymptotics.IsBigO atTop (fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) threshold

def stretch (m x : ℕ) : ℕ := m*(x+1)

lemma stretch_inj {m : ℕ} (hm : 0 < m) : Function.Injective (stretch m) := by
  intro a b e
  exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hm e)

lemma stretch_range {A : Set ℕ} {m N : ℕ} (hm : 0 < m) :
    stretch m '' (A ∩ Set.Iic N) ⊆ Set.Icc 1 (stretch m N) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨Nat.mul_pos hm (Nat.succ_pos x),Nat.mul_le_mul_left _ (Nat.succ_le_succ hx.2)⟩

lemma stretch_residues {A : Set ℕ} (h : ∀ᶠ p : ℕ in atTop, p.Prime → Residues A p) :
    ∃ m : ℕ, 0 < m ∧ ∀ N p : ℕ, p.Prime → Residues (stretch m '' (A ∩ Set.Iic N)) p := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  refine ⟨m.factorial,Nat.factorial_pos _,fun N p hp => ?_⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  unfold Residues
  rw [Set.image_image]
  by_cases hmp : m ≤ p
  · have sub : (fun x : ℕ => (stretch m.factorial x : ZMod p)) '' (A ∩ Set.Iic N) ⊆
        (fun x : ZMod p => (m.factorial:ZMod p)*(x+1)) '' ((fun x : ℕ => (x:ZMod p)) '' A) := by
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨(x:ZMod p),⟨x,hx.1,rfl⟩,by simp [stretch]⟩
    exact (Set.ncard_le_ncard sub).trans ((Set.ncard_image_le (Set.toFinite _)).trans (hm p hmp hp))
  · have hz : (m.factorial:ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial hp.pos (by omega))
    have sub : (fun x : ℕ => (stretch m.factorial x : ZMod p)) '' (A ∩ Set.Iic N) ⊆
        ({0} : Set (ZMod p)) := by
      rintro _ ⟨x,_,rfl⟩
      simp [stretch,hz]
    apply (Set.ncard_le_ncard sub).trans
    rw [Set.ncard_singleton]
    have := hp.two_le
    omega

lemma threshold_stretch {m N : ℕ} (hm : 0 < m) (hn : 2 ≤ N) :
    threshold (stretch m N) ≤ Real.sqrt (2*m) * ‖threshold N‖ := by
  have h1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have h2 : (N:ℝ) ≤ stretch m N := by
    exact_mod_cast (show N ≤ stretch m N from (Nat.le_succ N).trans (Nat.le_mul_of_pos_left _ hm))
  have h3 : (stretch m N:ℝ) ≤ 2*m*(N:ℝ) := by
    unfold stretch
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg (α:=ℝ) m)]
  have hl := Real.log_pos h1
  unfold threshold
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ Real.sqrt N / (Real.log N)^100),
    ← mul_div_assoc, ← Real.sqrt_mul (by positivity)]
  exact div_le_div₀ (by positivity) (Real.sqrt_le_sqrt h3) (by positivity)
    (pow_le_pow_left₀ hl.le (Real.log_le_log (by positivity) h2) _)

lemma oftenDense {A : Set ℕ} {m : ℕ} (hm : 0 < m) (h : ¬ Sparse A) :
    ∃ᶠ N : ℕ in atTop, threshold (stretch m N) ≤
      ((stretch m '' (A ∩ Set.Iic N)).ncard:ℝ) := by
  rw [Sparse, Asymptotics.isBigO_iff, not_exists] at h
  have h' := not_eventually.mp (h (Real.sqrt (2*m)))
  refine (h'.and_eventually (eventually_ge_atTop 2)).mono ?_
  intro N hh
  obtain ⟨hN,hn⟩ := hh
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at hN
  rw [(stretch_inj hm).injOn.ncard_image]
  exact (threshold_stretch hm hn).trans (le_of_not_ge hN)

end
end Inverse47

-- Reduction
/-!
The finite inverse-sieve estimate needed to recover the exact infinite assertion.
Its parameters permit an unspecified number of exceptions, and no upper bound
on the heights of the fitted rational coefficients is necessary here.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open Filter Polynomial

def FiniteAssertion : Prop :=
  ∃ k : ℕ, ∀ᶠ X : ℕ in atTop, ∀ S : Set ℕ, S ⊆ Set.Icc 1 X →
    (∀ p : ℕ, p.Prime → Residues S p) → threshold X ≤ (S.ncard:ℝ) →
    ∃ t c : ℚ, c ≠ 0 ∧ Fits S k X (Covers t c)

lemma stretchBack {A : Set ℕ} {m N k : ℕ} {t c : ℚ} (hm : 0 < m)
    (h : Fits (stretch m '' (A ∩ Set.Iic N)) k (stretch m N) (Covers t c)) :
    Fits A k N (Covers (t/(m:ℚ)+1) (c*m)) := by
  unfold Fits at *
  rw [← (stretch_inj hm).injOn.ncard_image]
  apply le_trans _ h
  apply Set.ncard_le_ncard _ ((Set.finite_Iic _).inter_of_right _)
  rintro _ ⟨x,⟨⟨hx,hx'⟩,hN⟩,rfl⟩
  have hS : stretch m x ∈ stretch m '' (A ∩ Set.Iic N) := ⟨x,⟨hx,hN⟩,rfl⟩
  refine ⟨⟨hS,fun e => hx' ?_⟩,(stretch_range hm hS).2⟩
  unfold Covers at *
  convert e using 1
  unfold stretch
  push_cast
  field_simp
  ring

theorem frequentFits (H : FiniteAssertion) {A : Set ℕ}
    (hr : ∀ᶠ p : ℕ in atTop, p.Prime → Residues A p)
    (h : ¬ Sparse A) : ∃ k : ℕ, LocalFits A k := by
  obtain ⟨m,hm,hp⟩ := stretch_residues hr
  obtain ⟨k,hk⟩ := H
  obtain ⟨n,hn⟩ := eventually_atTop.mp hk
  refine ⟨k,((oftenDense hm h).and_eventually (eventually_ge_atTop n)).mono ?_⟩
  rintro N ⟨hN,hN'⟩
  have hn' : n ≤ stretch m N := hN'.trans
    ((Nat.le_succ N).trans (Nat.le_mul_of_pos_left _ hm))
  obtain ⟨t,c,hc,hf⟩ := hn (stretch m N) hn' _ (stretch_range hm) (hp N) hN
  exact ⟨_,_,mul_ne_zero hc (by positivity : (m:ℚ) ≠ 0),stretchBack hm hf⟩

theorem via_finite (H : FiniteAssertion) : by
  classical
  exact
    ∀ A : Set ℕ, (∀ᶠ p : ℕ in Filter.atTop, p.Prime → (Set.image (fun a : ℕ => (a : ZMod p)) A).ncard ≤ (p+1)/2) → Asymptotics.IsBigO Filter.atTop (fun X : ℕ => ((A ∩ Set.Iic X).ncard : ℝ)) (fun X : ℕ => Real.sqrt X / (Real.log X)^100) ∨ ∃ P : Polynomial ℚ, P.degree = 2 ∧ {a ∈ A | ¬ ∃ z : ℤ, (a : ℚ) = P.eval (z : ℚ)}.Finite := by
  intro A hr
  by_cases h : Sparse A
  · exact Or.inl h
  right
  by_cases ha : A.Finite
  · exact ⟨X^2, by simp, ha.subset (fun _ hx => hx.1)⟩
  obtain ⟨_,hs⟩ := frequentFits H hr h
  obtain ⟨P,hP,hf,_⟩ := global_quadratic ha hs
  exact ⟨P,hP,hf⟩

end
end Inverse47

-- AveragedLoss
/-!
Summing the loss over the marked integers. Either all singleton contributions or a fixed proportion of the high-loss primes can be retained.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann

structure Band (X k a b : ℕ) : Prop where
  lo : 3 ≤ a
  le : a ≤ b
  hi : b ≤ X
  estimate : ∀ χ : PrimitiveRealCharacter, χ.modulus ≤ 4*X^5 →
    (∑ p ∈ primeBand a b, charAt χ p / (p:ℝ)) + 2*cost X k/(a:ℝ)
      ≤ harmonic (primeBand a b)/2

structure Sample (X m : ℕ) (J D : ℤ) (S : Finset ℕ) : Prop where
  mpos : 0 < m
  msmall : m ≤ X
  dnz : D ≠ 0
  dsmall : D.natAbs ≤ X^5
  size : ∀ x ∈ S, x ≤ X
  values : ∀ x ∈ S, (value m J D x).natAbs ≤ X^5
  half : ∀ p : ℕ, p.Prime → HalfAt S p

def Useful (E : Finset ℕ) (m : ℕ) (J D : ℤ) (P : Finset ℕ) (j : ℕ) :=
  P.filter fun p => j ≤ (negativeSet m J D E p).card

variable {X m a b j M Q : ℕ} {J D : ℤ} {E S P : Finset ℕ} {R : Finset (Fin M)}

lemma lower_counts (hw : Sample X m J D S) (he : E ⊆ S)
    (hv : ∀ x ∈ E, ¬ IsSquare (value m J D x)) (h : Band X E.card a b) :
    E.card * (harmonic (primeBand a b)/4) ≤
      countMass E m J D (cleanBand a b (marked E m J D)) := by
  have hco := cost_bound (hw.mpos.trans_le hw.msmall) hw.msmall hw.dsmall
    (fun _ hx => hw.size _ (he hx)) (J:=J) (fun _ hx => hw.values _ (he hx))
  rw [count_eq, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => negMass h.lo (hv x hx) ?_ (hw.values _ (he hx)) ?_
  · exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hx)))
  intro χ hχ
  refine le_trans ?_ (h.estimate χ hχ)
  gcongr

lemma useful_upper (E : Finset ℕ) (m : ℕ) (J D : ℤ) (P : Finset ℕ) (j : ℕ) :
    countMass E m J D P ≤ (j:ℝ)*harmonic P +
      E.card*harmonic (Useful E m J D P j) := by
  unfold countMass harmonic Useful
  rw [mul_sum,mul_sum,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [div_eq_mul_inv]
  split
  · exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity))
  · next hn =>
      rw [add_zero]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (not_le.mp hn).le) (by positivity)

lemma useful_lower (hw : Sample X m J D S) (he : E ⊆ S)
    (hv : ∀ x ∈ E, ¬ IsSquare (value m J D x)) (h : Band X E.card a b)
    (hj : 8*j ≤ E.card) (hn : E.Nonempty) :
    harmonic (primeBand a b)/8 ≤
      harmonic (Useful E m J D (cleanBand a b (marked E m J D)) j) := by
  have hb := (lower_counts hw he hv h).trans (useful_upper _ _ _ _ _ j)
  have h1 := mul_le_mul (show (j:ℝ) ≤ (E.card:ℝ)/8 by
      have : (8:ℝ)*j ≤ E.card := by exact_mod_cast hj
      linarith)
    (harmonic_mono (sdiff_subset (s:=primeBand a b) (t:=holes (marked E m J D))))
    (harmonic_pos _) (by positivity)
  unfold cleanBand at *
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (card_pos.mpr hn) : (0:ℝ)<E.card)
  linarith only [hb,h1]

lemma clean_good (hw : Sample X m J D S) (h : Band X E.card a b) {p : ℕ}
    (hp : p ∈ cleanBand a b (marked E m J D)) :
    p.Prime ∧ Usable m D E p ∧ HalfAt S p ∧ p ≤ b := by
  obtain ⟨hp,ho⟩ := mem_sdiff.mp hp
  obtain ⟨hpa,hpb,hp⟩ := primeBand_mem.mp hp
  exact ⟨hp,marked_usable hp (h.lo.trans hpa) hw.mpos hw.dnz ho,hw.half p hp,hpb⟩

end
end Inverse47

-- SieveCaps
/-!
Two upper bounds on a population of points lying on the same rational quadratic.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


variable {X m a b Q j : ℕ} {S Y E : Finset ℕ} {J D : ℤ}

lemma roots_input (hw : Sample X m J D S) (hy : Y ⊆ S)
    (hj : m.Coprime J.natAbs) (hY : Y.Nonempty) (h : ∀ x ∈ Y, ∃ y, Sol m J D x y) :
    ∃ R : Finset (Fin (rootLen X m)), R.Nonempty ∧ RootSet S m J D R ∧
      (rootLen X m:ℝ)*Y.card ≤ 6*Real.sqrt X*R.card := by
  obtain ⟨b,R,hn,hc,hR⟩ := extractRoots hw.mpos hw.msmall hj hw.dnz hY
    (fun _ hx => hw.size _ (hy hx)) h
  refine ⟨R,hn,⟨b,fun i hi => ?_⟩,hc⟩
  obtain ⟨x,hx,hx'⟩ := hR i hi
  exact ⟨x,hy hx,hx'⟩

theorem singletonCap (hw : Sample X m J D S) (hy : Y ⊆ S)
    (hj : m.Coprime J.natAbs) (hY : Y.Nonempty) (h : ∀ x ∈ Y, ∃ y, Sol m J D x y)
    (he : E ⊆ S) (hv : ∀ x ∈ E, ¬ IsSquare (value m J D x))
    (hb : Band X E.card a Q) (hQ : Q^4*m ≤ X) :
    (E.card:ℝ)*(harmonic (primeBand a Q)/4)*Y.card ≤ 12*Real.sqrt X := by
  obtain ⟨R,hn,hR,hc⟩ := roots_input hw hy hj hY h
  have hP := fun (p : ℕ) (hp : p ∈ cleanBand a Q (marked E m J D)) => clean_good hw hb hp
  have hm := (lower_counts hw he hv hb).trans
    (counts_single (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2.2.2) hn he
      (fun p hp => (hP p hp).2.2.1) (fun p hp => (hP p hp).2.1) hR)
  have h1 : 1 ≤ Q := le_trans (by decide : 1 ≤ 3) (hb.lo.trans hb.le)
  exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans
    (total_bound h1 (rootLen_ge hw.mpos hQ) hn (fun p hp => (hP p hp).1) hc)

theorem productCap (hw : Sample X m J D S) (hy : Y ⊆ S)
    (hj : m.Coprime J.natAbs) (hY : Y.Nonempty) (h : ∀ x ∈ Y, ∃ y, Sol m J D x y)
    (he : E ⊆ S) (hv : ∀ x ∈ E, ¬ IsSquare (value m J D x))
    (hb : Band X E.card a b) (hQ : Q^4*m ≤ X) (hq : 2 ≤ Q)
    (hj' : 8*j ≤ E.card) (hn' : E.Nonempty)
    (hlog : (j:ℝ)*weighted (primeBand a b) ≤ Real.log Q/2) :
    Real.exp (j * (harmonic (primeBand a b)/8)) / 2 * Y.card ≤ 12*Real.sqrt X := by
  obtain ⟨R,hn,hR,hc⟩ := roots_input hw hy hj hY h
  let P := Useful E m J D (cleanBand a b (marked E m J D)) j
  have hP := fun (p : ℕ) (hp : p ∈ P) => clean_good hw hb (mem_filter.mp hp).1
  have hsub : P ⊆ primeBand a b := (filter_subset _ _).trans sdiff_subset
  have hw' := weighted_mono hsub fun p hp => (primeBand_mem.mp hp).2.2.pos
  have hm := goodProduct (j:=j) (fun p hp => (hP p hp).1) hq hn he
    (fun p hp => (hP p hp).2.2.1) (fun p hp => (hP p hp).2.1) hR
    ((mul_le_mul_of_nonneg_left hw' (by positivity)).trans hlog)
    (fun _ hp => (mem_filter.mp hp).2)
  have hu := useful_lower hw he hv hb hj' hn'
  have hb' := (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg j))) (by norm_num : (0:ℝ) ≤ 2)).trans hm
  exact (mul_le_mul_of_nonneg_right hb' (by positivity)).trans
    (total_bound (by omega : 1 ≤ Q) (rootLen_ge hw.mpos hQ) hn (fun p hp => (hP p hp).1) hc)

end
end Inverse47

-- Seed
/-!
A weak seed asks for many values in a quadratic of controlled denominator. No near-containment of the whole set is required.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open Filter
def population (S : Finset ℕ) (m : ℕ) (J D : ℤ) :=
  S.filter fun x => IsSquare (value m J D x)
def exceptions (S : Finset ℕ) (m : ℕ) (J D : ℤ) :=
  S.filter fun x => ¬ IsSquare (value m J D x)
def seedSize (X : ℕ) := Real.exp (49 / 100 * Real.log X)

structure Seed (S : Finset ℕ) (X m : ℕ) (J D : ℤ) : Prop where
  pos : 0 < m
  small : m^10 ≤ X
  cop : m.Coprime J.natAbs
  height : J.natAbs ≤ X^2
  sf : Squarefree D.natAbs
  dheight : D.natAbs ≤ X^2
  many : seedSize X ≤ ((population S m J D).card : ℝ)

def SeedBound : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, (∀ x ∈ S, 1 ≤ x ∧ x ≤ X) →
    (∀ p : ℕ, p.Prime → HalfAt S p) → threshold X ≤ (S.card:ℝ) →
    ∃ (m : ℕ) (J D : ℤ), Seed S X m J D

variable {S : Finset ℕ} {X m x : ℕ} {J D : ℤ}

lemma Seed.nonempty (h : Seed S X m J D) : (population S m J D).Nonempty := by
  apply card_pos.mp
  exact_mod_cast (Real.exp_pos _).trans_le h.many

lemma Seed.dnz (h : Seed S X m J D) : D ≠ 0 :=
  Int.natAbs_ne_zero.mp h.sf.ne_zero

lemma Seed.mle (h : Seed S X m J D) : m ≤ X :=
  (le_self_pow₀ h.pos (by decide : 10 ≠ 0)).trans h.small

lemma Seed.sol (h : Seed S X m J D) (hx : x ∈ population S m J D) :
    ∃ y, Sol m J D x y := by
  obtain ⟨z,hz⟩ := (mem_filter.mp hx).2
  unfold value at hz
  have hd : D.natAbs ∣ z.natAbs^2 := by
    rw [← Int.natAbs_pow, Int.natAbs_dvd_natAbs, sq, ← hz]
    exact dvd_mul_right ..
  obtain ⟨y,hy⟩ := Int.natAbs_dvd_natAbs.mp
    ((h.sf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hd)
  refine ⟨y.natAbs,?_⟩
  unfold Sol
  rw [Int.natAbs_sq]
  apply mul_left_cancel₀ h.dnz
  rw [hz,hy]
  ring

lemma Seed.sample (h : Seed S X m J D) (hX : 2 ≤ X) (hs : ∀ x ∈ S, x ≤ X)
    (hp : ∀ p : ℕ, p.Prime → HalfAt S p) : Sample X m J D S := by
  refine ⟨h.pos,h.mle,h.dnz,h.dheight.trans (Nat.pow_le_pow_right (by omega) (by decide)),
    hs,?_,hp⟩
  intro x hx
  have hx' : ((m:ℤ)*x+J).natAbs ≤ 2*X^2 := by
    apply (Int.natAbs_add_le ..).trans
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,two_mul,sq]
    exact Nat.add_le_add (Nat.mul_le_mul h.mle (hs x hx)) (by simpa only [sq] using h.height)
  rw [value, Int.natAbs_mul]
  calc
    _ ≤ X^2*(2*X^2) := Nat.mul_le_mul h.dheight hx'
    _ = 2*X^4 := by ring
    _ ≤ X*X^4 := Nat.mul_le_mul_right _ hX
    _ = X^5 := by ring

lemma value_covers (hm : 0 < m) (h : IsSquare (value m J D x)) :
    Covers ((J:ℚ)/m) ((D:ℚ)*m) x := by
  have e : (D:ℚ)*m*((J:ℚ)/m+x) = (value m J D x:ℚ) := by
    unfold value
    push_cast
    field_simp
    ring
  rw [Covers,e]
  exact h.map (Int.castRingHom ℚ)

end
end Inverse47

-- TwoStages
/-!
Two sieving stages turn a weak quadratic population into a uniform finite bound on exceptional points.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open Filter

def Room (X Q : ℕ) : Prop := 2 ≤ Q ∧ ∀ m : ℕ, m^10 ≤ X → Q^4*m ≤ X

def FirstStage (X : ℕ) : Prop :=
  ∃ a k Q : ℕ, Room X Q ∧ Band X k a Q ∧ (k:ℝ) ≤ threshold X / 2 ∧
    12*Real.sqrt X < (k:ℝ)*(harmonic (primeBand a Q)/4)*seedSize X

def productGain (a b j : ℕ) : ℝ :=
  Real.exp (j*(harmonic (primeBand a b)/8))/2

def SecondStage (X j : ℕ) : Prop :=
  ∃ a b Q : ℕ, Room X Q ∧ Band X (8*j) a b ∧
    (j:ℝ)*weighted (primeBand a b) ≤ Real.log Q / 2 ∧
    ¬ productGain a b j * (threshold X/2) ≤ 12*Real.sqrt X

variable {S : Finset ℕ} {X m j : ℕ} {J D : ℤ}

lemma firstGain (hf : FirstStage X) (h : Seed S X m J D) (hw : Sample X m J D S)
    (hden : threshold X ≤ (S.card:ℝ)) :
    threshold X/2 ≤ ((population S m J D).card:ℝ) := by
  obtain ⟨a,k,Q,hQ,hb,hk,hgap⟩ := hf
  have hsmall : (exceptions S m J D).card < k := by
    by_contra! he
    obtain ⟨E,hE,hk⟩ := Finset.exists_subset_card_eq he
    subst k
    have hn := singletonCap hw (filter_subset _ _) h.cop h.nonempty (fun _ hx => h.sol hx)
      (hE.trans (filter_subset _ _)) (fun _ hx => (mem_filter.mp (hE hx)).2) hb (hQ.2 _ h.small)
    exact (not_lt_of_ge hn) (hgap.trans_le (mul_le_mul_of_nonneg_left h.many
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (harmonic_pos _) (by norm_num)))))
  have hc : ((population S m J D).card:ℝ) + (exceptions S m J D).card = S.card :=
    by exact_mod_cast card_filter_add_card_filter_not (s:=S) (fun x => IsSquare (value m J D x))
  have h' : ((exceptions S m J D).card:ℝ) < k := Nat.cast_lt.mpr hsmall
  linarith

theorem fewExceptions (hj : 0 < j) (hf : FirstStage X) (hs : SecondStage X j)
    (h : Seed S X m J D) (hw : Sample X m J D S) (hden : threshold X ≤ (S.card:ℝ)) :
    (exceptions S m J D).card < 8*j := by
  have hY := firstGain hf h hw hden
  obtain ⟨a,b,Q,hQ,hb,hs'⟩ := hs
  apply lt_of_not_ge
  intro he
  obtain ⟨E,hE,hk⟩ := Finset.exists_subset_card_eq he
  have he' : E.Nonempty := card_pos.mp (hk.symm ▸ Nat.mul_pos (by decide : 0 < 8) hj)
  rw [← hk] at hb
  have hn := productCap hw (filter_subset _ _) h.cop h.nonempty (fun _ hx => h.sol hx)
    (hE.trans (filter_subset _ _)) (fun _ hx => (mem_filter.mp (hE hx)).2) hb
    (hQ.2 _ h.small) hQ.1 hk.ge he' hs'.1
  have hpos : 0 ≤ productGain a b j := div_nonneg (Real.exp_pos _).le (by norm_num)
  exact hs'.2 (le_trans (mul_le_mul_of_nonneg_left hY hpos) hn)

lemma half_finset (p : ℕ) (S : Finset ℕ) (hr : Residues (S:Set ℕ) p) : HalfAt S p := by
  rw [Residues,← Finset.coe_image,Set.ncard_coe_finset] at hr
  exact hr

theorem via_stages (hj : 0 < j) (h₁ : ∀ᶠ X : ℕ in atTop, FirstStage X)
    (h₂ : ∀ᶠ X : ℕ in atTop, SecondStage X j) (hs : SeedBound) : FiniteAssertion := by
  refine ⟨8*j,?_⟩
  filter_upwards [h₁,h₂,hs,eventually_ge_atTop (2:ℕ)] with X hf hg hS hX
  intro A ha hr hd
  have ht := (Set.finite_Icc 1 X).subset ha
  obtain ⟨S,rfl⟩ := ht.exists_finset_coe
  rw [Set.ncard_coe_finset] at hd
  have hp := fun (p : ℕ) (h : p.Prime) => half_finset p S (hr p h)
  obtain ⟨m,J,D,h⟩ := hS S (fun _ hx => ha hx) hp hd
  have hw := h.sample hX (fun _ hx => (ha hx).2) hp
  have hcard := fewExceptions hj hf hg h hw hd
  refine ⟨(J:ℚ)/m,(D:ℚ)*m,mul_ne_zero (by exact_mod_cast h.dnz) (by exact_mod_cast h.pos.ne'),?_⟩
  unfold Fits
  apply le_trans _ hcard.le
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (finite_toSet _)
  intro x hx
  exact mem_filter.mpr ⟨hx.1.1,fun he => hx.1.2 (value_covers h.pos he)⟩

end
end Inverse47

-- Ranges
/-!
Integral cutoffs and elementary asymptotic comparisons for both sieving stages.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann Filter

def cut (t : ℝ) : ℕ := ⌊Real.exp t⌋₊

lemma cut_upper (t : ℝ) : (cut t:ℝ) ≤ Real.exp t := Nat.floor_le (Real.exp_pos _).le

lemma cut_lower {t : ℝ} (ht : 1 ≤ t) : Real.exp t ≤ 2*(cut t:ℝ) := by
  have h : Real.exp t < (cut t:ℝ) + 1 := Nat.lt_floor_add_one _
  linarith [Real.add_one_le_exp t]

lemma cut_mono {s t : ℝ} (h : s ≤ t) : cut s ≤ cut t :=
  Nat.floor_mono (Real.exp_le_exp.mpr h)

lemma cut_large {t : ℝ} (ht : 2 ≤ t) : 3 ≤ cut t :=
  Nat.le_floor (by push_cast; linarith [Real.add_one_le_exp t])

lemma cut_log {t : ℝ} (ht : 1 ≤ t) :
    t - 1 ≤ Real.log (cut t) ∧ Real.log (cut t) ≤ t := by
  obtain ⟨_,hl,hu⟩ := floor_exp_log_bounds t ht
  exact ⟨le_trans (by linarith [Real.log_two_lt_d9]) hl,hu⟩

lemma cut_sqrt {t : ℝ} (ht : 1 ≤ t) : Real.exp (t/2) ≤ 2*Real.sqrt (cut t) := by
  rw [Real.exp_half]
  apply (Real.sqrt_le_iff).mpr
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact ⟨by positivity,by linarith [cut_lower ht, (Real.exp_pos t)]⟩

lemma cut_top {X : ℕ} (hX : 0 < X) {t : ℝ} (ht : t ≤ Real.log X) : cut t ≤ X := by
  have h := (cut_upper t).trans (Real.exp_le_exp.mpr ht)
  rw [Real.exp_log (by positivity)] at h
  exact_mod_cast h

lemma roomPower {Q X : ℕ} (hq : 2 ≤ Q) (hX : 0 < X) (h : Q^5 ≤ X) : Room X Q := by
  refine ⟨hq,fun m hm => ?_⟩
  apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 10 ≠ 0)).mp
  calc
    (Q^4*m)^10 = (Q^5)^8*m^10 := by ring
    _ ≤ X^8*X := Nat.mul_le_mul (Nat.pow_le_pow_left h _) hm
    _ = X^9 := by ring
    _ ≤ _ := Nat.pow_le_pow_right hX (by decide)

lemma roomCut {X : ℕ} (hX : 0 < X) (h : 10 ≤ Real.log X) :
    Room X (cut (Real.log X / 5)) := by
  apply roomPower ((by decide : 2 ≤ 3).trans (cut_large (by linarith))) hX
  have hu := pow_le_pow_left₀ (by positivity) (cut_upper (Real.log X / 5)) 5
  rw [← Real.exp_nat_mul, show (↑(5:ℕ):ℝ)*(Real.log X/5) = Real.log X by push_cast; ring,
    Real.exp_log (by positivity)] at hu
  exact_mod_cast hu

lemma eventual_exp_wins (d : ℕ) (C r : ℝ) (hr : 0 < r) :
    ∀ᶠ L : ℝ in atTop, C * L^d ≤ Real.exp (r*L) := by
  have h := (Real.tendsto_exp_div_pow_atTop d).comp (tendsto_id.const_mul_atTop hr)
  filter_upwards [h.eventually (eventually_ge_atTop (C/r^d)),eventually_gt_atTop (0:ℝ)] with L hL hl
  change C/r^d ≤ Real.exp (r*L)/(r*L)^d at hL
  rw [le_div_iff₀ (by positivity),mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')] at hL
  exact hL

lemma eventual_log (A : ℝ) : ∀ᶠ X : ℕ in atTop, A ≤ Real.log X :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop A)

lemma log_sqrt_exp {X : ℕ} (hX : 0 < X) :
    Real.sqrt X = Real.exp (Real.log X / 2) := by
  rw [Real.exp_half,Real.exp_log (by positivity)]

end
end Inverse47

-- DifferenceBand
/-!
Applying the larger sieve up to X^0.499. The Mertens estimate and the collision bound are inherited from the registered Ostmann proofs.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open Filter OAI.Ostmann

def highCount (L : ℝ) := Real.exp (999/2000 * L)
def diffBand (L : ℝ) := primeBand 10000 (cut (499/1000*L))

lemma diffBand_mem {p : ℕ} {L : ℝ} (h : p ∈ diffBand L) :
    p.Prime ∧ 10000 ≤ p ∧ p ≤ cut (499/1000*L) := by
  obtain ⟨h₁,h₂,h₃⟩ := primeBand_mem.mp h
  exact ⟨h₃,h₁,h₂⟩

lemma diffBand_mass :
    ∀ᶠ L : ℝ in atTop, 498/1000*L ≤ weighted (diffBand L) := by
  obtain ⟨C,_,hM,_⟩ := primeEstimates
  filter_upwards [eventually_ge_atTop (100000:ℝ),eventually_ge_atTop
    (1000*(1 + Real.log ((10000:ℕ):ℝ)+2*C))] with L h₁ h₂
  have h : 10000 ≤ cut (499/1000*L) := by
    apply Nat.le_floor
    push_cast
    linarith only [h₁,Real.add_one_le_exp (499/1000*L)]
  apply le_trans _ (band_weighted hM (by decide) h)
  have hg := (cut_log (show 1 ≤ 499/1000*L by linarith only [h₁])).1
  norm_num at h₂ ⊢
  linarith only [hg,h₂]

lemma diffBand_cost :
    ∀ᶠ L : ℝ in atTop, ∑ p ∈ diffBand L, Real.log p ≤ highCount L := by
  filter_upwards [eventual_exp_wins 1 1 (1/2000) (by norm_num),eventually_ge_atTop (10:ℝ)]
    with L he hl
  let Q := cut (499/1000*L)
  have hl' : 0 < L := by linarith
  have hc : (diffBand L).card ≤ Q := by
    apply le_trans (card_le_card (show diffBand L ⊆ Icc 1 Q from
      fun _ hp => mem_Icc.mpr ⟨(diffBand_mem hp).1.pos,(diffBand_mem hp).2.2⟩))
    simp
  calc
    _ ≤ ∑ _p ∈ diffBand L, L := by
      refine sum_le_sum fun p hp => ?_
      have h := diffBand_mem hp
      have hb := Real.log_le_log (Nat.cast_pos.mpr h.1.pos : (0:ℝ) < p)
        (Nat.cast_le.mpr h.2.2)
      exact hb.trans ((cut_log (by linarith : 1 ≤ 499/1000*L)).2.trans (by linarith))
    _ ≤ Real.exp (499/1000*L)*Real.exp (1/2000*L) := by
      rw [sum_const,nsmul_eq_mul]
      rw [pow_one,one_mul] at he
      exact mul_le_mul ((Nat.cast_le.mpr hc).trans (cut_upper _)) he hl'.le (by positivity)
    _ = highCount L := by rw [←Real.exp_add,highCount];congr 1;ring

lemma highCollision {S : Finset ℕ} {X : ℕ} (hx : 1 ≤ X) (hs : ∀ n ∈ S, n ≤ X)
    (hk : highCount (Real.log X) ≤ S.card)
    (hc : ∑ p ∈ diffBand (Real.log X), Real.log p ≤ highCount (Real.log X)) :
    (∑ p ∈ diffBand (Real.log X), Real.log p * collisions S p) ≤ Real.log X + 1 := by
  have hh : (0:ℝ) < S.card := lt_of_lt_of_le (Real.exp_pos _) hk
  have hn : S.Nonempty := card_pos.mp (by exact_mod_cast hh)
  refine (collisionsBound hx (fun _ hp => (diffBand_mem hp).1) hn hs).trans
    (add_le_add_right ?_ _)
  rw [one_div,inv_mul_le_iff₀ hh,mul_one]
  exact hc.trans hk

theorem few_high_rows :
    ∀ᶠ X : ℕ in atTop, ∀ (S H : Finset ℕ), (∀ x ∈ S, x ≤ X) →
      (∀ p, p.Prime → HalfAt S p) → (∀ h ∈ H, h ≤ X) →
      (∀ h ∈ H, highCount (Real.log X) ≤ (row S h).card) →
      (H.card:ℝ) < highCount (Real.log X) := by
  have hTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (1:ℕ),eventual_log 10000,
    hTop.eventually diffBand_cost,hTop.eventually diffBand_mass] with X hx hl hc hm
  intro S H hs hp hh hr
  by_contra! hk
  let L := Real.log X
  let P := diffBand L
  have hc' : ∑ p ∈ P, Real.log p ≤ highCount L := hc
  have hH : (0:ℝ) < H.card := lt_of_lt_of_le (Real.exp_pos _) hk
  have hn : H.Nonempty := card_pos.mp (by exact_mod_cast hH)
  have hr' (h : ℕ) (h₁ : h ∈ H) : (row S h).Nonempty :=
    card_pos.mp (by exact_mod_cast (Real.exp_pos _).trans_le (hr h h₁))
  have hb := combined_cost (S:=S) P
    (fun _ h => ⟨(diffBand_mem h).1,(diffBand_mem h).2.1⟩) hp hn hr'
  have hu := highCollision hx hh hk hc'
  have hu' := sum_le_sum (s := H) fun h hh' =>
    highCollision hx (fun n hn' => hs n (row_sub S h hn')) (hr h hh') hc'
  rw [sum_const,nsmul_eq_mul] at hu'
  have hup : 2013 * weighted P ≤ 1001*(L+1) := by
    apply (mul_le_mul_iff_left₀ hH).mp
    unfold weighted
    dsimp only [P,L] at *
    linarith only [hb,mul_le_mul_of_nonneg_left hu hH.le,hu']
  change 498/1000 * L ≤ weighted P at hm
  change 10000 ≤ L at hl
  linarith only [hm,hup,hl]

end
end Inverse47

-- RowEnergy
/-!
A one-sided form of Green and Harper's differenced larger sieve. The energy estimate scales with the square of the actual set size, without a separate upper bound on that size.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open Filter

lemma row_sum_id {M : Type*} [AddCommMonoid M] {X : ℕ} {S : Finset ℕ} (hs : ∀ n ∈ S, n ≤ X)
    (f : ℕ → M) :
    ∑ h ∈ range (X+1), (row S h).card • f h =
      ∑ x ∈ S, ∑ y ∈ S with x ≤ y, f (y-x) := by
  calc
    _ = ∑ h ∈ range (X+1), ∑ x ∈ S, if x+h ∈ S then f h else 0 := by
      refine sum_congr rfl fun h _ => ?_
      rw [←sum_filter,sum_const,row]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [←sum_filter]
      refine sum_bij' (fun h _ => x+h) (fun y _ => y-x) ?_ ?_ ?_ ?_ ?_
      · intro h hh
        exact mem_filter.mpr ⟨(mem_filter.mp hh).2,by omega⟩
      · intro y hy
        obtain ⟨hy,hle⟩ := mem_filter.mp hy
        have := hs y hy
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.add_sub_of_le hle]⟩
      · intro h _
        omega
      · intro y hy
        exact Nat.add_sub_of_le (mem_filter.mp hy).2
      · intro h _
        rw [Nat.add_sub_cancel_left]

lemma row_mass {X : ℕ} {S : Finset ℕ} (hs : ∀ n ∈ S, n ≤ X) :
    ∑ h ∈ range (X+1), ((row S h).card:ℝ) ≤ (S.card:ℝ)^2 := by
  have he := row_sum_id hs (fun _ => (1:ℝ))
  simp only [nsmul_eq_mul,mul_one,sum_const] at he
  rw [he]
  calc
    _ ≤ ∑ _x ∈ S, (S.card:ℝ) :=
      sum_le_sum fun _ _ => Nat.cast_le.mpr (card_filter_le ..)
    _ = _ := by rw [sum_const,nsmul_eq_mul,sq]

def rowEnergy (S : Finset ℕ) (X : ℕ) :=
  ∑ h ∈ range (X+1), ((row S h).card:ℝ)^2

theorem energy_saving :
    ∀ᶠ X : ℕ in atTop, ∀ S : Finset ℕ, (∀ x ∈ S, x ≤ X) →
      (∀ p, p.Prime → HalfAt S p) →
      rowEnergy S X ≤ 2 * highCount (Real.log X) * (S.card:ℝ)^2 := by
  filter_upwards [few_high_rows] with X hh S hs hp
  let K := highCount (Real.log X)
  have hK : 0 ≤ K := (Real.exp_pos _).le
  let H := (range (X+1)).filter fun h => K ≤ ((row S h).card:ℝ)
  have hn : (H.card:ℝ) < K := hh S H hs hp
    (fun h hx => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hx).1))
    (fun h hx => (mem_filter.mp hx).2)
  calc
    _ ≤ ∑ h ∈ range (X+1), (K * (row S h).card +
        if K ≤ ((row S h).card:ℝ) then (S.card:ℝ)^2 else 0) := by
      refine sum_le_sum fun h _ => ?_
      split
      · have hw : ((row S h).card:ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card (row_sub ..))
        exact le_add_of_nonneg_of_le (by positivity) (by gcongr)
      · next hlt =>
        rw [add_zero,sq]
        exact mul_le_mul_of_nonneg_right (lt_of_not_ge hlt).le (by positivity)
    _ = K * (∑ h ∈ range (X+1), ((row S h).card:ℝ)) + H.card * (S.card:ℝ)^2 := by
      rw [sum_add_distrib,←mul_sum,←sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ K * (S.card:ℝ)^2 + K * (S.card:ℝ)^2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left (row_mass hs) hK)
        (mul_le_mul_of_nonneg_right hn.le (sq_nonneg _))
    _ = _ := by rw [two_mul,add_mul]

end
end Inverse47

-- FourthSieve
/-!
The one-sided difference transform majorizes half the squared norm of the original Fourier sum. Apply the registered additive large sieve.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open Filter OAI.Ostmann
open scoped ComplexConjugate

def fourierSum (S : Finset ℕ) (q h : ℕ) :=
  ∑ n ∈ S, sieveAdditivePhase q h n

def rowSequence (S : Finset ℕ) (X : ℕ) (i : Fin (X+1)) : ℂ :=
  (row S i.val).card

lemma rowSequence_energy (S : Finset ℕ) (X : ℕ) :
    ∑ i, ‖rowSequence S X i‖^2 = rowEnergy S X := by
  simp only [rowSequence,Complex.norm_natCast,rowEnergy]
  exact Fin.sum_univ_eq_sum_range (fun i => ((row S i).card:ℝ)^2) (X+1)

lemma rowSequence_transform {X : ℕ} {S : Finset ℕ} (hs : ∀ n ∈ S, n ≤ X)
    (q h : ℕ) :
    additiveSieveSum (rowSequence S X) 0 q h =
      ∑ x ∈ S, ∑ y ∈ S with x ≤ y, sieveAdditivePhase q h (y-x : ℕ) := by
  rw [←row_sum_id hs (fun n => sieveAdditivePhase q h n)]
  simp only [additiveSieveSum,rowSequence,zero_add,nsmul_eq_mul]
  exact Fin.sum_univ_eq_sum_range (fun i => ((row S i).card:ℂ)*sieveAdditivePhase q h i) (X+1)

lemma upper_triangle (S : Finset ℕ) (z : ℕ → ℂ) :
    ‖∑ x ∈ S, z x‖^2 ≤ 2 * (∑ x ∈ S, ∑ y ∈ S with x ≤ y, z y * star (z x)).re := by
  let d (x y : ℕ) := (z y * star (z x)).re
  have hd (x y : ℕ) : d x y = d y x := by
    simp only [d, Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have h (x : ℕ) : 0 ≤ d x x := by
    simp only [d, Complex.star_def,Complex.mul_conj',←Complex.ofReal_pow,Complex.ofReal_re]
    positivity
  have e : ‖∑ x ∈ S, z x‖^2 = ∑ x ∈ S, ∑ y ∈ S, d x y := by
    rw [←Complex.ofReal_re (‖∑ x ∈ S, z x‖^2),Complex.ofReal_pow,←Complex.mul_conj',
      ←Complex.star_def,star_sum,mul_sum]
    simp only [sum_mul,Complex.re_sum,d]
  rw [e,two_mul]
  simp only [Complex.re_sum,sum_filter,apply_ite Complex.re,Complex.zero_re]
  let F (x y : ℕ) := if x ≤ y then d x y else 0
  change _ ≤ (∑ x ∈ S, ∑ y ∈ S, F x y) + ∑ x ∈ S, ∑ y ∈ S, F x y
  conv_rhs => rhs;rw [sum_comm]
  rw [←sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [←sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rcases lt_trichotomy x y with hxy|rfl|hyx
  · simp [F,hxy.le,not_le.mpr hxy]
  · simpa only [F,le_refl,ite_true,le_add_iff_nonneg_left] using h x
  · simp only [F,not_le.mpr hyx,ite_false,hyx.le,ite_true,zero_add,(hd x y).le]

lemma phase_diff (q h : ℕ) {x y : ℕ} (hxy : x ≤ y) :
    sieveAdditivePhase q h y * star (sieveAdditivePhase q h x) =
      sieveAdditivePhase q h (y-x : ℕ) := by
  have e (n : ℕ) := sieveAdditivePhase_eq_half q h 0 n
  simp only [Int.cast_zero,zero_add] at e
  rw [e y,e x,sieveHalfPhase_difference,e,Nat.cast_sub hxy]
  congr 1;ring

lemma fourier_row_bound {S : Finset ℕ} {X : ℕ} (hs : ∀ n ∈ S, n ≤ X) (q h : ℕ) :
    ‖fourierSum S q h‖^4 ≤ 4*‖additiveSieveSum (rowSequence S X) 0 q h‖^2 := by
  have e : additiveSieveSum (rowSequence S X) 0 q h =
      ∑ x ∈ S, ∑ y ∈ S with x ≤ y, sieveAdditivePhase q h y * star (sieveAdditivePhase q h x) := by
    rw [rowSequence_transform hs]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ hy => (phase_diff q h (mem_filter.mp hy).2).symm
  have ha := upper_triangle S (fun n => sieveAdditivePhase q h n)
  rw [←e] at ha
  have he := ha.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num))
  have hi := pow_le_pow_left₀ (sq_nonneg _) he 2
  rw [←pow_mul,mul_pow] at hi
  norm_num only [Nat.reduceMul, OfNat.ofNat] at hi
  simpa only [show (2:ℝ)^2 = 4 by norm_num,fourierSum] using hi

theorem fourthSieve :
    ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ), (∀ x ∈ S, x ≤ X) →
      (∀ p, p.Prime → HalfAt S p) → ∀ Q : ℕ, 1 ≤ Q →
      (∑ q ∈ Icc 1 Q, ∑ h ∈ reducedNumerators q, ‖fourierSum S q h‖^4) ≤
        8 * (X + 1 + (Q:ℝ)^2) * highCount (Real.log X) * (S.card:ℝ)^2 := by
  filter_upwards [energy_saving] with X he S hs hp Q hq
  have hi := publishedAdditiveLargeSieve (X+1) Q (by omega) hq 0 (rowSequence S X)
  rw [rowSequence_energy,Nat.cast_add,Nat.cast_one] at hi
  have ht := hi.trans (mul_le_mul_of_nonneg_left (he S hs hp) (by positivity))
  apply le_trans (sum_le_sum fun q _ => sum_le_sum fun h _ => fourier_row_bound hs q h)
  simp_rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 4 by norm_num)).trans_eq (by ring)

end
end Inverse47

-- SparseFourier
/-!
Cauchy–Schwarz bounds for removing a sparse family of Fourier coefficients at reduced fractions.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open OAI.Ostmann Filter

lemma support_cost {α : Type*} {T : Finset α} (f g : α → ℂ)
    (hf : ∑ t ∈ T, ‖f t‖^2 ≤ 4) :
    ‖∑ t ∈ T, f t * g t‖ ^ 2 ≤ 4 * ∑ t ∈ T, ‖g t‖ ^ 2 := by
  have h := norm_sum_le T (fun t => f t*g t)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    ((sum_mul_sq_le_sq_mul_sq T (fun t => ‖f t‖) (fun t => ‖g t‖)).trans
      (mul_le_mul_of_nonneg_right hf (by positivity)))

def truncatedCost (S : Finset ℕ) (q : ℕ) (T : Finset ℕ) (f : ℕ → ℂ) :=
  ‖∑ t ∈ T, f t * fourierSum S q t‖

lemma truncation_one {S : Finset ℕ} {q : ℕ} {T : Finset ℕ} {R : ℝ}
    (hr : (T.card:ℝ) ≤ R) (ht : T ⊆ reducedNumerators q) :
    (∑ t ∈ T, ‖fourierSum S q t‖^2)^2 ≤ R * ∑ t ∈ reducedNumerators q, ‖fourierSum S q t‖^4 := by
  have h := sq_sum_le_card_mul_sum_sq (s := T) (f := fun t => ‖fourierSum S q t‖^2)
  simp only [←pow_mul,show 2*2=4 by decide] at h
  refine h.trans (mul_le_mul hr ?_ (by positivity) (le_trans (by positivity) hr))
  exact sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by positivity)

lemma truncation_many {S E : Finset ℕ} {Q : ℕ} {T : ℕ → Finset ℕ} {R : ℝ}
    (hR : 0 ≤ R) (he : E ⊆ Icc 1 Q) (hr : ∀ q ∈ E, ((T q).card:ℝ) ≤ R)
    (ht : ∀ q ∈ E, T q ⊆ reducedNumerators q) :
    (∑ q ∈ E, ∑ t ∈ T q, ‖fourierSum S q t‖^2)^2 ≤
      E.card * (R * ∑ q ∈ Icc 1 Q, ∑ t ∈ reducedNumerators q, ‖fourierSum S q t‖^4) := by
  have h := sq_sum_le_card_mul_sum_sq (s:=E)
    (f:=fun q => ∑ t ∈ T q, ‖fourierSum S q t‖^2)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [mul_sum]
  refine le_trans (sum_le_sum fun q hq => truncation_one (S := S)
    (hr q hq) (ht q hq)) ?_
  exact sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity)

lemma sparse_cost {E : Finset ℕ} {Q : ℕ} {T : ℕ → Finset ℕ} {R : ℝ}
    (S : Finset ℕ) (f : ℕ → ℕ → ℂ)
    (hR : 0 ≤ R) (he : E ⊆ Icc 1 Q) (hr : ∀ q ∈ E, ((T q).card:ℝ) ≤ R)
    (ht : ∀ q ∈ E, T q ⊆ reducedNumerators q) (hf : ∀ q ∈ E, ∑ t ∈ T q, ‖f q t‖^2 ≤ 4) :
    (∑ q ∈ E, truncatedCost S q (T q) (f q))^4 ≤
      16*(Q:ℝ)^3*R * ∑ q ∈ Icc 1 Q, ∑ t ∈ reducedNumerators q, ‖fourierSum S q t‖^4 := by
  have hs := sq_sum_le_card_mul_sum_sq (s := E)
    (f := fun q => truncatedCost S q (T q) (f q))
  have hh := hs.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun q hq => support_cost (f q) (fourierSum S q) (hf q hq)) (by positivity))
  rw [←mul_sum] at hh
  have hc : (E.card:ℝ) ≤ Q := Nat.cast_le.mpr ((card_le_card he).trans (by simp))
  rw [show 4=2*2 by decide,pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) hh 2).trans ?_
  rw [mul_pow,mul_pow]
  have h := truncation_many (S:=S) hR he hr ht
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg _))
    (sq_nonneg _)) ?_
  calc
    _ ≤ (Q:ℝ)^2 * (4^2 * (Q * (R * ∑ q ∈ Icc 1 Q, ∑ t ∈ reducedNumerators q,
          ‖fourierSum S q t‖^4))) := by gcongr
    _ = _ := by ring

theorem sparseFourth :
    ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ), (∀ x ∈ S, x ≤ X) →
      (∀ p, p.Prime → HalfAt S p) → ∀ Q : ℕ, 1 ≤ Q →
      ∀ (E : Finset ℕ) (T : ℕ → Finset ℕ) (f : ℕ → ℕ → ℂ) (R : ℝ),
        0 ≤ R → E ⊆ Icc 1 Q → (∀ q ∈ E, ((T q).card:ℝ) ≤ R) →
        (∀ q ∈ E, T q ⊆ reducedNumerators q) → (∀ q ∈ E, ∑ t ∈ T q, ‖f q t‖^2 ≤ 4) →
        (∑ q ∈ E, truncatedCost S q (T q) (f q))^4 ≤
          128*(Q:ℝ)^3*R*(X+1+(Q:ℝ)^2)*highCount (Real.log X)*(S.card:ℝ)^2 := by
  filter_upwards [fourthSieve] with X h S hs hp Q hq E T f R hR he hr ht hf
  refine (sparse_cost S f hR he hr ht hf).trans ?_
  exact (mul_le_mul_of_nonneg_left (h S hs hp Q hq) (by positivity)).trans_eq (by ring)

end
end Inverse47

-- Truncation
/-!
Uniform truncation for moduli a little above or below √X. The cutoff and discarded-frequency count are chosen independently of the admissible set.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open Filter OAI.Ostmann

lemma exp_threshold :
    ∀ᶠ X : ℕ in atTop, Real.exp (49999/100000 * Real.log X) ≤ threshold X := by
  have hTop := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (1:ℕ),
    hTop.eventually (eventual_exp_wins 100 1 (1/100000) (by norm_num))] with X hX hp
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  change 1*(Real.log X)^100 ≤ Real.exp (1/100000 * Real.log X) at hp
  rw [one_mul] at hp
  rw [threshold,log_sqrt_exp (by omega),le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le).trans_eq ?_
  rw [←Real.exp_add]
  congr 1;ring

lemma sparse_numerical {L Q X N : ℝ} (hl : 4000000 ≤ L) (hQ : 0 ≤ Q)
    (hq : Q ≤ Real.exp (50001/100000 * L)) (hx : X = Real.exp L)
    (hN : Real.exp (49999/100000 * L) ≤ N) :
    128*Q^3*Real.exp (1/10000*L)*(X+1+Q^2)*highCount L*N^2 ≤
      (Real.exp (49995/100000*L)*N)^4 := by
  have hu : X+1+Q^2 ≤ 3 * Real.exp (100002/100000 * L) := by
    have hc : X ≤ Real.exp (100002/100000*L) := hx.trans_le
      (Real.exp_le_exp.mpr (by linarith only [hl]))
    have hc' : 1 ≤ Real.exp (100002/100000 * L) := Real.one_le_exp (by linarith)
    have hd := pow_le_pow_left₀ hQ hq 2
    rw [←Real.exp_nat_mul,show ((2:ℕ):ℝ)*(50001/100000*L) = 100002/100000*L
      by push_cast;ring] at hd
    linarith only [hc,hc',hd]
  have hw : 384 ≤ Real.exp (1/10000 * L) := by
    linarith only [hl,Real.add_one_le_exp (1/10000*L)]
  have hp : 0 < N := lt_of_lt_of_le (Real.exp_pos _) hN
  have h₁ : 0 ≤ X := hx.symm ▸ (Real.exp_nonneg _)
  have hh : 0 ≤ highCount L := (Real.exp_pos _).le
  rw [mul_pow,show N^4 = N^2 * N^2 by ring,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc
    _ ≤ 128*(Real.exp (50001/100000 * L))^3*Real.exp (1/10000*L)*
        (3*Real.exp (100002/100000*L))*highCount L := by gcongr
    _ = 384 * Real.exp (299965/100000 * L) := by
      rw [highCount,←Real.exp_nat_mul,show 299965/100000*L =
        ((3:ℕ):ℝ)*(50001/100000*L) + 1/10000*L + 100002/100000*L + 999/2000*L
        by push_cast;ring]
      simp only [Real.exp_add]
      ring
    _ ≤ Real.exp (1/10000*L)*Real.exp (299965/100000*L) := by gcongr
    _ ≤ (Real.exp (49995/100000*L))^4 * (Real.exp (49999/100000*L))^2 := by
      rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
      push_cast
      linarith only [hl]
    _ ≤ _ := by gcongr

theorem sparseTruncation :
    ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ), (∀ x ∈ S, x ≤ X) →
      (∀ p, p.Prime → HalfAt S p) → threshold X ≤ (S.card:ℝ) →
      ∀ Q : ℕ, 1 ≤ Q → (Q:ℝ) ≤ Real.exp (50001/100000*Real.log X) →
      ∀ (E : Finset ℕ) (T : ℕ → Finset ℕ) (f : ℕ → ℕ → ℂ),
        E ⊆ Icc 1 Q →
        (∀ q ∈ E, ((T q).card:ℝ) ≤ Real.exp (1/10000 * Real.log X)) →
        (∀ q ∈ E, T q ⊆ reducedNumerators q) → (∀ q ∈ E, ∑ t ∈ T q, ‖f q t‖^2 ≤ 4) →
        (∑ q ∈ E, truncatedCost S q (T q) (f q)) ≤
          Real.exp (49995/100000*Real.log X)*S.card := by
  filter_upwards [sparseFourth,exp_threshold,eventual_log 4000000,eventually_gt_atTop (0:ℕ)]
    with X h he hl hX S hs hp hd Q hQ hq E T f hE hr ht hf
  have hh := h S hs hp Q hQ E T f _ (by positivity) hE hr ht hf
  have h₄ := hh.trans (sparse_numerical hl (Nat.cast_nonneg _) hq
    (Real.exp_log (by positivity : (0:ℝ)<X)).symm (he.trans hd))
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h₄

end
end Inverse47

-- Masks
/-!
Half-size local sieve tests from §2 of S. Everglaise, On the inverse large sieve, Hexagon 2612.04483v1. We use probability-normalized Fourier coefficients.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open OAI.Ostmann
open scoped ComplexConjugate

def Masks (S : Finset ℕ) (A : ∀ p : ℕ, Finset (ZMod p)) :=
  ∀ p : ℕ, p.Prime → classesAt S p ⊆ A p ∧ (A p).card = (p+1)/2

lemma masks_exist {S : Finset ℕ} (h : ∀ p, p.Prime → HalfAt S p) : ∃ A, Masks S A := by
  have hh (p : ℕ) : ∃ A : Finset (ZMod p), p.Prime →
      classesAt S p ⊆ A ∧ A.card = (p+1)/2 := by
    by_cases hp : p.Prime
    · let _ : NeZero p := ⟨hp.ne_zero⟩
      have hh : (p+1)/2 ≤ Fintype.card (ZMod p) := by rw [ZMod.card]; omega
      obtain ⟨A,hA⟩ := exists_superset_card_eq (s := classesAt S p) (h p hp) hh
      exact ⟨A,fun _ => hA⟩
    · exact ⟨∅,fun he => (hp he).elim⟩
  choose A ha using hh
  exact ⟨A,ha⟩

variable {p : ℕ}
def ratio (A : Finset (ZMod p)) : ℝ := A.card / ((p:ℝ)-A.card)
def test (A : Finset (ZMod p)) (x : ZMod p) : ℂ :=
  if x ∈ A then 1 else -(ratio A:ℂ)

lemma ratio_id {A : Finset (ZMod p)} (ha : A.card < p) :
    ((p:ℝ)-A.card) * ratio A = A.card := by
  unfold ratio
  have : 0 < (p:ℝ)-A.card := sub_pos.mpr (by exact_mod_cast ha)
  field_simp

lemma ratio_control {A : Finset (ZMod p)} (hp : 3 ≤ p) (hc : A.card = (p+1)/2) :
    0 ≤ ratio A ∧ ratio A ≤ 2 ∧ ratio A ≤ 1+4/(p:ℝ) := by
  have ha : 0 < (p:ℝ)-A.card := sub_pos.mpr (by exact_mod_cast (show A.card < p by omega))
  have h₂ : 2*(A.card:ℝ) ≤ p+1 := by exact_mod_cast (show 2*A.card ≤ p+1 by omega)
  have hp' : 3 ≤ (p:ℝ) := by exact_mod_cast hp
  unfold ratio
  refine ⟨by positivity,(div_le_iff₀ ha).mpr (by linarith),?_⟩
  rw [div_le_iff₀ ha,add_mul,one_mul,div_mul_eq_mul_div,←sub_le_iff_le_add',le_div_iff₀ (by linarith)]
  nlinarith only [hp',h₂,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) p)]

lemma test_norm {A : Finset (ZMod p)} (hp : 3 ≤ p) (hc : A.card = (p+1)/2) (x : ZMod p) :
    ‖test A x‖ ≤ 1+4/(p:ℝ) := by
  obtain ⟨h₀,_,hu⟩ := ratio_control hp hc
  unfold test
  split
  · rw [norm_one]
    exact le_add_of_nonneg_right (by positivity)
  · rwa [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₀]

variable [NeZero p]
lemma mask_sum {A : Finset (ZMod p)} (ha : A.card < p) :
    ∑ x, test A x = 0 := by
  have ht (x : ZMod p) : test A x =
      (if x ∈ A then 1 + (ratio A:ℂ) else 0) - (ratio A:ℂ) := by unfold test;split <;> ring
  simp_rw [ht]
  rw [sum_sub_distrib,sum_ite_mem,univ_inter,sum_const,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,nsmul_eq_mul]
  have h : ((p:ℂ)-A.card)*ratio A = A.card := by exact_mod_cast ratio_id ha
  linear_combination -h

lemma mask_energy {A : Finset (ZMod p)} (ha : A.card < p) :
    ∑ x, ‖test A x‖^2 = (p:ℝ)*ratio A := by
  have ht (x : ZMod p) : ‖test A x‖^2 =
      (if x ∈ A then 1 - (ratio A)^2 else 0) + (ratio A)^2 := by
    unfold test
    split <;> simp [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp_rw [ht]
  rw [sum_add_distrib,sum_ite_mem,univ_inter,sum_const,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,nsmul_eq_mul]
  linear_combination (ratio A-1) * (ratio_id ha)

def coeff (A : Finset (ZMod p)) := additiveFourier (test A)
def massAt (A : Finset (ZMod p)) (u : ZMod p) := ‖coeff A u‖^2

lemma coeff_zero {A : Finset (ZMod p)} (ha : A.card < p) : coeff A 0 = 0 := by
  simp [coeff,additiveFourier_apply,mask_sum ha]

lemma coeff_neg (A : Finset (ZMod p)) (u : ZMod p) :
    coeff A (-u) = conj (coeff A u) := by
  have h := additiveFourier_conj (test A) (-u)
  have he : (fun x => conj (test A x)) = test A := by
    funext x
    unfold test
    split <;> simp
  rw [he,neg_neg] at h
  exact h

lemma massAt_nonneg (A : Finset (ZMod p)) (u : ZMod p) : 0 ≤ massAt A u := sq_nonneg _

lemma coeff_total {A : Finset (ZMod p)} (ha : A.card < p) :
    ∑ u, massAt A u = ratio A := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  unfold massAt coeff
  rw [additiveFourier_parseval,mask_energy ha,←mul_assoc,inv_mul_cancel₀ hp,one_mul]

end
end Inverse47

-- PairCRT
/-!
Factor the coefficients on a product and express the physical sum at natural numbers entirely in reduced frequencies.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open OAI.Ostmann
open scoped ComplexConjugate

lemma zmod_range {q : ℕ} [NeZero q] {R : Type*} [AddCommMonoid R] (f : ZMod q → R) :
    ∑ t ∈ range q, f t = ∑ t, f t := by
  refine sum_bij' (fun t _ => (t:ZMod q)) (fun a _ => a.val)
    (fun _ _ => mem_univ _) (fun a _ => mem_range.mpr a.val_lt) ?_ ?_ (fun _ _ => rfl)
  · exact fun _ ht => ZMod.val_cast_of_lt (mem_range.mp ht)
  · exact fun a _ => ZMod.natCast_zmod_val a

variable {p d : ℕ} [Fact p.Prime] [Fact d.Prime]

omit [Fact d.Prime] in
lemma nz_left (h : p.Coprime d) : (d:ZMod p) ≠ 0 :=
  ((ZMod.isUnit_iff_coprime d p).mpr h.symm).ne_zero

def pairIndex (h : p.Coprime d) : ZMod (p*d) ≃ ZMod p × ZMod d :=
  (ZMod.chineseRemainder h).toEquiv.trans (Equiv.prodCongr
    (Equiv.mulLeft₀ (d:ZMod p)⁻¹ (inv_ne_zero (nz_left h)))
    (Equiv.mulLeft₀ (p:ZMod d)⁻¹ (inv_ne_zero (nz_left h.symm))))

lemma pairIndex_def (h : p.Coprime d) (t : ZMod (p*d)) :
    pairIndex h t = ((d:ZMod p)⁻¹ * ((ZMod.chineseRemainder h) t).1,
      (p:ZMod d)⁻¹ * ((ZMod.chineseRemainder h) t).2) := rfl

lemma pairIndex_nat (h : p.Coprime d) (t : ℕ) :
    pairIndex h t = ((d:ZMod p)⁻¹ * t,(p:ZMod d)⁻¹ * t) := by
  rw [pairIndex_def,map_natCast]
  rfl

lemma pairIndex_neg (h : p.Coprime d) (t : ZMod (p*d)) :
    pairIndex h (-t) = -pairIndex h t := by
  rw [pairIndex_def,pairIndex_def,map_neg]
  simp

lemma pair_sum_product {R : Type*} [CommSemiring R] (h : p.Coprime d)
    (f : ZMod p → R) (g : ZMod d → R) :
    (∑ t, f (pairIndex h t).1 * g (pairIndex h t).2) = (∑ u, f u)*(∑ v, g v) := by
  have he := Equiv.sum_comp (pairIndex h) (fun z => f z.1 * g z.2)
  rw [he,Fintype.sum_prod_type]
  simp only [sum_mul,mul_sum]
  exact sum_comm

def pairCoeff (h : p.Coprime d) (A : Finset (ZMod p)) (B : Finset (ZMod d))
    (t : ZMod (p*d)) :=
  coeff A (pairIndex h t).1 * coeff B (pairIndex h t).2

lemma pairCoeff_neg (h : p.Coprime d) (A : Finset (ZMod p)) (B : Finset (ZMod d))
    (t : ZMod (p*d)) : pairCoeff h A B (-t) = conj (pairCoeff h A B t) := by
  simp [pairCoeff,pairIndex_neg,coeff_neg]

lemma pairCoeff_energy (h : p.Coprime d) {A : Finset (ZMod p)} {B : Finset (ZMod d)}
    (ha : A.card < p) (hb : B.card < d) :
    ∑ t, ‖pairCoeff h A B t‖^2 = ratio A * ratio B := by
  simp only [pairCoeff,norm_mul,mul_pow]
  exact (pair_sum_product h (massAt A) (massAt B)).trans
    (congrArg₂ (· * ·) (coeff_total ha) (coeff_total hb))

lemma pairCoeff_zero (h : p.Coprime d) {A : Finset (ZMod p)} {B : Finset (ZMod d)}
    (ha : A.card < p) (hb : B.card < d)
    (t : ℕ) (ht : ¬t.Coprime (p*d)) : pairCoeff h A B t = 0 := by
  rw [pairCoeff,pairIndex_nat]
  rw [Nat.coprime_mul_iff_right] at ht
  by_cases he : (t:ZMod p) = 0
  · simp [he,coeff_zero ha]
  have h₁ := (ZMod.isUnit_iff_coprime t p).mp (isUnit_iff_ne_zero.mpr he)
  have h₂ : (t:ZMod d) = 0 := by
    by_contra hw
    exact ht ⟨h₁,(ZMod.isUnit_iff_coprime t d).mp (isUnit_iff_ne_zero.mpr hw)⟩
  simp [h₂,coeff_zero hb]

lemma pairEval (h : p.Coprime d) {A : Finset (ZMod p)} {B : Finset (ZMod d)}
    (ha : A.card < p) (hb : B.card < d) (n : ℕ) :
    ∑ t ∈ reducedNumerators (p*d), pairCoeff h A B t * sieveAdditivePhase (p*d) t n =
      test A n * test B n := by
  let e := ZMod.chineseRemainder h
  let f (a : ZMod (p*d)) := test A (e a).1 * test B (e a).2
  have he : f n = test A n * test B n := by dsimp [f];rw [map_natCast];rfl
  rw [←he,additiveFourier_inversion f n,←zmod_range (fun t => additiveFourier f t * ZMod.stdAddChar (t * (n:ZMod (p*d))))]
  refine Eq.trans (b := ∑ t ∈ range (p*d), pairCoeff h A B t * sieveAdditivePhase (p*d) t n) ?_ (sum_congr rfl ?_)
  · exact sum_subset (filter_subset ..) (fun t htr ht => by
      rw [pairCoeff_zero h ha hb t (fun hc => ht (mem_filter.mpr ⟨htr,hc⟩)),zero_mul])
  · intro t _
    rw [sieveAdditivePhase_eq_stdAddChar,Int.cast_natCast]
    congr 1
    exact (additiveFourier_crt h (test A) (test B) t).symm

end
end Inverse47

-- GiantCut
/-!
Truncate the two-prime product on the rectangle where both local Fourier masses are large. Use the total energy to count the discarded numerators.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open OAI.Ostmann
open scoped ComplexConjugate

abbrev MasksFamily := ∀ p : ℕ, Finset (ZMod p)
structure Giant where
  p : ℕ
  d : ℕ
  pprime : p.Prime
  dprime : d.Prime
  cop : p.Coprime d
  plo : 3 ≤ p
  dlo : 3 ≤ d

instance (w : Giant) : Fact w.p.Prime := ⟨w.pprime⟩
instance (w : Giant) : Fact w.d.Prime := ⟨w.dprime⟩
abbrev Giant.size (w : Giant) := w.p*w.d

def heavy (A : MasksFamily) (w : Giant) (δ : ℝ) (t : ZMod w.size) : Prop :=
  δ < massAt (A w.p) (pairIndex w.cop t).1 ∧
  δ < massAt (A w.d) (pairIndex w.cop t).2

def deleted (A : MasksFamily) (w : Giant) (δ : ℝ) :=
  (reducedNumerators w.size).filter fun t : ℕ => heavy A w δ t

def raw (A : MasksFamily) (w : Giant) :=
  pairCoeff w.cop (A w.p) (A w.d)

def kept (A : MasksFamily) (w : Giant) (δ : ℝ) (t : ZMod w.size) : ℂ :=
  if heavy A w δ t then 0 else raw A w t

lemma kept_neg (A : MasksFamily) (w : Giant) (δ : ℝ) (t : ZMod w.size) :
    kept A w δ (-t) = conj (kept A w δ t) := by
  have he : heavy A w δ (-t) ↔ heavy A w δ t := by
    simp [heavy,pairIndex_neg,massAt,coeff_neg]
  simp only [kept,he,raw,pairCoeff_neg]
  split <;> simp

lemma heavy_sq (A : MasksFamily) (w : Giant) {δ : ℝ} (hδ : 0 ≤ δ)
    (t : ZMod w.size) (ht : heavy A w δ t) :
    δ^2 ≤ ‖raw A w t‖^2 := by
  rw [raw,pairCoeff,norm_mul,mul_pow,sq δ]
  exact mul_le_mul ht.1.le ht.2.le hδ (massAt_nonneg ..)

variable {A : MasksFamily} {S : Finset ℕ}
lemma masks_card (h : Masks S A) {p : ℕ} (hp : p.Prime) : (A p).card < p := by
  have := hp.two_le
  rw [(h p hp).2]
  omega

lemma raw_energy (h : Masks S A) (w : Giant) : (∑ t, ‖raw A w t‖^2) ≤ 4 := by
  rw [raw,pairCoeff_energy w.cop (masks_card h w.pprime) (masks_card h w.dprime)]
  obtain ⟨_,hu,_⟩ := ratio_control w.plo (h w.p w.pprime).2
  obtain ⟨hv,hw,_⟩ := ratio_control w.dlo (h w.d w.dprime).2
  exact (mul_le_mul hu hw hv (by norm_num)).trans_eq (by norm_num)

lemma raw_sub_energy (h : Masks S A) (w : Giant) {T : Finset ℕ}
    (ht : T ⊆ reducedNumerators w.size) : ∑ t ∈ T, ‖raw A w t‖^2 ≤ 4 := by
  have hr : T ⊆ range w.size := ht.trans (filter_subset ..)
  apply le_trans (sum_le_sum_of_subset_of_nonneg hr fun _ _ _ => sq_nonneg _)
  rw [zmod_range (fun t => ‖raw A w t‖^2)]
  exact raw_energy h w

lemma kept_energy (h : Masks S A) (w : Giant) (δ : ℝ) :
    (∑ t, ‖kept A w δ t‖^2) ≤ 4 := by
  refine le_trans (sum_le_sum ?_) (raw_energy h w)
  intro t _
  unfold kept
  split <;> simp

def lightCut (X : ℕ) := Real.exp (-(1/25000) * Real.log X)

lemma deleted_count (h : Masks S A) (w : Giant) {X : ℕ} (hX : 200000 ≤ Real.log X) :
    ((deleted A w (lightCut X)).card:ℝ) ≤ Real.exp (1/10000 * Real.log X) := by
  have hδ : 0 < lightCut X := Real.exp_pos _
  apply (mul_le_mul_iff_left₀ (pow_pos hδ 2)).mp
  calc
    _ = ∑ _ ∈ deleted A w (lightCut X), (lightCut X)^2 := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ t ∈ deleted A w (lightCut X), ‖raw A w t‖^2 :=
      sum_le_sum fun t ht => heavy_sq A w hδ.le t (mem_filter.mp ht).2
    _ ≤ 4 := raw_sub_energy h w (filter_subset ..)
    _ ≤ _ := by
      rw [lightCut,←Real.exp_nat_mul,←Real.exp_add]
      push_cast
      exact le_trans (by linarith only [hX]) (Real.add_one_le_exp _)

end
end Inverse47

-- GiantMean
/-!
The truncated product retains its mean over the original set, averaged over any collection of distinct two-prime moduli having bounded point masses.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open OAI.Ostmann Filter
open scoped ComplexConjugate

def signal (A : MasksFamily) (w : Giant) (δ : ℝ) (n : ℤ) :=
  ∑ t, kept A w δ t * ZMod.stdAddChar (t * (n:ZMod w.size))

lemma signal_real (A : MasksFamily) (w : Giant) (δ : ℝ) (n : ℤ) :
    conj (signal A w δ n) = signal A w δ n := by
  rw [signal,map_sum]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun t => ?_
  simp only [map_mul,Equiv.neg_apply,kept_neg,neg_mul,stdAddChar_conj]

variable {A : MasksFamily} {S : Finset ℕ}

lemma signal_nat (h : Masks S A) (w : Giant) (δ : ℝ) (n : ℕ) :
    signal A w δ n = ∑ t ∈ reducedNumerators w.size,
      kept A w δ t * sieveAdditivePhase w.size t n := by
  rw [signal,←zmod_range]
  symm
  calc
    _ = ∑ t ∈ range w.size, kept A w δ t * sieveAdditivePhase w.size t n := by
      refine sum_subset (filter_subset ..) fun t ht hn => ?_
      have hc : ¬ t.Coprime w.size := fun he => hn (mem_filter.mpr ⟨ht,he⟩)
      have h₀ := pairCoeff_zero w.cop (masks_card h w.pprime) (masks_card h w.dprime) t hc
      simp [kept,raw,h₀]
    _ = _ := by
      exact sum_congr rfl fun t _ => by rw [sieveAdditivePhase_eq_stdAddChar]

lemma missing_signal (h : Masks S A) (w : Giant) (δ : ℝ) {n : ℕ} (hn : n ∈ S) :
    1 - signal A w δ n =
      ∑ t ∈ deleted A w δ, raw A w t * sieveAdditivePhase w.size t n := by
  have he := pairEval w.cop (masks_card h w.pprime) (masks_card h w.dprime) n
  have hp : (n:ZMod w.p) ∈ A w.p := (h w.p w.pprime).1 (mem_image_of_mem _ hn)
  have hd : (n:ZMod w.d) ∈ A w.d := (h w.d w.dprime).1 (mem_image_of_mem _ hn)
  simp only [test,ite_true,hp,hd,one_mul] at he
  rw [←he,signal_nat h,deleted,sum_filter,←sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  unfold kept raw
  split <;> simp

lemma missing_sum (h : Masks S A) (w : Giant) (δ : ℝ) :
    ‖(S.card:ℂ) - ∑ n ∈ S, signal A w δ n‖ =
      truncatedCost S w.size (deleted A w δ) (fun t => raw A w t) := by
  have hi : (S.card:ℂ) = ∑ _n ∈ S, (1:ℂ) := by simp
  rw [hi,←sum_sub_distrib,sum_congr rfl (fun n hn => missing_signal h w δ hn),sum_comm]
  simp only [truncatedCost,fourierSum,mul_sum]

theorem giantMean :
    ∀ᶠ X : ℕ in atTop, ∀ (S : Finset ℕ), (∀ x ∈ S, x ≤ X) →
      (∀ p, p.Prime → HalfAt S p) → threshold X ≤ (S.card:ℝ) →
      ∀ A : MasksFamily, Masks S A → ∀ Q : ℕ, 1 ≤ Q →
      (Q:ℝ) ≤ Real.exp (50001/100000*Real.log X) →
      ∀ (E : Finset ℕ) (w : ℕ → Giant), E ⊆ Icc 1 Q → (∀ q ∈ E, (w q).size = q) →
        (∑ q ∈ E, ‖(S.card:ℂ) - ∑ n ∈ S, signal A (w q) (lightCut X) n‖) ≤
        Real.exp (49995/100000*Real.log X)*S.card := by
  filter_upwards [sparseTruncation,eventual_log 200000] with
    X h hl S hs hp hd A hA Q hQ hq E w he hw
  let T (q : ℕ) := deleted A (w q) (lightCut X)
  let f (q t : ℕ) := raw A (w q) t
  have hi (q : ℕ) (hq : q ∈ E) : T q ⊆ reducedNumerators q :=
    (filter_subset ..).trans (le_of_eq (congrArg reducedNumerators (hw q hq)))
  refine le_trans (le_of_eq ?_) (h S hs hp hd Q hQ hq E T f he
    (fun q _ => deleted_count hA _ hl) hi
    (fun q _ => raw_sub_energy hA (w q) (filter_subset ..)))
  refine sum_congr rfl fun q hq => ?_
  rw [missing_sum hA]
  exact congrArg (fun u => truncatedCost S u (T q) (f q)) (hw q hq)

end
end Inverse47

-- InverseProfile
/-!
Inverse-residue exponential sums of light Fourier weights and their Parseval bound. Each prime is handled over its own field.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section

open OAI.Ostmann

variable {p : ℕ} [Fact p.Prime]

def invSum (ν : ZMod p → ℝ) (z : ZMod p) : ℂ :=
  ∑ a, (ν a:ℂ) * ZMod.stdAddChar (a⁻¹*z)

lemma invSum_bound {ν : ZMod p → ℝ} (hn : ∀ a, 0 ≤ ν a)
    (h : ∑ a, ν a ≤ 2) (z : ZMod p) : ‖invSum ν z‖ ≤ 2 := by
  apply le_trans (norm_sum_le ..)
  simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn _),
    ZMod.stdAddChar_apply,Circle.norm_coe,mul_one] using h

lemma invSum_dft (ν : ZMod p → ℝ) (z : ZMod p) :
    invSum ν z = (p:ℂ) * additiveFourier (fun x : ZMod p => (ν x⁻¹:ℂ)) (-z) := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [additiveFourier_apply,←mul_assoc,mul_inv_cancel₀ hp,one_mul,invSum]
  refine Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ fun a => ?_
  simp only [Equiv.inv_apply,inv_inv,mul_neg,neg_neg]

lemma invSum_parseval (ν : ZMod p → ℝ) :
    ∑ z, ‖invSum ν z‖^2 = (p:ℝ) * ∑ a, (ν a)^2 := by
  let f := fun x : ZMod p => (ν x⁻¹:ℂ)
  simp only [invSum_dft,norm_mul,Complex.norm_natCast,mul_pow]
  rw [←mul_sum]
  have he : (∑ z, ‖additiveFourier f (-z)‖^2) = ∑ z, ‖additiveFourier f z‖^2 :=
    Equiv.sum_comp (Equiv.neg _) (fun z => ‖additiveFourier f z‖^2)
  have hν : (∑ x, ‖f x‖^2) = ∑ a, (ν a)^2 := by
    simp only [f,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact Equiv.sum_comp (Equiv.inv (ZMod p)) (fun z => (ν z)^2)
  change (p:ℝ)^2 * (∑ z, ‖additiveFourier f (-z)‖^2) = _
  rw [he,sq,mul_assoc,←additiveFourier_energy,hν]

def light (A : Finset (ZMod p)) (δ : ℝ) (u : ZMod p) :=
  if massAt A u ≤ δ then massAt A u else 0

def dark (A : Finset (ZMod p)) (δ : ℝ) (u : ZMod p) :=
  if δ < massAt A u then massAt A u else 0

lemma light_nn (A : Finset (ZMod p)) (δ : ℝ) (u : ZMod p) :
    0 ≤ light A δ u := by unfold light;split; exacts [massAt_nonneg ..,le_rfl]

lemma dark_nn (A : Finset (ZMod p)) (δ : ℝ) (u : ZMod p) :
    0 ≤ dark A δ u := by unfold dark;split; exacts [massAt_nonneg ..,le_rfl]

lemma mass_small {A : Finset (ZMod p)} (hp : 3 ≤ p) (ha : A.card = (p+1)/2) :
    ∑ x, massAt A x ≤ 2 := by
  rw [coeff_total (by omega)]
  exact (ratio_control hp ha).2.1

lemma light_total {A : Finset (ZMod p)} (hp : 3 ≤ p) (ha : A.card = (p+1)/2)
    (δ : ℝ) : ∑ a, light A δ a ≤ 2 := by
  refine le_trans (sum_le_sum ?_) (mass_small hp ha)
  intro x _
  unfold light
  split; exacts [le_rfl,massAt_nonneg ..]

lemma dark_total {A : Finset (ZMod p)} (hp : 3 ≤ p) (ha : A.card = (p+1)/2)
    (δ : ℝ) : ∑ a, dark A δ a ≤ 2 := by
  refine le_trans (sum_le_sum ?_) (mass_small hp ha)
  intro x _
  unfold dark
  split; exacts [le_rfl,massAt_nonneg ..]

lemma light_bessel {A : Finset (ZMod p)} (hp : 3 ≤ p) (ha : A.card = (p+1)/2)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∑ z, ‖invSum (light A δ) z‖^2 ≤ (p:ℝ) * (2*δ) := by
  rw [invSum_parseval]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (light_total hp ha δ) hδ)
  rw [sum_mul]
  refine sum_le_sum fun u _ => ?_
  rw [sq]
  refine mul_le_mul_of_nonneg_left ?_ (light_nn ..)
  unfold light
  split <;> assumption

end
end Inverse47

-- MaskSpectrum
/-!
Unitary transform of a local test. Its off-zero autocorrelation is an exact multiple of the test coefficient.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

variable {p : ℕ}

lemma ratio_near {A : Finset (ZMod p)} (hp : 3 ≤ p) (hc : A.card = (p+1)/2) :
    |1-ratio A| ≤ 4/(p:ℝ) := by
  have h : (p:ℝ) ≤ 2*(A.card:ℝ) := by exact_mod_cast (show p ≤ 2*A.card by omega)
  have hl : 1 ≤ ratio A := by
    unfold ratio
    rw [le_div_iff₀ (sub_pos.mpr (by exact_mod_cast (show A.card < p by omega)))]
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr hl)]
  linarith only [(ratio_control hp hc).2.2]

variable [NeZero p]

def spectrum (A : Finset (ZMod p)) (v : ZMod p) := (Real.sqrt p : ℂ)*coeff A v

lemma spectrum_zero {A : Finset (ZMod p)} (ha : A.card < p) : spectrum A 0 = 0 := by
  rw [spectrum,coeff_zero ha,mul_zero]

lemma spectrum_neg (A : Finset (ZMod p)) (v : ZMod p) :
    spectrum A (-v) = conj (spectrum A v) := by
  rw [spectrum,spectrum,coeff_neg,map_mul,Complex.conj_ofReal]

lemma spectrum_energy {A : Finset (ZMod p)} (ha : A.card < p) :
    ∑ v, ‖spectrum A v‖^2 = (p:ℝ)*ratio A := by
  simp only [spectrum,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg p),←mul_sum]
  rw [← coeff_total ha];rfl

lemma spectrum_bound {A : Finset (ZMod p)} (hp : 3 ≤ p) (hc : A.card = (p+1)/2) :
    ∑ v, ‖spectrum A v‖^2 ≤ 2*(p:ℝ) := by
  rw [spectrum_energy (by omega),mul_comm]
  gcongr
  exact (ratio_control hp hc).2.1

lemma spectrum_corr (A : Finset (ZMod p)) (v : ZMod p) :
    additiveAutocorrelation (spectrum A) v =
      additiveFourier (fun x => test A x * test A x) v := by
  have hs : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = p := by
    rw [←Complex.ofReal_mul,Real.mul_self_sqrt (Nat.cast_nonneg p),Complex.ofReal_natCast]
  have h : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  rw [additiveAutocorrelation,additiveFourier_pointwise_mul,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [←spectrum_neg,neg_sub,spectrum,spectrum,mul_mul_mul_comm,hs,←mul_assoc,inv_mul_cancel₀ h,
    one_mul]
  rfl

lemma corr_off (A : Finset (ZMod p)) {v : ZMod p} (hv : v ≠ 0) :
    additiveAutocorrelation (spectrum A) v = (1-(ratio A:ℂ))*coeff A v := by
  have ht : (fun x => test A x * test A x) =
      (fun x => (ratio A:ℂ) - ((ratio A:ℂ)-1)*test A x) := by
    funext x
    unfold test; split <;> ring
  rw [spectrum_corr,ht,additiveFourier_sub,additiveFourier_const,ite_eq_right hv,additiveFourier_const_mul]
  unfold coeff
  ring

lemma corr_off_bound {A : Finset (ZMod p)} (hp : 3 ≤ p) (hc : A.card = (p+1)/2)
    {v : ZMod p} (hv : v ≠ 0) :
    ‖additiveAutocorrelation (spectrum A) v‖ ≤ 8/(p:ℝ) := by
  have hn : ‖coeff A v‖ ≤ 2 := by
    have hs := (single_le_sum (f:=massAt A) (fun i _ => massAt_nonneg A i)
      (mem_univ v)).trans ((coeff_total (show A.card < p by omega)).trans_le (ratio_control hp hc).2.1)
    unfold massAt at hs
    nlinarith
  rw [corr_off A hv,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs]
  refine (mul_le_mul (ratio_near hp hc) hn (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end
end Inverse47

-- TwistSpectrum
/-!
The maximal Fourier amplitude after multiplying the spectrum by the quadratic character is precisely the maximal shifted character test.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

abbrev quad (p : ℕ) [Fact p.Prime] := complexJacobiCharacter p

lemma quad_apply (x : ZMod p) : quad p x = (quadraticChar (ZMod p) x : ℂ) := by
  simp only [quad,complexJacobiCharacter,MulChar.ringHomComp_apply,Int.coe_castRingHom,
    jacobiCharacterInt_prime]

lemma quad_conj (x : ZMod p) : conj (quad p x) = quad p x := by
  rw [quad_apply,map_intCast]

lemma quad_int (a : ℤ) : quad p (a:ZMod p) = (jacobiSym a p : ℂ) := by
  simp only [quad,complexJacobiCharacter,MulChar.ringHomComp_apply,Int.coe_castRingHom,
    jacobiCharacterInt_intCast]

lemma quad_inv : (quad p)⁻¹ = quad p := by
  apply MulChar.IsQuadratic.inv
  unfold quad complexJacobiCharacter
  rw [jacobiCharacterInt_prime]
  exact (quadraticChar_isQuadratic (ZMod p)).comp _

lemma quad_sq {x : ZMod p} (hx : x ≠ 0) : quad p x ^ 2 = 1 := by
  rw [quad_apply,←Int.cast_pow,quadraticChar_sq_one hx,Int.cast_one]

lemma quad_norm {x : ZMod p} (hx : x ≠ 0) : ‖quad p x‖ = 1 := by
  have := congrArg norm (quad_sq hx)
  rw [norm_pow,norm_one] at this
  nlinarith [norm_nonneg (quad p x)]

def twist (A : Finset (ZMod p)) (x : ZMod p) := spectrum A x * quad p x

def detect (A : Finset (ZMod p)) (j : ZMod p) :=
  (p:ℂ)⁻¹ * ∑ x, test A x * quad p (x - j)

lemma twist_inner (A : Finset (ZMod p)) (v : ZMod p) :
    ∑ b : ZMod p, additiveFourier (coeff A) b * (quad p)⁻¹ (-(v-b)) =
      quad p (-1) * detect A (-v) := by
  rw [quad_inv,detect,mul_left_comm,mul_sum,mul_sum]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun b => ?_
  change additiveFourier (additiveFourier (test A)) b * _ =
    (p:ℂ)⁻¹ * (quad p (-1) * (test A (-b) * quad p (-b - -v)))
  rw [additiveFourier_twice,show -(v-b) = -1 * (-b - -v) by ring,map_mul]
  ring

lemma gauss_cancel (hp : 3 ≤ p) :
    ‖(p:ℂ)⁻¹ * gaussSum (quad p) (ZMod.stdAddChar (N:=p))‖ * Real.sqrt p = 1 := by
  have hn : ‖gaussSum (quad p) (ZMod.stdAddChar (N:=p))‖ = Real.sqrt p :=
    (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr
      (gaussSum_norm_sq (quad p) (complexJacobiCharacter_ne_one (by omega))).symm |>.symm
  rw [norm_mul,hn,mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg p),norm_inv,Complex.norm_natCast,
    inv_mul_cancel₀ (by positivity)]

lemma twist_fourier (hp : 3 ≤ p) (A : Finset (ZMod p)) (v : ZMod p) :
    ‖additiveFourier (twist A) v‖ = ‖detect A (-v)‖ := by
  have hf : twist A = fun x => (Real.sqrt p:ℂ)*(coeff A x * quad p x) := by
    funext x; rw [twist,spectrum,mul_assoc]
  rw [hf,additiveFourier_const_mul,additiveFourier_mul_character (coeff A) (quad p)
    (complexJacobiCharacter_ne_one (by omega)),twist_inner,norm_mul,norm_mul,norm_mul (quad p (-1)),
    quad_norm (neg_ne_zero.mpr one_ne_zero),one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),←mul_assoc,mul_comm (Real.sqrt p),gauss_cancel hp,one_mul]

end
end Inverse47

-- Fourth
/-!
The normalized additive autocorrelation has mean square equal to the fourth moment of the additive Fourier coefficients.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

variable {p : ℕ} [NeZero p]

lemma four_identity (g : ZMod p → ℂ) :
    ∑ a, ‖additiveAutocorrelation g a‖^2 = (p:ℝ)*∑ j, ‖additiveFourier g j‖^4 := by
  have hd := additiveFourier_parseval (additiveAutocorrelation g)
  simp_rw [additiveFourier_autocorrelation,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    ←pow_mul] at hd
  norm_num at hd
  rw [hd,←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast NeZero.ne p),one_mul]

lemma four_bound (g : ZMod p → ℂ) {c : ℝ} (hg : ∀ j, ‖additiveFourier g j‖ ≤ c)
    (he : ∑ a, ‖g a‖^2 ≤ 2*(p:ℝ)) :
    ∑ a, ‖additiveAutocorrelation g a‖^2 ≤ (p:ℝ)*(c^2*2) := by
  rw [four_identity]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ ∑ j, c^2 * ‖additiveFourier g j‖^2 := by
      refine sum_le_sum fun j _ => ?_
      rw [show 4 = 2+2 by norm_num,pow_add]
      gcongr
      exact hg j
    _ ≤ _ := by
      rw [←mul_sum,additiveFourier_parseval]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
      rw [inv_mul_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)),mul_comm]
      exact he

end
end Inverse47

-- Rotation
/-!
An exact square-coset summation identity including the exceptional ratio 1.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

lemma square_pull (hp : 3 ≤ p) (f : ZMod p → ℂ) :
    ∑ z, f (z^2) = ∑ x, (quad p x + 1)*f x := by
  rw [←sum_fiberwise univ (fun z : ZMod p => z^2)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl (g:=fun _ => f x)
    (fun z hz => congrArg f (mem_filter.mp hz).2),sum_const,nsmul_eq_mul]
  congr 1
  have h := quadraticChar_card_sqrts (show ringChar (ZMod p) ≠ 2 by
    rw [ZMod.ringChar_zmod_n]; omega) x
  rw [Set.toFinset_ofPred] at h
  rw [quad_apply]
  exact_mod_cast h

lemma coset_pull (hp : 3 ≤ p) (K : (ZMod p)ˣ) (f : ZMod p → ℂ) (hf : f 0 = 0) :
    ∑ z : (ZMod p)ˣ, f (↑(K*z^2)) = ∑ x, (quad p (K:ZMod p)*quad p x + 1)*f x := by
  simp only [Units.val_mul,Units.val_pow_eq_pow_val]
  rw [sum_units_eq_sum_of_zero (fun z : ZMod p => f (K*z^2)) (by simp [hf]),
    square_pull hp (fun z : ZMod p => f (K*z))]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ _ K.ne_zero) _ _ fun x => ?_
  change _ = (quad p (K:ZMod p)*quad p ((K:ZMod p)*x) + 1)*f ((K:ZMod p)*x)
  rw [map_mul,←mul_assoc,←sq,quad_sq K.ne_zero,one_mul]

def locPair (f : ZMod p → ℂ) (a u : ZMod p) :=
  f (a/(u-1)+a)*conj (f (a/(u-1)))

def pairIndexChange {a : ZMod p} (ha : a ≠ 0) : Equiv.Perm (ZMod p) :=
  (((Equiv.subRight 1).trans (Equiv.inv _)).trans (Equiv.mulLeft₀ a ha)).trans (Equiv.addRight a)

lemma pairIndexChange_apply {a : ZMod p} (ha : a ≠ 0) (u : ZMod p) :
    pairIndexChange ha u = a/(u-1)+a := by rw [div_eq_mul_inv]; rfl

lemma locPair_zero {f : ZMod p → ℂ} (hf : f 0 = 0) (a : ZMod p) :
    locPair f a 0 = 0 := by simp [locPair,hf,div_neg]

lemma pair_sum (f : ZMod p → ℂ) {a : ZMod p} (ha : a ≠ 0) :
    ∑ u, locPair f a u = (p:ℂ)*additiveAutocorrelation f a := by
  rw [additiveAutocorrelation,←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast NeZero.ne p),one_mul]
  refine Fintype.sum_equiv (pairIndexChange ha) _ _ fun u => ?_
  rw [pairIndexChange_apply,add_sub_cancel_right]
  rfl

lemma locPair_quad {A : Finset (ZMod p)} (hA : A.card < p) {a : ZMod p}
    (ha : a ≠ 0) (u : ZMod p) :
    quad p u * locPair (spectrum A) a u = locPair (twist A) a u := by
  by_cases hu : u = 1
  · simp [hu,locPair,twist,spectrum_zero hA]
  have hd := sub_ne_zero.mpr hu
  have hb := div_ne_zero ha hd
  have he : a/(u-1)+a = u*(a/(u-1)) := by field_simp;ring
  have hq : quad p (a/(u-1)+a)*quad p (a/(u-1)) = quad p u := by
    rw [he,map_mul,mul_assoc,←sq,quad_sq hb,mul_one]
  unfold locPair twist
  rw [map_mul,quad_conj,←hq];ring

lemma rot_identity {A : Finset (ZMod p)} (hp : 3 ≤ p) (hc : A.card = (p+1)/2)
    {a : ZMod p} (ha : a ≠ 0) (K : (ZMod p)ˣ) :
    ∑ z : (ZMod p)ˣ, locPair (spectrum A) a ↑(K*z^2) =
      (quad p (K:ZMod p))*((p:ℂ)*additiveAutocorrelation (twist A) a) +
        (p:ℂ)*additiveAutocorrelation (spectrum A) a := by
  have ht : A.card < p := by omega
  rw [coset_pull hp K _ (locPair_zero (spectrum_zero ht) _)]
  simp only [add_mul,one_mul,mul_assoc,locPair_quad ht ha,sum_add_distrib,
    ←mul_sum,pair_sum _ ha]

end
end Inverse47

-- RotationBound
/-!
Two moment estimates for a rotating pair of local factors. The bound is uniform in the class of the ratio, even if the class depends on the difference.
-/
namespace Inverse47
open Finset
open scoped Classical
noncomputable section


open OAI.Ostmann
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

def Quiet (A : Finset (ZMod p)) (c : ℝ) : Prop :=
  ∀ j, ‖detect A j‖ ≤ c

def rotateBound (A : Finset (ZMod p)) (a : ZMod p) :=
  8/(p:ℝ) + ‖additiveAutocorrelation (twist A) a‖

lemma rotate_bound {A : Finset (ZMod p)} (hp : 3 ≤ p) (hc : A.card = (p+1)/2)
    {a : ZMod p} (ha : a ≠ 0) (K : (ZMod p)ˣ) :
    ‖∑ z : (ZMod p)ˣ, locPair (spectrum A) a ↑(K*z^2)‖ ≤ (p:ℝ) * rotateBound A a := by
  rw [rot_identity hp hc ha K]
  apply (norm_add_le ..).trans
  simp only [norm_mul,quad_norm K.ne_zero,Complex.norm_natCast,one_mul,rotateBound]
  rw [add_comm,←mul_add]
  gcongr
  exact corr_off_bound hp hc ha

lemma twist_energy {A : Finset (ZMod p)} (hp : 3 ≤ p) (hc : A.card = (p+1)/2) :
    ∑ a, ‖twist A a‖^2 ≤ 2*(p:ℝ) := by
  refine le_trans ?_ (spectrum_bound hp hc)
  refine sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [twist,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_mulChar_le_one (quad p) x)

lemma rotate_energy {A : Finset (ZMod p)} {c : ℝ} (hp : 3 ≤ p) (hc : A.card = (p+1)/2)
    (hA : Quiet A c) (hs : 8/(p:ℝ) ≤ c) :
    ∑ a, rotateBound A a ^ 2 ≤ (p:ℝ)*(6*c^2) := by
  have ht := four_bound (twist A) (c:=c)
    (fun j => (twist_fourier hp A j).trans_le (hA _)) (twist_energy hp hc)
  calc
    _ ≤ ∑ a : ZMod p, (2*c^2 + 2*‖additiveAutocorrelation (twist A) a‖^2) := by
      refine sum_le_sum fun a _ => ?_
      unfold rotateBound
      refine (pow_le_pow_left₀ (by positivity) (add_le_add_left hs _) 2).trans ?_
      nlinarith [sq_nonneg (c-‖additiveAutocorrelation (twist A) a‖)]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,←mul_sum]
      linarith only [ht]

lemma rotate_unit_energy {A : Finset (ZMod p)} {c : ℝ} (hp : 3 ≤ p)
    (hc : A.card = (p+1)/2) (hA : Quiet A c) (hs : 8/(p:ℝ) ≤ c) :
    ∑ a : (ZMod p)ˣ, rotateBound A a ^ 2 ≤ (p:ℝ)*(6*c^2) := by
  refine le_trans ?_ (rotate_energy hp hc hA hs)
  exact sum_le_sum_of_injOn (fun a : (ZMod p)ˣ => (a:ZMod p)) (fun _ _ _ _ h => Units.ext h)
    (subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => sq_nonneg _)

end
end Inverse47

