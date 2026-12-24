import Mathlib

/-!
Pure no-sugar RankCircuits.{Place, Over, WBase, Prism} and EllipticRank.Ambient
foundation interfaces: Cp, Arch, FinEmb, FinPlace, Unram, IsInertia, IsFrobenius,
frobeniusAt, diffLog, Over, WBase, W, Ainf, PrismRaw, WPrism, PrismAPI, and
Sharp.discFactor.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaB

open NumberField Module IsLocalRing
open scoped TensorProduct

/-! ## Places and Frobenius (RankCircuits.Place, Place.Frobenius) -/

abbrev Cp (p : Nat.Primes) : Type :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  PadicComplex p.val

abbrev Arch (K : Type*) [Field K] := K →+* ℂ

abbrev FinEmb (K : Type*) [Field K] (p : Nat.Primes) := K →+* Cp p

abbrev FinPlace (K : Type*) [Field K] := Σ p : Nat.Primes, FinEmb K p

def Unram (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : Prop :=
  ¬ (p.val : ℤ) ∣ discr K

def IsInertia {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ∀ x : K, ‖v x‖ ≤ 1 → ‖v (σ x) - v x‖ < 1

def IsFrobenius {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ∀ x : K, ‖v x‖ ≤ 1 → ‖v (σ x) - v x ^ p.val‖ < 1

def frobeniusAt {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) : Gal(K/ℚ) :=
  Classical.epsilon (IsFrobenius v)

def diffLog (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : ℝ :=
  letI : Fact p.val.Prime := ⟨p.property⟩;
  (-Real.log ‖(discr K : Cp p)‖) / (finrank ℚ K : ℝ)

/-! ## Tensor base change Over K R (RankCircuits.Over) -/

abbrev Over (K R : Type*) [Field K] [CommRing R] := R ⊗[ℤ] 𝓞 K

namespace Over

variable {K R S : Type*} [Field K] [CommRing R] [CommRing S]

def ofL (K : Type*) [Field K] : R →+* Over K R :=
  algebraMap R (Over K R)

def ofR (R : Type*) [CommRing R] : 𝓞 K →+* Over K R :=
  Algebra.TensorProduct.includeRight.toRingHom

def lift (f : R →+* S) (g : 𝓞 K →+* S) : Over K R →+* S :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom fun _ _ =>
    Commute.all _ _).toRingHom

end Over

/-! ## Bilateral ghost ring W and Ainf (RankCircuits.WBase) -/

class WBase (A : Type*) [NormedCommRing A] : Prop
    extends CompleteSpace A, IsUltrametricDist A where
  one_le : ‖(1 : A)‖ ≤ 1
  norm_pow : ∀ (x : A) (n : ℕ), n ≠ 0 → ‖x ^ n‖ = ‖x‖ ^ n

private lemma wbase_of_normedField {F : Type*} [NormedField F] [CompleteSpace F]
    [IsUltrametricDist F] : WBase F :=
  { one_le := norm_one.le
    norm_pow := fun x n _ => norm_pow x n }

instance instWBaseCp (p : Nat.Primes) : WBase (Cp p) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  wbase_of_normedField

namespace W

variable (p : Nat.Primes) {A : Type*} [NormedCommRing A]

def shift (i : ℤ) : (ℤ → A) →+* (ℤ → A) where
  toFun x j := x (j + i)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private lemma p_unit_cp : IsUnit (p.val : Cp p) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.property.ne_zero)

variable [NormedAlgebra (Cp p) A]

def delta (x : ℤ → A) : ℤ → A :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  (p.val : Cp p)⁻¹ • (x - shift (-1) x ^ p.val)

private lemma p_unit_alg (R : Type*) [CommRing R] [Algebra (Cp p) R] :
    IsUnit (p.val : R) := by
  simpa using (p_unit_cp p).map (algebraMap (Cp p) R)

private lemma delta_spec (x : ℤ → A) :
    (p.val : ℤ → A) * delta p x = x - shift (-1) x ^ p.val := by
  have : Fact p.val.Prime := ⟨p.property⟩
  rw [delta, ← map_natCast (algebraMap (Cp p) (ℤ → A)), ← Algebra.smul_def,
    smul_smul, mul_inv_cancel₀ (p_unit_cp p).ne_zero, one_smul]

private lemma delta_shift (i : ℤ) (x : ℤ → A) :
    delta p (shift i x) = shift i (delta p x) := by
  have : Fact p.val.Prime := ⟨p.property⟩
  ext j
  simp [delta, shift, add_right_comm j i]

private lemma delta_zero : delta p (0 : ℤ → A) = 0 := by
  have : Fact p.val.Prime := ⟨p.property⟩
  simp [delta, p.property.ne_zero]

private lemma delta_one : delta p (1 : ℤ → A) = 0 := by
  have : Fact p.val.Prime := ⟨p.property⟩
  simp [delta]

private lemma add_pow_prime_split {R : Type*} [CommRing R] (x y : R) :
    (x + y) ^ p.val = x ^ p.val + y ^ p.val +
      (p.val : R) * ∑ i ∈ Finset.Ioo 0 p.val,
        x ^ i * y ^ (p.val - i) * ((p.val.choose i / p.val : ℕ) : R) := by
  rw [add_pow, Finset.mul_sum]
  have hmem0 : 0 ∈ Finset.range (p.val + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  have hmemp : p.val ∈ Finset.range (p.val + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hne : p.val ≠ 0 := p.property.ne_zero
  have hs : Finset.range (p.val + 1) =
      insert 0 (insert p.val (Finset.Ioo 0 p.val)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
    omega
  rw [hs, Finset.sum_insert (by simp [hne.symm]), Finset.sum_insert (by simp)]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.sub_self, Nat.choose_self]
  have hmid : (∑ i ∈ Finset.Ioo 0 p.val, x ^ i * y ^ (p.val - i) * (p.val.choose i : R)) =
      ∑ i ∈ Finset.Ioo 0 p.val,
        (p.val : R) * (x ^ i * y ^ (p.val - i) * ((p.val.choose i / p.val : ℕ) : R)) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨h0, hp'⟩ := Finset.mem_Ioo.mp hi
    have hdvd : p.val ∣ p.val.choose i :=
      p.property.dvd_choose_self (Nat.ne_of_gt h0) hp'
    have hmul : (p.val : R) * ((p.val.choose i / p.val : ℕ) : R) = (p.val.choose i : R) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    rw [← hmul]
    ring
  rw [hmid]
  ring

private lemma delta_add (x y : ℤ → A) :
    delta p (x + y) = delta p x + delta p y -
      shift (-1) (∑ i ∈ Finset.Ioo 0 p.val,
        x ^ i * y ^ (p.val - i) * ((p.val.choose i / p.val : ℕ) : ℤ → A)) := by
  apply (p_unit_alg p (ℤ → A)).mul_right_inj.mp
  rw [delta_spec, mul_sub, mul_add, delta_spec, delta_spec,
    ← map_pow, add_pow_prime_split p]
  simp only [map_add, map_mul, map_pow, map_natCast]
  ring

private lemma delta_mul (x y : ℤ → A) :
    delta p (x * y) = delta p x * y + shift (-1) x ^ p.val * delta p y := by
  apply (p_unit_alg p (ℤ → A)).mul_right_inj.mp
  rw [delta_spec, mul_add, ← mul_assoc, delta_spec,
    mul_left_comm (p.val : ℤ → A) _ (delta p y), delta_spec, map_mul, mul_pow]
  ring

def Valid (n : ℕ) (x : ℤ → A) : Prop :=
  ∀ i : ℕ, i < n → ∀ j : ℤ, ‖(delta p)^[i] x j‖ ≤ 1

private lemma valid_shift (i : ℤ) {n : ℕ} {x : ℤ → A} (h : Valid p n x) :
    Valid p n (shift i x) := by
  have comm : Function.Commute (delta p) (shift (A := A) i) := delta_shift p i
  intro k hk j
  rw [comm.iterate_left k]
  exact h k hk (j + i)

private lemma valid_succ {n : ℕ} {x : ℤ → A} :
    Valid p (n + 1) x ↔ (∀ j : ℤ, ‖x j‖ ≤ 1) ∧ Valid p n (delta p x) := by
  constructor
  · exact fun h => ⟨h 0 (Nat.zero_lt_succ _), fun i hi => h (i + 1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨h, g⟩ (_ | i) hi
    · exact h
    · exact g i (Nat.lt_of_succ_lt_succ hi)

variable [WBase A]

private lemma valid_ring (n : ℕ) :
    ∃ S : Subring (ℤ → A), ∀ {x : ℤ → A}, x ∈ S ↔ Valid p n x := by
  induction n with
  | zero =>
    refine ⟨⊤, ?_⟩
    simp [Valid]
  | succ n ih =>
    obtain ⟨S, e⟩ := ih
    have g {x : ℤ → A} : Valid p (n + 1) x ↔ (∀ j, ‖x j‖ ≤ 1) ∧ delta p x ∈ S := by
      rw [valid_succ, e]
    have old {x : ℤ → A} (h : Valid p (n + 1) x) : x ∈ S :=
      e.mpr (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have sh {x : ℤ → A} (h : x ∈ S) : shift (-1) x ∈ S :=
      e.mpr (valid_shift p (-1) (e.mp h))
    have add {x y : ℤ → A} (hx : x ∈ S) (hy : y ∈ S) :
      delta p (x + y) ∈ S ↔ delta p x + delta p y ∈ S := by
      rw [delta_add]
      have c {u v : ℤ → A} (hv : v ∈ S) : u - v ∈ S ↔ u ∈ S :=
        ⟨fun hu => by simpa using S.add_mem hu hv, fun hu => S.sub_mem hu hv⟩
      exact c <| sh <| S.sum_mem fun _ _ =>
        S.mul_mem (S.mul_mem (S.pow_mem hx _) (S.pow_mem hy _)) (natCast_mem S _)
    refine ⟨{
      carrier := {x | Valid p (n + 1) x}
      mul_mem' := fun {x y} hx hy => g.mpr
        ⟨fun j => (norm_mul_le (x j) (y j)).trans
          (by nlinarith [norm_nonneg (x j), norm_nonneg (y j), (g.mp hx).1 j, (g.mp hy).1 j]), by
          rw [delta_mul]
          exact S.add_mem (S.mul_mem (g.mp hx).2 (old hy))
            (S.mul_mem (S.pow_mem (sh (old hx)) _) (g.mp hy).2)⟩
      one_mem' := g.mpr ⟨fun _ => WBase.one_le, by simp [delta_one]⟩
      zero_mem' := g.mpr (by simp [delta_zero]), add_mem' := fun {x y} hx hy => g.mpr
        ⟨fun j => (IsUltrametricDist.norm_add_le_max (x j) (y j)).trans
          (max_le ((g.mp hx).1 _) ((g.mp hy).1 _)),
        (add (old hx) (old hy)).mpr (S.add_mem (g.mp hx).2 (g.mp hy).2)⟩
      neg_mem' := fun {x} hx => g.mpr
        ⟨fun j => by simpa using (g.mp hx).1 j, by
          have h := (add (old hx) (S.neg_mem (old hx))).mp (by simp [delta_zero])
          simpa using S.add_mem (S.neg_mem (g.mp hx).2) h⟩
    }, Iff.rfl⟩

def finiteRing (n : ℕ) : Subring (ℤ → A) :=
  (valid_ring p n).choose

def sub (A : Type*) [NormedCommRing A] [WBase A] [NormedAlgebra (Cp p) A] :
    Subring (ℤ → A) :=
  ⨅ n : ℕ, finiteRing p n

end W

def W (p : Nat.Primes) (A : Type*) [NormedCommRing A] [WBase A]
    [NormedAlgebra (Cp p) A] : Type _ :=
  ↥(W.sub p A)

namespace W

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
    [NormedAlgebra (Cp p) A]

instance instCommRingW : CommRing (W p A) :=
  inferInstanceAs (CommRing ↥(sub p A))

def seq : W p A →+* (ℤ → A) := (sub p A).subtype

def ghost (i : ℤ) : W p A →+* A := (Pi.evalRingHom _ i).comp seq

private lemma valid_of_mem_sub (x : W p A) (n : ℕ) : Valid p n (seq x) := by
  have hx := x.property
  have hmem : seq x ∈ finiteRing p n := (Subring.mem_iInf.mp hx) n
  exact ((valid_ring p n).choose_spec).mp hmem

def D (x : W p A) : W p A :=
  ⟨delta p (seq x), Subring.mem_iInf.mpr fun n =>
    ((valid_ring p n).choose_spec).mpr
      ((valid_succ p).mp (valid_of_mem_sub x (n + 1))).2⟩

def IsTeich (x : W p A) : Prop := D x = 0

end W

abbrev Ainf (p : Nat.Primes) : Type :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  W p (Cp p)

/-! ## Prisms and PrismAPI (RankCircuits.Prism) -/

namespace WPrism

abbrev Shift (J : ℤ) := {j : ℤ // j ≤ J}

abbrev Node (K : Type) [Field K] [NumberField K] (J : ℤ) :=
  Shift J × Gal(K/ℚ)

end WPrism

structure PrismRaw {K : Type} [Field K] [NumberField K]
    {p : Nat.Primes} (v : FinEmb K p) (J : ℤ) where
  R : Type
  ring : CommRing R
  isDomain : IsDomain R
  localRing : IsLocalRing R
  u : R
  μ : ℝ
  map : letI := ring; letI : Fact p.val.Prime := ⟨p.property⟩; R →+* Ainf p
  e : WPrism.Shift J → ℕ
  Xi : WPrism.Shift J → R
  β : letI := ring; WPrism.Node K J → Over K R
  c : WPrism.Node K J → WPrism.Node K J → ℕ

namespace PrismRaw

variable {K : Type} [Field K] [NumberField K]
  {p : Nat.Primes} {J : ℤ} {v : FinEmb K p} (P : PrismRaw v J)

abbrev T : Type := letI := P.ring; Over K P.R

def U : P.T := letI := P.ring; Over.ofL K P.u

def q : ℕ :=
  letI := P.ring
  letI := P.localRing
  Nat.card (P.R ⧸ maximalIdeal P.R)

def ζ (j : WPrism.Shift J) : letI := P.ring; P.R →+* Cp p :=
  letI := P.ring
  letI : Fact p.val.Prime := ⟨p.property⟩
  (W.ghost j.val).comp P.map

def changeColor (w : FinEmb K p) (σ : Gal(K/ℚ)) : FinEmb K p :=
  w.comp σ.toAlgHom.toRingHom

def eval (i : WPrism.Node K J) : letI := P.ring; P.T →+* Cp p :=
  letI := P.ring
  Over.lift (P.ζ i.1) ((changeColor v i.2).comp (algebraMap _ _))

end PrismRaw

structure WPrism {K : Type} [Field K] [NumberField K]
    {p : Nat.Primes} (v : FinEmb K p) (J : ℤ) extends PrismRaw v J where
  q_gt : 1 < toPrismRaw.q
  p_prime : letI := toPrismRaw.ring; Prime (p.val : toPrismRaw.R)
  u_prime : letI := toPrismRaw.ring; Prime toPrismRaw.u
  p_ndvd : letI := toPrismRaw.ring; ¬ (p.val : toPrismRaw.R) ∣ toPrismRaw.u
  u_ndvd : letI := toPrismRaw.ring; ¬ toPrismRaw.u ∣ (p.val : toPrismRaw.R)
  maximal : letI := toPrismRaw.ring; letI := toPrismRaw.localRing
    maximalIdeal toPrismRaw.R = Ideal.span {(p.val : toPrismRaw.R), toPrismRaw.u}
  μ_pos : 0 < toPrismRaw.μ
  teich : letI := toPrismRaw.ring; letI : Fact p.val.Prime := ⟨p.property⟩
    W.IsTeich (toPrismRaw.map toPrismRaw.u)
  teich_norm : letI := toPrismRaw.ring; letI : Fact p.val.Prime := ⟨p.property⟩
    ‖W.ghost 0 (toPrismRaw.map toPrismRaw.u)‖ = Real.exp (-toPrismRaw.μ)
  e_pos : ∀ j : WPrism.Shift J, 0 < toPrismRaw.e j
  e_mul : ∀ j : WPrism.Shift J,
    (toPrismRaw.e j : ℝ) * toPrismRaw.μ = (p.val : ℝ) ^ (-j.val) * Real.log (p.val : ℝ)
  ζ_lifts : letI := toPrismRaw.ring; letI : Fact p.val.Prime := ⟨p.property⟩
    ∀ (j : WPrism.Shift J) (x : K), ‖v x‖ ≤ 1 → ∃ r : toPrismRaw.R, toPrismRaw.ζ j r = v x
  Xi_eq : letI := toPrismRaw.ring
    ∀ j : WPrism.Shift J, ∃ a b : toPrismRaw.R, IsUnit a ∧ IsUnit b ∧
      toPrismRaw.Xi j = (p.val : toPrismRaw.R) * a - toPrismRaw.u ^ toPrismRaw.e j * b
  prod_beta : letI := toPrismRaw.ring
    ∀ j : WPrism.Shift J, ∏ σ : Gal(K/ℚ), toPrismRaw.β (j, σ) = Over.ofL K (toPrismRaw.Xi j)
  beta_reg : letI := toPrismRaw.ring
    ∀ i : WPrism.Node K J, IsRegular (toPrismRaw.β i)
  beta_dvd : letI := toPrismRaw.ring
    ∀ (i : WPrism.Node K J) (x : toPrismRaw.T),
      toPrismRaw.β i ∣ x ↔ toPrismRaw.eval i x = 0
  U_not : letI := toPrismRaw.ring
    ∀ i : WPrism.Node K J, ¬ toPrismRaw.β i ∣ toPrismRaw.U
  p_not : letI := toPrismRaw.ring
    ∀ i : WPrism.Node K J, ¬ toPrismRaw.β i ∣ (p.val : toPrismRaw.T)
  beta_unit : letI := toPrismRaw.ring; letI : Fact p.val.Prime := ⟨p.property⟩
    ∀ (i : WPrism.Node K J) (x : toPrismRaw.T),
      ‖toPrismRaw.eval i x‖ = 1 → ∃ y : toPrismRaw.T, toPrismRaw.β i ∣ x * y - 1
  beta_card : letI := toPrismRaw.ring
    ∀ i : WPrism.Node K J,
      Nat.card (toPrismRaw.T ⧸ Ideal.span {toPrismRaw.β i, toPrismRaw.U}) = toPrismRaw.q
  c_eq : letI := toPrismRaw.ring
    ∀ {i k : WPrism.Node K J}, i ≠ k → ∃ a : toPrismRaw.R, IsUnit a ∧
      toPrismRaw.β i ∣ toPrismRaw.β k - toPrismRaw.U ^ toPrismRaw.c i k * Over.ofL K a
  c_symm : ∀ i k : WPrism.Node K J, toPrismRaw.c i k = toPrismRaw.c k i
  c_self : ∀ i : WPrism.Node K J, toPrismRaw.c i i = 0
  c_sum : ∀ (j : WPrism.Shift J) (σ : Gal(K/ℚ)),
    (∑ τ : Gal(K/ℚ), (toPrismRaw.c (j, σ) (j, τ) : ℝ)) * toPrismRaw.μ =
      (p.val : ℝ) ^ (-j.val) * diffLog K p
  c_sum_ne : ∀ (j : WPrism.Shift J) (σ : Gal(K/ℚ)) (j' : WPrism.Shift J),
    j ≠ j' → ∑ τ : Gal(K/ℚ), toPrismRaw.c (j, σ) (j', τ) = toPrismRaw.e (max j j')
  c_residue : letI : Fact p.val.Prime := ⟨p.property⟩
    ∀ {i k : WPrism.Node K J}, 0 < toPrismRaw.c i k →
      ∀ (m : ℕ), k.1.val = i.1.val + m →
        ∀ x : K, ‖v (i.2 x)‖ ≤ 1 →
          ‖v (k.2 x) - v (i.2 x) ^ (p.val ^ m)‖ < 1
  c_norm : letI : Fact p.val.Prime := ⟨p.property⟩
    ∀ {i k : WPrism.Node K J}, 0 < toPrismRaw.c i k →
      ∀ x : K, ‖v (k.2 x)‖ = ‖v (i.2 x)‖
  c_frob : Unram K p → ∀ {i k : WPrism.Node K J}, 0 < toPrismRaw.c i k →
    ∀ (m : ℕ), k.1.val = i.1.val + m →
      k.2 = frobeniusAt v ^ m * i.2
  ram_lb : ¬ Unram K p → Real.log (p.val : ℝ) / 2 ≤ diffLog K p

class PrismAPI : Prop where
  fine : ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {p : Nat.Primes}
    (v : FinEmb K p) (J : ℤ) (ε : ℝ), 0 < ε →
    ∃ P : WPrism v J, P.μ < ε
  local_frac : ∀ {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) (x : K),
    (letI : Fact p.val.Prime := ⟨p.property⟩; ‖v x‖ ≤ 1) →
    ∃ a b : 𝓞 K, (letI : Fact p.val.Prime := ⟨p.property⟩; ‖v a‖ = 1) ∧ (a : K) * x = b

/-! ## Shared disc factor (RankCircuits.Sharp.Target) -/

open Classical in
def discFactor (m : ℕ) : ℝ :=
  if ∃ k : ℕ, m = 2 ^ k then 1 else 4

end Conjectures.Bsd.ErUpperMegaB
