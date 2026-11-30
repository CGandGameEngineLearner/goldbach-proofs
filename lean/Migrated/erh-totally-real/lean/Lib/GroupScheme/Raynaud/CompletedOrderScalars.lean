import Lib.Adelic.Adeles.Basic
import Mathlib.LinearAlgebra.SModEq.Pow
import Mathlib.RingTheory.Perfection
import Mathlib.RingTheory.Finiteness.Ideal

/-! # Tame residue scalars at every CM order precision -/

noncomputable section

open NumberField IsDedekindDomain
open scoped Classical

namespace New.Raynaud

/-- A multiplicative system in a reduced special fibre lifts to compatible
multiplicative systems modulo every power of p. Frobenius roots are taken
in the perfect source. Each lift has an actual representative in the order. -/
private theorem exists_adic_representatives {R F : Type*} [CommRing R] [CommMonoid F]
    (p : ℕ) [Fact p.Prime] [PerfectRing F p] (J : Ideal R) (hpJ : (p : R) ∈ J)
    {L : ℕ} (bound : J ^ L ≤ Ideal.span {(p : R)}) (φ : F →* R ⧸ J) :
    let I := Ideal.span {(p : R)}
    ∃ (a : ℕ → F → R) (c : ∀ n : ℕ, F →* R ⧸ I ^ n),
      (∀ n u, Ideal.Quotient.mk (I ^ n) (a n u) = c n u) ∧
      (∀ n u, Ideal.Quotient.mk J (a n u) = φ u) ∧
      ∀ {m n : ℕ} (h : m ≤ n) (u : F), Ideal.Quotient.factorPow I h (c n u) = c m u := by
  let I := Ideal.span {(p : R)}
  let root := Perfection.liftMonoidHom p F (R ⧸ J) φ
  let read (n : ℕ) := (Perfection.coeffMonoidHom (R ⧸ J) p n).comp root
  let lift (n : ℕ) (u : F) := (read n u).out
  let step (n : ℕ) (u : F) := lift n u ^ p ^ n
  have proj (n : ℕ) (u : F) : Ideal.Quotient.mk J (lift n u) = read n u := Ideal.Quotient.mk_out _
  have down (n : ℕ) : J ^ (L*n+1) ≤ I ^ n := by
    refine (Ideal.pow_le_pow_right (by omega : L*n ≤ L*n+1)).trans ?_
    rw [pow_mul]
    exact Ideal.pow_right_mono bound n
  have step_one (n : ℕ) : step n 1 ≡ 1 [SMOD J ^ (n+1)] := by
    have eq : lift n 1 ≡ 1 [SMOD J] := by rw [SModEq.idealQuotientMk,proj,map_one,map_one]
    simpa only [one_pow] using eq.pow_pow_add_one hpJ n
  have step_mul (n : ℕ) (u v : F) : step n (u*v) ≡ step n u * step n v [SMOD J ^ (n+1)] := by
    have eq : lift n (u*v) ≡ lift n u * lift n v [SMOD J] := by
      rw [SModEq.idealQuotientMk,map_mul,proj,proj,proj,map_mul]
    simpa only [mul_pow] using eq.pow_pow_add_one hpJ n
  have succ (n : ℕ) (u : F) : step (n+1) u ≡ step n u [SMOD J ^ (n+1)] := by
    have eq : lift (n+1) u ^ p ≡ lift n u [SMOD J] := by
      rw [SModEq.idealQuotientMk,map_pow,proj,proj]
      exact (root u).property n
    simpa only [step,pow_succ' p, pow_mul] using eq.pow_pow_add_one hpJ n
  have stable {m n : ℕ} (hmn : m ≤ n) (u : F) : step n u ≡ step m u [SMOD J ^ (m+1)] := by
    induction n,hmn using Nat.le_induction with
    | base => rfl
    | succ k h ih => exact ((succ k u).mono (Ideal.pow_le_pow_right (Nat.succ_le_succ h))).trans ih
  let a (n : ℕ) := step (L*n)
  let c (n : ℕ) : F →* R ⧸ I ^ n := {
    toFun := fun u ↦ Ideal.Quotient.mk (I ^ n) (a n u)
    map_one' := ((step_one (L*n)).mono (down n)).trans (map_one (Ideal.Quotient.mk (I ^ n)))
    map_mul' := fun u v ↦ ((step_mul (L*n) u v).mono (down n)).trans (map_mul (Ideal.Quotient.mk (I ^ n)) _ _) }
  refine ⟨a,c,fun _ _ ↦ rfl,?_,?_⟩
  · intro n u
    change Ideal.Quotient.mk J (lift (L*n) u ^ p ^ (L*n)) = φ u
    rw [map_pow,proj]
    exact (Perfection.coeffMonoidHom_pow_p_pow_self (root u) (L*n)).trans
      (Perfection.coeffMonoidHom_zero_liftMonoidHom p φ u)
  · intro m n h u
    exact (stable (Nat.mul_le_mul_left L h) u).mono (down m)

/-- Global representatives for the selected residue field, multiplicative
modulo every p-power, acting as the given scalar at w and as one at all
other places above p. This includes zero in the residue field, whose
lift gives the complementary idempotent modulo every p-power. -/
theorem exists_compatible_residueScalars {E : Type} [Field E] [NumberField E]
    (p : ℕ) [Fact p.Prime] (w : FinPlace E) (hw : (p : 𝓞 E) ∈ w.asIdeal) :
    let R := 𝓞 E
    let I := Ideal.span {(p : R)}
    let F := R ⧸ w.asIdeal
    ∃ (a : ℕ → F → R) (c : ∀ n : ℕ, F →* R ⧸ I ^ n),
      (∀ n u, Ideal.Quotient.mk (I ^ n) (a n u) = c n u) ∧
      (∀ {m n : ℕ} (h : m ≤ n) (u : F), Ideal.Quotient.factorPow I h (c n u) = c m u) ∧
      (∀ n u, Ideal.Quotient.mk w.asIdeal (a n u) = u) ∧
      ∀ (v : FinPlace E), v ≠ w → (p : R) ∈ v.asIdeal →
        ∀ n u, Ideal.Quotient.mk v.asIdeal (a n u) = 1 := by
  classical
  let R := 𝓞 E
  let I : Ideal R := Ideal.span {(p : R)}
  let F := R ⧸ w.asIdeal
  let : Field F := Ideal.Quotient.field _
  let : CharP F p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    exact (map_natCast (Ideal.Quotient.mk w.asIdeal) p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hw))
  let V := {v : FinPlace E // (p : R) ∈ v.asIdeal}
  let : Fintype V := (finite_natCast_mem (K := E) p).fintype
  let J : Ideal R := ⨅ v : V, v.val.asIdeal
  have hpJ : (p : R) ∈ J := Ideal.mem_iInf.mpr fun v ↦ v.property
  have inc : J ≤ I.radical := by
    rw [Ideal.radical_eq_sInf]
    apply le_sInf
    rintro Q ⟨sub,prime⟩
    have mem : (p : R) ∈ Q := sub (Ideal.subset_span (Set.mem_singleton _))
    have ne : Q ≠ ⊥ := fun eq ↦ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : R) ≠ 0) (by simpa [eq] using mem)
    exact iInf_le (fun v : V ↦ v.val.asIdeal) ⟨⟨Q,prime,ne⟩,mem⟩
  obtain ⟨L,bound⟩ := Ideal.exists_pow_le_of_le_radical_of_fg inc (IsNoetherian.noetherian J)
  let v0 : V := ⟨w,hw⟩
  let factors (v : V) : F →* R ⧸ v.val.asIdeal := if e : v = v0 then e ▸ MonoidHom.id F else 1
  let crt := Ideal.quotientInfRingEquivPiQuotient (fun v : V ↦ v.val.asIdeal)
    (fun i j h ↦ i.val.isCoprime_of_ne j.val (Subtype.val_injective.ne h))
  let φ := crt.symm.toMonoidHom.comp (MonoidHom.pi factors)
  obtain ⟨a,c,red,res,comp⟩ := exists_adic_representatives p J hpJ bound φ
  have components (n : ℕ) (u : F) (v : V) : Ideal.Quotient.mk v.val.asIdeal (a n u) = factors v u := by
    exact (congrArg (fun z ↦ crt z v) (res n u)).trans (congrFun (crt.apply_symm_apply _) v)
  refine ⟨a,c,red,comp,fun n u ↦ ?_,fun v h hp n u ↦ ?_⟩
  · simpa [factors] using components n u v0
  · have ne : (⟨v,hp⟩ : V) ≠ v0 := fun e ↦ h (congrArg Subtype.val e)
    simpa [factors,ne] using components n u ⟨v,hp⟩

/-- Lifts supported at w: the identity of the residue field acts as
the w-projector and has residue zero at all other primes over p. -/
theorem exists_supported_residueScalars {E : Type} [Field E] [NumberField E]
    (p : ℕ) [Fact p.Prime] (w : FinPlace E) (hw : (p : 𝓞 E) ∈ w.asIdeal) :
    let R := 𝓞 E
    let I := Ideal.span {(p : R)}
    let F := R ⧸ w.asIdeal
    ∃ (a : ℕ → F → R) (c : ∀ n : ℕ, F →ₙ* R ⧸ I ^ n),
      (∀ n u, Ideal.Quotient.mk (I ^ n) (a n u) = c n u) ∧
      (∀ {m n : ℕ} (h : m ≤ n) (u : F), Ideal.Quotient.factorPow I h (c n u) = c m u) ∧
      (∀ n u, Ideal.Quotient.mk w.asIdeal (a n u) = u) ∧
      ∀ v : FinPlace E, v ≠ w → (p : R) ∈ v.asIdeal →
        ∀ n u, Ideal.Quotient.mk v.asIdeal (a n u) = 0 := by
  let I := Ideal.span {(p : 𝓞 E)}
  let F := 𝓞 E ⧸ w.asIdeal
  obtain ⟨a,c,red,comp,res,away⟩ := exists_compatible_residueScalars p w hw
  have idem (n : ℕ) : c n 0 * c n 0 = c n 0 := by rw [← map_mul,zero_mul]
  let d (n : ℕ) : F →ₙ* (𝓞 E ⧸ I ^ n) := {
    toFun := fun u ↦ c n u * (1 - c n 0)
    map_mul' := fun u v ↦ by
      rw [map_mul]
      have h : (1 - c n 0) * (1 - c n 0) = 1 - c n 0 := by
        simp only [mul_sub,sub_mul,idem,one_mul,mul_one,sub_self,sub_zero]
      calc
        _ = c n u * c n v * ((1-c n 0) * (1-c n 0)) := by rw [h]
        _ = _ := by ring }
  refine ⟨fun n u ↦ a n u * (1 - a n 0), d,fun n u ↦ ?_,fun {m n} h u ↦ ?_,
    fun n u ↦ ?_,fun v ne hp n u ↦ ?_⟩
  · simp only [map_mul,map_sub,map_one,red]; rfl
  · change Ideal.Quotient.factorPow I h (c n u * (1 - c n 0)) = c m u * (1 - c m 0)
    rw [map_mul,map_sub,map_one,comp,comp]
  · simp [res]
  · simp [away v ne hp]


open FiniteField in
/-- Every embedding of a finite residue field is a Frobenius translate
of the selected embedding into the same geometric residue field. -/
theorem exists_frobenius_reading {F k : Type*} [Field F] [Fintype F] [Field k]
    (p : ℕ) [Fact p.Prime] [CharP F p] (f g : F →+* k) {r : ℕ}
    (card : Fintype.card F = p ^ r) :
    ∃ i : Fin r, ∀ x, g x = f x ^ p ^ i.val := by
  let : CharP k p := charP_of_injective_ringHom f.injective p
  let : Algebra (ZMod p) F := ZMod.algebra _ p
  let : Algebra (ZMod p) k := ZMod.algebra _ p
  let ff : F →ₐ[ZMod p] k := .mk' f (ZMod.map_smul _)
  let gg : F →ₐ[ZMod p] k := .mk' g (ZMod.map_smul _)
  let d := Module.finrank (ZMod p) F
  have dr : d = r := by
    have h := Module.card_eq_pow_finrank (K := ZMod p) (V := F)
    rw [card,ZMod.card] at h
    exact (Nat.pow_right_injective (Fact.out : p.Prime).one_lt h).symm
  let B (n : Fin d) := ff.comp (frobeniusAlgHom (ZMod p) F ^ n.val)
  have inj : Function.Injective B := by
    intro i j eq
    apply (bijective_frobeniusAlgHom_pow (ZMod p) F).injective
    ext x
    exact f.injective (DFunLike.congr_fun eq x)
  obtain ⟨i,hi⟩ := (inj.bijective_of_nat_card_le
    ((card_algHom_le_finrank (ZMod p) F k).trans_eq (by simp [d]))).surjective gg
  refine ⟨i.cast dr,fun x ↦ ?_⟩
  have h := (DFunLike.congr_fun hi x).symm
  change g x = f ((frobeniusAlgHom (ZMod p) F ^ i.val) x) at h
  simpa [coe_frobeniusAlgHom] using h

/-- A residue value singles out the lift fixed by the residue cardinality,
even at finite precision and in a ramified local ring. -/
theorem sub_mem_of_tame_root {R : Type*} [CommRing R] [IsLocalRing R]
    (I : Ideal R) {q : ℕ} {x y : R} (hq : (q : IsLocalRing.ResidueField R) = 0)
    (red : IsLocalRing.residue R x = IsLocalRing.residue R y)
    (hx : x ^ q - x ∈ I) (hy : y ^ q = y) : x - y ∈ I := by
  let s := ∑ i ∈ Finset.range q, x ^ i * y ^ (q - 1 - i)
  have unit : IsUnit (s - 1) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    simp only [s,map_sub,map_sum,map_mul,map_pow,map_one,red,geom_sum₂_self,hq,zero_mul,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  apply (I.unit_mul_mem_iff_mem unit).mp
  rwa [sub_mul,one_mul,show s * (x-y) = _ from geom_sum₂_mul x y q,hy,sub_sub_sub_cancel_right]

end New.Raynaud
