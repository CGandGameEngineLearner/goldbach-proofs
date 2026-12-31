
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.WDIsomorphism
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.LLCGL2Hitchin.WDGenerators
import Mathlib.Data.Nat.GCD.Basic



/-!
# Existence on the standard plane

The inertia order bound for all three constructions is q² − 1. The off-diagonal
Frobenius is semisimple since it satisfies the separable polynomial X² − r.
-/

namespace LanglandsGaloisGeo.LLCGL2Hitchin.WD

open Module Polynomial

variable {K : Type*} [Field K] {q : ℕ}

def diag (a b : K) : End K (K × K) where
  toFun v := (a * v.1, b * v.2)
  map_add' x y := by simp [mul_add]
  map_smul' t x := by simp [mul_left_comm]

lemma diag_apply (a b : K) (v : K × K) : diag a b v = (a * v.1, b * v.2) := rfl

def exchange (r : K) : End K (K × K) where
  toFun v := (r * v.2, v.1)
  map_add' x y := by simp [mul_add]
  map_smul' t x := by simp [mul_left_comm]

lemma exchange_apply (r : K) (v : K × K) : exchange r v = (r * v.2, v.1) := rfl

def lower : End K (K × K) where
  toFun v := (0, v.1)
  map_add' x y := by simp
  map_smul' t x := by simp

lemma lower_apply (v : K × K) : lower v = (0, v.1) := rfl

lemma standard_plane : finrank K (K × K) = 2 := by
  rw [finrank_prod, Module.finrank_self]

lemma standard_independent :
    LinearIndependent K ![((1, 0) : K × K), (0, 1)] := by
  refine linearIndependent_fin2.mpr ⟨?_, ?_⟩
  · change ((0, 1) : K × K) ≠ (0, 0)
    simp
  · change ∀ r : K, r • ((0, 1) : K × K) ≠ (1, 0)
    simp

lemma diag_injective {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    Function.Injective (diag a b) := by
  intro v w h
  rw [diag_apply, diag_apply, Prod.mk.injEq] at h
  exact Prod.ext (mul_left_cancel₀ ha h.1) (mul_left_cancel₀ hb h.2)

lemma diag_semisimple (a b : K) : Diagonalizable (diag a b) := by
  refine ⟨(1, 0), (0, 1), a, b, standard_independent, ?_, ?_⟩
  all_goals simp [diag_apply]

lemma diag_power (a b : K) (m : ℕ) (v : K × K) :
    (diag a b ^ m) v = (a ^ m * v.1, b ^ m * v.2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, diag_apply, pow_succ', pow_succ']
    simp only [mul_assoc]

lemma power_bound (hq : 1 < q) (a : Kˣ) (ha : (a ^ q) ^ q = a) :
    (a : K) ^ (q ^ 2 - 1) = 1 := by
  have h₂ : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
  apply mul_right_cancel₀ a.ne_zero
  rw [← pow_succ, Nat.sub_add_cancel h₂, pow_two, pow_mul, one_mul]
  exact_mod_cast ha

lemma tame_diag (hq : 1 < q) (a b : Kˣ) (ha : (a ^ q) ^ q = a)
    (hb : (b ^ q) ^ q = b) :
    ∃ m : ℕ, 0 < m ∧ Nat.Coprime q m ∧ diag (a : K) (b : K) ^ m = 1 := by
  have h₂ : 1 < q ^ 2 := Nat.one_lt_pow (by decide) hq
  refine ⟨q ^ 2 - 1, Nat.sub_pos_of_lt h₂, ?_, ?_⟩
  · rw [← Nat.coprime_pow_left_iff (n := 2) (by decide),
      Nat.coprime_self_sub_right h₂.le]
    exact Nat.coprime_one_right _
  · apply LinearMap.ext
    intro v
    simp [diag_power, power_bound hq a ha, power_bound hq b hb]

lemma direct_rel (a b : Kˣ) (r s : K) (ha : a ^ q = a) (hb : b ^ q = b) (v : K × K) :
    diag (a : K) b (diag r s v) = diag r s ((diag (a : K) b ^ q) v) := by
  have ha' : (a : K) ^ q = a := by exact_mod_cast ha
  have hb' : (b : K) ^ q = b := by exact_mod_cast hb
  simp [diag_apply, diag_power, ha', hb', mul_left_comm]

lemma exchange_injective (r : Kˣ) : Function.Injective (exchange (r : K)) := by
  intro v w h
  rw [exchange_apply, exchange_apply, Prod.mk.injEq] at h
  exact Prod.ext h.2 (mul_left_cancel₀ r.ne_zero h.1)

lemma exchange_semisimple [CharZero K] [IsAlgClosed K] (r : Kˣ) :
    Diagonalizable (exchange (r : K)) := by
  refine diagonalize (F := exchange (r : K)) (standard_plane (K := K)) ?_
  apply End.isSemisimple_of_squarefree_aeval_eq_zero
    (separable_X_pow_sub_C (r : K) (n := 2) (by simp) r.ne_zero).squarefree
  simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
  apply LinearMap.ext
  intro v
  rw [pow_two, mul_apply_eq_comp, exchange_apply, exchange_apply]
  rfl

lemma exchange_rel (a : Kˣ) (r : K) (ha : (a ^ q) ^ q = a) (v : K × K) :
    diag (a : K) ↑(a ^ q) (exchange r v) =
    exchange r ((diag (a : K) ↑(a ^ q) ^ q) v) := by
  have ha' : ((a : K) ^ q) ^ q = a := by exact_mod_cast ha
  simp [diag_apply, diag_power, exchange_apply, ha', mul_left_comm]

theorem realizePrincipal (hq : 1 < q) (a r b s : Kˣ) (ha : a ^ q = a) (hb : b ^ q = b) :
    ∃ D : Datum K (K × K) q, D.Principal a.val r.val b.val s.val := by
  let D : Datum K (K × K) q := {
    dim := standard_plane
    size := hq
    F := diag r s
    T := diag a b
    N := 0
    frob := diag_injective r.ne_zero s.ne_zero
    inertia := diag_injective a.ne_zero b.ne_zero
    tame := tame_diag hq a b (by rw [ha, ha]) (by rw [hb, hb])
    semisimple := diag_semisimple _ _
    inertiaSplit := diag_semisimple _ _
    frob_inertia := direct_rel a b r s ha hb
    frob_monodromy := by simp
    inertia_monodromy := by simp
    nil := by simp
  }
  refine ⟨D, rfl, (1, 0), (0, 1), standard_independent, ?_, ?_, ?_, ?_⟩
  all_goals simp [D, diag_apply]

theorem realizeJordan [CharZero K] (hq : 1 < q) (a r : Kˣ) (ha : a ^ q = a) :
    ∃ D : Datum K (K × K) q, D.Jordan a.val r.val := by
  have nq : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let D : Datum K (K × K) q := {
    dim := standard_plane
    size := hq
    F := diag r ((q : K)⁻¹ * (r : K))
    T := diag a a
    N := lower
    frob := diag_injective r.ne_zero (mul_ne_zero (inv_ne_zero nq) r.ne_zero)
    inertia := diag_injective a.ne_zero a.ne_zero
    tame := tame_diag hq a a (by rw [ha, ha]) (by rw [ha, ha])
    semisimple := diag_semisimple _ _
    inertiaSplit := diag_semisimple _ _
    frob_inertia := direct_rel a a _ _ ha ha
    frob_monodromy := by simp [diag_apply, lower_apply, mul_assoc]
    inertia_monodromy := by simp [diag_apply, lower_apply]
    nil := by intro x; rfl
  }
  refine ⟨D, (1, 0), standard_independent, ?_, ?_⟩
  all_goals simp [D, diag_apply]

theorem realizeInduction [CharZero K] [IsAlgClosed K] (hq : 1 < q) (a r : Kˣ)
    (ha : (a ^ q) ^ q = a) :
    ∃ D : Datum K (K × K) q, D.Induction a.val r.val := by
  let D : Datum K (K × K) q := {
    dim := standard_plane
    size := hq
    F := exchange r
    T := diag a ↑(a ^ q)
    N := 0
    frob := exchange_injective r
    inertia := diag_injective a.ne_zero (a ^ q).ne_zero
    tame := tame_diag hq a (a ^ q) ha (by rw [ha])
    semisimple := exchange_semisimple r
    inertiaSplit := diag_semisimple _ _
    frob_inertia := exchange_rel a r ha
    frob_monodromy := by simp
    inertia_monodromy := by simp
    nil := by simp
  }
  refine ⟨D, rfl, (1, 0), ?_, ?_, ?_⟩
  · simpa [D, exchange_apply] using standard_independent (K := K)
  · simp [D, diag_apply]
  · simp [D, exchange_apply]

end LanglandsGaloisGeo.LLCGL2Hitchin.WD
