import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.LogCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.AbcStatementComputableRelativeAbc
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.AdmCondition

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth

def ComputableLogCondition : Prop := ∀ B : ℕ → ℕ, Computable B →
  Computable (fun a : ℕ × ℕ × ℕ => arithmeticRoth_62 B a.1 a.2.1 a.2.2) ∧
    Computable (fun a : ℕ × ℕ => logInProof_40 (arithmeticRoth_62 B) a.1 a.2)

theorem logIdentity_57 (m : ℕ) : Nat.log 2 (m + 1) =
    if 2 ^ (Nat.log 2 m + 1) ≤ m + 1 then Nat.log 2 m + 1 else Nat.log 2 m := by
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hle : 2 ^ Nat.log 2 m ≤ m + 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · exact (Nat.pow_log_le_self 2 hm.ne').trans (Nat.le_succ m)
  split_ifs with h
  · refine Nat.log_eq_of_pow_le_of_lt_pow h ?_
    have e : m + 1 = 2 ^ (Nat.log 2 m + 1) := le_antisymm (by omega) h
    rw [e, pow_succ 2 (Nat.log 2 m + 1)]
    have : 0 < 2 ^ (Nat.log 2 m + 1) := by positivity
    omega
  · exact Nat.log_eq_of_pow_le_of_lt_pow hle (by omega)

theorem primrecLog : Primrec (Nat.log 2) := by
  have hpowImpl : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hs : Primrec₂ fun (m acc : ℕ) => if 2 ^ (acc + 1) ≤ m + 1 then acc + 1 else acc :=
    Primrec.ite (Primrec.nat_le.comp
        (hpowImpl.comp (Primrec.const 2) (Primrec.succ.comp Primrec.snd))
        (Primrec.succ.comp Primrec.fst))
      (Primrec.succ.comp Primrec.snd) Primrec.snd
  refine Primrec.of_eq (Primrec.nat_rec₁ 0 hs) fun m => ?_
  induction m with
  | zero => simp
  | succ m ih =>
    rw [logIdentity_57, ← ih]

theorem computableGtSearchProcedure {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

theorem computableGt_211 {α : Type} [Primcodable α] {n d t : α → ℕ} (hn : Computable n)
    (hd : Computable d) (ht : Computable t) : Computable fun a => arithmeticRoth_30 (n a) (d a) (t a) := by
  have he : Computable fun a => arithmeticRoth_13 (n a) (d a) (t a) :=
    coeffMemW (coeffMemW (coeffMemW (computableGtC 32) hn) (computableGtPow hd (computableGtC 2))) (coeffIdentity ht (computableGtC 1))
  have hK : Computable fun a => arithmeticRoth_12 (n a) (d a) (t a) :=
    coeffMemW (coeffMemW (computableGtSearchProcedure hd (computableGtC 1)) (coeffIdentity hn (computableGtC 2))) (coeffIdentity he (computableGtC 1))
  have hE : Computable fun a => explicitBoundsRothTheorem (2 * (n a - 1)) (arithmeticRoth_13 (n a) (d a) (t a)) :=
    have hS := coeffMemW (computableGtC 2) (computableGtSearchProcedure hn (computableGtC 1))
    computableGtPow (coeffIdentity (coeffIdentity he hS) (computableGtC 4)) (coeffIdentity (coeffMemW (computableGtC 2) hS) (computableGtC 2))
  have hh : Computable fun a => arithmeticRoth_53 (n a) (d a) (t a) :=
    coeffIdentity (coeffIdentity hE hK) (coeffMemW (computableGtC 4) hn)
  exact coeffIdentity (coeffIdentity (coeffMemW (computableGtC 6) hh) he) (coeffMemW (computableGtC 8) (coeffIdentity hd (computableGtC 2)))

theorem computableGt_251 {α : Type} [Primcodable α] {B : ℕ → ℕ} (cBImpl : Computable B)
    {n d t : α → ℕ} (hn : Computable n) (hd : Computable d) (ht : Computable t) :
    Computable fun a => arithmeticRoth_62 B (n a) (d a) (t a) := by
  have hk := computableGt_211 hn hd ht
  have hB : Computable fun a => B (arithmeticRoth_30 (n a) (d a) (t a)) := cBImpl.comp hk
  have hL : Computable fun a =>
      arithmeticRoth_10 (B (arithmeticRoth_30 (n a) (d a) (t a))) (B (arithmeticRoth_30 (n a) (d a) (t a))) (arithmeticRoth_30 (n a) (d a)
          (t a)) :=
    coeffMemW (coeffIdentity (coeffIdentity hB hB) (computableGtC 1)) (computableGtPow (coeffIdentity hk (computableGtC 1)) (computableGtC 2))
  exact coeffMemW (coeffIdentity hL (computableGtC 1)) (computableGtPow (coeffIdentity hd (computableGtC 2)) (computableGtC 2))

theorem computableComputableGt_5 : ComputableLogCondition := by
  intro B cBImpl
  have h1 : Computable fun a : ℕ × ℕ × ℕ => a.1 := Computable.fst
  have h2 : Computable fun a : ℕ × ℕ × ℕ => a.2.1 := Computable.fst.comp Computable.snd
  have h3 : Computable fun a : ℕ × ℕ × ℕ => a.2.2 := Computable.snd.comp Computable.snd
  refine ⟨computableGt_251 cBImpl h1 h2 h3, ?_⟩
  have hd : Computable fun a : ℕ × ℕ => a.1 := Computable.fst
  have ht : Computable fun a : ℕ × ℕ => a.2 := Computable.snd
  have hN : Computable fun a : ℕ × ℕ => logInProof_29 a.1 a.2 :=
    coeffIdentity (coeffMemW (coeffMemW (computableGtC 12) (coeffIdentity (primrecLog.to_comp.comp hd) (computableGtC 1)))
      (computableGtPow (coeffIdentity ht (computableGtC 1)) (computableGtC 2))) (computableGtC 2)
  have hT : Computable fun a : ℕ × ℕ => arithmeticRoth_9 a.2 := coeffIdentity (coeffMemW (computableGtC 12) ht) (computableGtC 11)
  exact coeffMemW (coeffIdentity hd (computableGtC 4)) (coeffIdentity (computableGt_251 cBImpl hN hd hT)
    (coeffMemW (coeffMemW (computableGtC 8) (coeffIdentity hd (computableGtC 2))) (coeffIdentity ht (computableGtC 1))))

end ExplicitBounds.RothTheorem
