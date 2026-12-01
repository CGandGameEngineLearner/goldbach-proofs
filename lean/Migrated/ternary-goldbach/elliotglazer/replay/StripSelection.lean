import StripCover
import BoundedBands

open Real GoldbachEnergy
noncomputable section
namespace GoldbachBoxes

structure Slab where
  a : ℚ
  b : ℚ
  factor : ℕ
  rows : Array Box

def Slab.Holds (s : Slab) (N : ℝ) : Prop :=
  (s.a:ℝ) ≤ Real.log N ∧ Real.log N ≤ (s.b:ℝ) ∧ minorOrder N = (s.factor:ℝ)*(Real.log N)^4

def Slab.ScalarProof (s : Slab) : Prop :=
  ∀ N : ℝ, 2*10^19 ≤ N → s.Holds N →
    ∀ q : ℕ, 0<q → ∀ δ : ℝ, ∀ i : ℕ, i<s.rows.size → (s.rows[i]!).Covers q (|δ| * 2^32) →
      ∃ g u : ZeroTiling, twistedBudget N q δ g u + minorPrincipalBudget N q δ ≤ 0.315*N/Real.log N

theorem from_partition (s : Slab) (Q cap : ℕ)
    (ha : 0 < (s.a:ℝ)) (hF : 0 < (s.factor:ℝ))
    (hQ : (s.factor:ℝ)*(s.b:ℝ)^4 ≤ Q)
    (hCap : Real.exp (s.b:ℝ)*(2:ℝ)^32 ≤ (cap:ℝ)*((s.factor:ℝ)*(s.a:ℝ)^4))
    (cover : ∀ {q : ℕ} {t : ℝ}, 0 < q → q ≤ Q → 0 ≤ t → (q:ℝ)*t ≤ cap →
      ∃ i : ℕ, i < s.rows.size ∧ (s.rows[i]!).Covers q t)
    (hNum : s.ScalarProof) {N : ℝ} (hn : 2*10^19 ≤ N) (hs : s.Holds N) : MinorBudgetAt N := by
  intro q hq hl δ hd
  obtain ⟨h1,h2,ho⟩ := hs
  let L := Real.log N
  have hN : 0<N := by linarith
  have hq0 : (0:ℝ)<q := by exact_mod_cast hq
  have hL : 0 < Real.log N := ha.trans_le h1
  rw [ho] at hl hd
  have hbound := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le h2 4) hF.le).trans hQ
  have hqi : q ≤ Q := by exact_mod_cast hl.trans hbound
  have hv := (le_div_iff₀ (by positivity : 0 < (s.factor:ℝ)*(Real.log N)^4*q)).mp hd
  have hsm := pow_le_pow_left₀ ha.le h1 4
  have he : N ≤ Real.exp (s.b:ℝ) := (Real.log_le_iff_le_exp hN).mp h2
  have hsmall : |δ| * ((s.factor:ℝ)*(s.a:ℝ)^4*q) ≤ N := by
    apply le_trans _ hv
    gcongr
  have hprod := (mul_le_mul_of_nonneg_right (hsmall.trans he) (by norm_num : 0 ≤ (2:ℝ)^32)).trans hCap
  have hden : 0 < (s.factor:ℝ)*(s.a:ℝ)^4 := by positivity
  have hsub : (q:ℝ) * (|δ| * 2^32) ≤ cap := by
    apply le_of_mul_le_mul_right _ hden
    convert hprod using 1 <;> ring
  obtain ⟨i,hi,hr⟩ := cover hq hqi (by positivity) hsub
  exact hNum N hn ⟨h1,h2,ho⟩ q hq δ i hi hr

#print axioms from_partition
end GoldbachBoxes
