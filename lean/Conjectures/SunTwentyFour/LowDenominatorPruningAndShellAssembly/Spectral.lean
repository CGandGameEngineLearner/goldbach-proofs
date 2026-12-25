import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Fibres
import Conjectures.Goldbach.FqMonicThreeIrreducibles.HayesSpectralPart1

noncomputable section
open Finset Polynomial
namespace SunLow
variable {p : ℕ} [Fact p.Prime]

lemma phase_zero {z : ℂ} (hz : IsPrimitiveRoot z p) :
    ∑ b : ZMod p, z^b.val = 0 := by
  refine Eq.trans ?_ (hz.geom_sum_eq_zero (Fact.out : p.Prime).one_lt)
  refine sum_nbij' ZMod.val (fun i => (i:ZMod p)) (fun b _ => mem_range.mpr (ZMod.val_lt b))
    (fun _ _ => mem_univ _) (fun _ _ => ZMod.natCast_zmod_val _)
    (fun _ hi => ZMod.val_natCast_of_lt (mem_range.mp hi)) (fun _ _ => rfl)

lemma trace_cancel {α : Type} (S : Finset α) (t : α → ZMod p) (z : ℂ)
    (hz : IsPrimitiveRoot z p) (Q : ℕ)
    (h : ∀ b, p * (S.filter (fun x => t x = b)).card ≤ Q) :
    ‖∑ x ∈ S, z^(t x).val‖ ≤ (Q:ℝ) - S.card := by
  let V := fun b => S.filter (fun x => t x = b)
  let M : ℝ := (Q:ℝ) / (p:ℝ)
  have hp := (Fact.out : p.Prime).pos
  have hb (b : ZMod p) : ((V b).card:ℝ) ≤ M := by
    unfold M
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast h b
  have hm : ∑ b : ZMod p, (M-(V b).card) = (Q:ℝ) - S.card := by
    have hsum : ∑ b : ZMod p, (V b).card = S.card := by
      unfold V
      simpa using sum_card_fiberwise_eq_card_filter S univ t
    rw [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,← Nat.cast_sum,hsum]
    unfold M
    rw [mul_div_cancel₀ _ (by positivity)]
  have he : ∑ b : ZMod p, ((↑(M - (V b).card : ℝ):ℂ) * z^b.val) =
      - ∑ x ∈ S, z^(t x).val := by
    simp only [Complex.ofReal_sub,Complex.ofReal_natCast,sub_mul,sum_sub_distrib]
    rw [← mul_sum,phase_zero hz,mul_zero,zero_sub]
    congr 1
    rw [← sum_fiberwise' S t (fun b => z^b.val)]
    simp only [sum_const,nsmul_eq_mul,V]
  rw [← hm,← norm_neg,← he]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hb b)),
    norm_pow,hz.norm'_eq_one hp.ne',one_pow,mul_one]

def roughConstant (p : ℕ) : ℝ := (overhead (4*p) : ℝ)+4*overhead 4+20

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {g : F[X]} {n : F}
def characterSum (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F] (g : F[X]) (n : F) (z : ℂ) :=
  ∑ xy ∈ cover g n, z^(trval p xy).val

theorem rough [Algebra (ZMod p) F] (hn : n ≠ 0) (hs : g.Separable) (hg : 0 < g.natDegree)
    (hg' : g.natDegree ≤ 4) {z : ℂ} (hz : IsPrimitiveRoot z p) :
    ‖characterSum p g n z‖ ≤ roughConstant p * Real.sqrt (Fintype.card F) := by
  have hl := card_lower hn hs hg hg'
  have ht := trace_cancel (cover g n) (trval p) z hz _ (trace_fibre hn hs hg hg')
  apply ht.trans
  have hh : (Fintype.card F:ℝ) ≤ (cover g n).card +
      4*((overhead 4:ℝ)*Nat.sqrt (Fintype.card F)+4) := by exact_mod_cast hl
  have hq : (1:ℝ) ≤ Real.sqrt (Fintype.card F) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have hsq : (Nat.sqrt (Fintype.card F):ℝ) ≤ Real.sqrt (Fintype.card F) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' (Fintype.card F))
  unfold roughConstant
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α:=ℝ) (overhead (4*p))),
    mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α:=ℝ) (overhead 4))]

def Spectral : Prop :=
  ∃ J : ℕ, ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    ∀ (g : Polynomial (ZMod p)) (n : ZMod p), 3 ≤ g.natDegree → g.natDegree ≤ 4 →
      g.Separable → n ≠ 0 → ∀ z : ℂ, IsPrimitiveRoot z p →
      ∃ s : Multiset ℂ, s.card ≤ 2^J ∧ ∀ (E : Type) [Field E] [Fintype E]
        [DecidableEq E] [Algebra (ZMod p) E] (d : ℕ), 0 < d → Fintype.card E = p^d →
        characterSum p (g.map (algebraMap (ZMod p) E)) (algebraMap (ZMod p) E n) z =
          - (s.map (fun α => α^d)).sum

theorem sharp (h : Spectral) : KummerBound := by
  classical
  obtain ⟨J,hJ⟩ := h
  refine ⟨J,?_⟩
  intro q hq h3 f b hl hu hs hb z hz
  obtain ⟨s,hsize,hm⟩ := hJ q h3 f b hl hu hs hb z hz
  have hp : 0 < q := by omega
  have hbound (d : ℕ) (hd : 1 ≤ d) :
      ‖(s.map (fun α => α^d)).sum‖ ≤ roughConstant q * (Real.sqrt (q:ℝ))^d := by
    let E := GaloisField q d
    let _ : Fintype E := Fintype.ofFinite E
    have hcard : Fintype.card E = q ^ d := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card q d (by omega)
    let φ := algebraMap (ZMod q) E
    have he : (f.map φ).natDegree = f.natDegree := natDegree_map_eq_of_injective φ.injective f
    have hh := rough (g:=f.map φ) ((map_ne_zero_iff φ φ.injective).mpr hb)
      hs.map (by omega) (by omega) hz
    have hes : Real.sqrt ((q:ℝ)^d) = (Real.sqrt (q:ℝ))^d := by
      rw [← Real.sqrt_sq (show (0:ℝ) ≤ Real.sqrt (q:ℝ)^d by positivity), ← pow_mul,
        mul_comm d, pow_mul,Real.sq_sqrt (by positivity)]
    unfold φ at hh
    rw [hm E d hd hcard,norm_neg,hcard,Nat.cast_pow,hes] at hh
    exact hh
  have hv (α : ℂ) (hα : α ∈ s) : ‖α‖ ≤ Real.sqrt q :=
    FqMonicThree.TrueL.multiset_power_radius (C:=roughConstant q) s α hα (by positivity)
      (by unfold roughConstant; positivity) 1 hbound
  have he := hm (ZMod q) 1 (by decide) (by simp)
  have hbase : (∑ xy ∈ cover f b, z ^ (xy.2⁻¹ : ZMod q).val) = -s.sum := by
    simpa [characterSum,trval,Algebra.trace_self_apply] using he
  rw [hbase,norm_neg]
  have hsum : ‖s.sum‖ ≤ (s.card:ℝ) * Real.sqrt q := by
    clear he hm hbound hsize hbase
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      rw [add_comm _ (Real.sqrt _)]
      exact (norm_add_le _ _).trans (add_le_add (hv a (by simp)) (ih (fun x hx => hv x (by simp [hx]))))
  exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by positivity))

end SunLow
