import Conjectures.Goldbach.DswStepGammaProgression.Actual
import Conjectures.Goldbach.DswStepGammaProgression.GPSparse
import Conjectures.Goldbach.DswStepGammaProgression.Assembly

/- Coprime -/
section
/- WordUnits, average and phi_lo adapted from DswStepPerturbedSawinSum.Signs by @xiao-qiu-qiu, 10423e4295. -/
section
open Finset Polynomial Equiv GpFruit
open scoped Classical
noncomputable section
namespace GammaProg.Word
variable {K J : Type} [Field K] [Fintype K] [Fintype J] {p b d m : ℕ} [Fact p.Prime] [NeZero b]

def copSum (r d : ℕ) (g : K[X]) :=
  signed (r-d) (fun B => ∑ D : M K d, if IsCoprime (B*D.val) g then (1:ℤ) else 0)

lemma phi_lo (τ : Equiv.Perm J) (hj : m+1 = Fintype.card J)
    (hq : 2*(m+1) ≤ p^b) :
    (p^b)^(m+1) ≤ 2*Fintype.card (Silent.UnitsV τ p b) := by
  have he := (Silent.unit_bounds τ (pow_pos (Fact.out : p.Prime).pos b) hj).2
  rw [← hj] at he
  rw [Silent.card_units,pow_succ']
  have h := Nat.mul_le_mul_right ((p^b)^m) hq
  rw [mul_assoc] at h
  omega

lemma average {k : ℕ} (u : Perm (Fin d) → Perm (Fin k) → ℂ)
    (v : Perm (Fin d) → Perm (Fin k) → ℂ) {X Y M : ℂ} {C : ℝ}
    (hx : (d.factorial:ℂ)*k.factorial*X =
      ∑ a, ∑ b, (-1:ℂ)^k * (Perm.sign b:ℤ) * u a b)
    (hy : (d.factorial:ℂ)*k.factorial*Y =
      ∑ a, ∑ b, (-1:ℂ)^k * (Perm.sign b:ℤ) * v a b)
    (h : ∀ a b, ‖u a b - v a b/M‖ ≤ C) :
    ‖X-Y/M‖ ≤ C := by
  have hp : 0 < (d.factorial:ℝ)*k.factorial := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [← Complex.norm_natCast,← Complex.norm_natCast,← norm_mul,← norm_mul,
    mul_sub,← mul_div_assoc,hx,hy,Finset.sum_div,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a : Perm (Fin d), ∑ _b : Perm (Fin k), C := by
      apply sum_le_sum
      intro a _
      rw [sum_div,← sum_sub_distrib]
      refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro b _
      rw [mul_div_assoc,← mul_sub,norm_mul,norm_mul,norm_pow,norm_neg,norm_one,
        GammaProg.RH.norm_sign_cast,one_pow,one_mul,one_mul]
      exact h a b
    _ = _ := by
      rw [norm_mul,Complex.norm_natCast,Complex.norm_natCast]
      simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
      rw [mul_assoc]

end GammaProg.Word
end
end

section
open Finset Equiv Polynomial GpFruit
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {K J I : Type} [Field K] {p b d k r : ℕ} [Fact p.Prime]
variable (f : K →+* Bar p)

private lemma coprime_rootPoly [Fintype I] {g : K[X]} (hg : g ≠ 0)
    (α : J → Bar p) (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z) (x : I → Bar p) :
    IsCoprime (rootPoly x) (g.map f) ↔ ∀ i j, x i ≠ α j := by
  rw [rootPoly, IsCoprime.prod_left_iff]
  simp only [mem_univ, forall_true_left]
  refine forall_congr' fun i => ?_
  rw [(irreducible_X_sub_C (x i)).coprime_iff_not_dvd, dvd_iff_isRoot,
    ← mem_roots (Polynomial.map_ne_zero hg), hα]
  exact ⟨fun h j hj => h ⟨j, hj.symm⟩, fun h ⟨j, hj⟩ => h j hj.symm⟩

variable [Fintype K] [Fintype J] [NeZero b] (hq : Fintype.card K = p ^ b)

private lemma pair_goodWords {g : K[X]} (hg : g ≠ 0)
    (α : J → Bar p) (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z)
    (σ : Perm (Fin d)) (τ : Perm (Fin k)) :
    (∑ u : Descent.V σ p b, ∑ v : Descent.V τ p b, twist τ *
      (if IsCoprime ((polyOf f hq v).val * (polyOf f hq u).val) g then (1 : ℤ) else 0)) =
      twist τ * ((Silent.goodWords (Equiv.sumCongr σ τ) b α).card : ℤ) := by
  rw [Silent.goodWords, ← sum_boole, mul_sum, ← Equiv.sum_comp (joinEquiv p b σ τ),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  have h : IsCoprime ((polyOf f hq v).val * (polyOf f hq u).val) g ↔
      ∀ i j, (joinEquiv p b σ τ (u, v)).val i ≠ α j := by
    rw [← Polynomial.isCoprime_map f, Polynomial.map_mul, polyOf_map, polyOf_map,
      mul_comm, ← rootPoly_sum]
    exact coprime_rootPoly f hg α hα (Sum.elim u.val v.val)
  by_cases hp : IsCoprime ((polyOf f hq v).val * (polyOf f hq u).val) g
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  · rw [ite_eq_right hp, ite_eq_right (mt h.mpr hp)]

include hq in
theorem copSum_goodWords (hd : d ≤ r) {g : K[X]} (hg : Squarefree g)
    (α : J → Bar p) (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z) :
    (Nat.factorial d : ℤ) * (Nat.factorial (r - d) : ℤ) * copSum r d g =
      ∑ σ : Perm (Fin d), ∑ τ : Perm (Fin (r - d)),
        (-1 : ℤ) ^ (r - d) * (Perm.sign τ : ℤ) *
          ((Silent.goodWords (Equiv.sumCongr σ τ) b α).card : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  let W (A D : K[X]) : ℤ := if IsCoprime (A * D) g then 1 else 0
  have he : copSum (d + k) d g = signed k (fun A => ∑ D : M K d, W A D.val) := by
    rw [copSum, Nat.add_sub_cancel_left]
  rw [he, Nat.add_sub_cancel_left, ← pair_average f hq d k W]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  have ht : twist τ = (-1 : ℤ) ^ k * (Perm.sign τ : ℤ) := by
    rw [twist, Fintype.card_fin]
  rw [← ht]
  exact pair_goodWords f hq hg.ne_zero α hα σ τ

end GammaProg.Word
end
end

noncomputable section
open Polynomial Finset GammaBezoutAux GpFruit
open scoped Classical
namespace GammaProg.Word
open RH
variable {K J : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype J]
variable {p b d m n : ℕ} [Fact p.Prime] [NeZero b] {g : K[X]}

lemma one_point (hg : g.Monic) (y : K[X]) :
    (∑ a ∈ unitsAt g, if g ∣ y-a then (1:ℤ) else 0) = if IsCoprime y g then 1 else 0 := by
  by_cases h : IsCoprime y g
  · rw [ite_eq_left h]
    obtain ⟨a,ha⟩ := (mk_monic_equiv hg).surjective (AdjoinRoot.mk g y)
    change AdjoinRoot.mk g a.val = AdjoinRoot.mk g y at ha
    have hu := mk_unit_iff.mp (ha ▸ mk_unit_iff.mpr h : IsUnit (AdjoinRoot.mk g a.val))
    rw [sum_eq_single_of_mem a.val (show a.val ∈ unitsAt g from mem_filter.mpr ⟨a.property,hu⟩),
      ite_eq_left (AdjoinRoot.mk_eq_mk.mp ha.symm)]
    intro b hb hne
    exact ite_eq_right fun hd => hne (mk_monic_inj hg (mem_filter.mp hb).1 a.property
      ((AdjoinRoot.mk_eq_mk.mpr hd).symm.trans ha.symm))
  rw [ite_eq_right h]
  refine sum_eq_zero fun b hb => ite_eq_right fun hd => h (mk_unit_iff.mp ?_)
  rw [AdjoinRoot.mk_eq_mk.mpr hd]
  exact mk_unit_iff.mpr (mem_filter.mp hb).2

lemma all_units (hg : g.Monic) (hd : d ≤ n) :
    (copSum n d g:ℝ) = total n d g := by
  rw [← sum_prog hg]
  have hh : copSum n d g = ∑ a ∈ unitsAt g, signedClass n d g a := by
    simp only [copSum,signedClass,signed]
    rw [sum_comm (s:=unitsAt g)]
    refine sum_congr rfl fun B _ => ?_
    rw [← mul_sum,sum_comm (s:=unitsAt g)]
    simp_rw [one_point hg]
  rw [hh,Int.cast_sum]
  exact sum_congr rfl fun a _ => actual hd g a

def centerCost (m s d : ℕ) := 25/9 * ((m.choose d : ℝ) * Small.B m s)

lemma uniform (hm : 1 ≤ m) (hd : d ≤ m) (hg : g.Monic) (he : g.natDegree = m+1)
    (τ : Equiv.Perm J) (hj : m+1 = Fintype.card J)
    (h9 : 9 ≤ Fintype.card K) (hq : 2*(m+1) ≤ Fintype.card K) (hc : Fintype.card K = p^b)
    (s : ℕ) :
    ‖(copSum (m+1+s) d g:ℂ) / (Fintype.card (Silent.UnitsV τ p b):ℂ)‖ ≤ centerCost m s d := by
  have hp : 0 < (phi g:ℝ) := Nat.cast_pos.mpr (phi_pos hg)
  have hl : (phi g:ℝ) ≤ 2 * Fintype.card (Silent.UnitsV τ p b) := by
    have ht : phi g ≤ Fintype.card K ^ (m+1) := by
      rw [← he,← card_mon (F:=K)]
      exact card_filter_le _ _
    rw [hc] at ht
    exact_mod_cast ht.trans (phi_lo (p:=p) (b:=b) τ hj (hq.trans_eq hc))
  have hm' := Principal.mean_bound hg he hm hd h9 s
  rw [mean,abs_div,abs_of_pos hp,div_le_iff₀ hp] at hm'
  rw [norm_div,Complex.norm_natCast,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,
    all_units hg (by omega)]
  refine (div_le_iff₀ (Nat.cast_pos.mpr (Silent.units_pos τ))).mpr ?_
  exact hm'.trans ((mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by
    unfold centerCost;ring))
end Word
end GammaProg
end
end

/- GPGeneric -/
section
-- Adapted from DswStepPerturbedSawinSum/Witt by @xiao-qiu-qiu 10423e4295.

/- Generic -/
section
open Finset GammaDwork Polynomial GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Weak
open Descent Table

variable {K J : Type} [Field K] [Fintype K] [Fintype J]
variable {p b r d m : ℕ} [Fact p.Prime] [NeZero b]
variable {g a : K[X]} (f : K →+* Bar p)

abbrev Rows (r d : ℕ) := Fin d ⊕ Fin (r-d)

lemma card_rows (hd : d ≤ r) : Fintype.card (Rows r d) = r := by
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Nat.add_sub_of_le hd]

def amplitude (m : ℕ) (o : Rows r d) : ℝ :=
  Sparse.constant o (Fin m) (Option (Fin m)) + GammaProg.Word.centerCost m (r-(m+1)) d

lemma amplitude_pos (m : ℕ) (o : Rows r d) : 0 ≤ amplitude m o := by
  unfold amplitude Sparse.constant GammaProg.Word.centerCost
  positivity

def regular (r d : ℕ) (τ : Equiv.Perm (Option (Fin m))) (q : ℕ)
    (α β : Option (Fin m) → Bar p) :=
  ∀ σ : Equiv.Perm (Rows r d), Eligible (Fin m) (padicResidueLift p) σ τ q α β

theorem generic_bound (hm : 2 ≤ m) (hmr : m < r) (hd : d < m)
    (h9 : 9 ≤ Fintype.card K) (hc : Fintype.card K = p^b) (hq : 2*(m+1) ≤ Fintype.card K)
    (hg : g.Monic) (hdeg : g.natDegree = m+1) [DecidableEq K] (hs : Squarefree g)
    (a : K[X]) (α β : Option (Fin m) → Bar p)
    (hα : ∀ z, z ∈ (g.map f).roots ↔ ∃ j, α j = z)
    (hβ : ∀ j, β j = (-1 : Bar p) ^ r * eval (α j) (a.map f))
    (τ : Equiv.Perm (Option (Fin m))) (hi : Function.Injective α)
    (ha : invariant τ (p^b) α) (hv : invariant τ (p^b) β) (hn : ∀ j, β j ≠ 0)
    (o : Rows r d) (hreg : regular r d τ (p^b) α β) :
    |GammaProg.prog r d g a| ≤ amplitude m o * Real.sqrt (Fintype.card K:ℝ) ^ (r-m-1) := by
  have hdr : d ≤ r := by omega
  have hcard := card_rows hdr
  have hJ : m+1 = Fintype.card (Option (Fin m)) := by simp
  let _ : Nontrivial (Rows r d) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let _ : Nonempty (Fin m) := Fintype.card_pos_iff.mp (by simp; omega)
  let W (i : Equiv.Perm (Fin d)) (j : Equiv.Perm (Fin (r-d))) : ℂ :=
    (words (Equiv.sumCongr i j) b α β).card
  let T (i : Equiv.Perm (Fin d)) (j : Equiv.Perm (Fin (r-d))) : ℂ :=
    (Silent.goodWords (Equiv.sumCongr i j) b α).card
  let M : ℂ := Fintype.card (Silent.UnitsV τ p b)
  let D := Sparse.constant o (Fin m) (Option (Fin m))
  have hx := congrArg (fun x : ℤ => (x:ℂ)) (GammaProg.Word.signedClass_words f hc hdr hs a α β hα hβ)
  have hy := congrArg (fun x : ℤ => (x:ℂ)) (GammaProg.Word.copSum_goodWords f hc hdr hs α hα)
  push_cast at hx hy
  have he : ‖(GammaProg.signedClass r d g a:ℂ)-(GammaProg.Word.copSum r d g:ℂ)/M‖ ≤
      D * Real.sqrt (Fintype.card K:ℝ) ^ (r-m-1) := by
    refine GammaProg.Word.average W T hx hy ?_
    intro i j
    have hw := Sparse.word_bound o (Equiv.sumCongr i j) τ hv hn
      (by simp : Fintype.card (Fin m) + 1 = Fintype.card (Option (Fin m)))
      ha hi (hreg _)
    rw [hcard,← hJ,← hc,← Nat.sub_sub] at hw
    exact hw
  have hu : ‖(GammaProg.Word.copSum r d g:ℂ)/M‖ ≤ GammaProg.Word.centerCost m (r-(m+1)) d :=
    by
      have hw := GammaProg.Word.uniform (by omega : 1 ≤ m) hd.le hg hdeg τ hJ h9 hq hc (r-(m+1))
      rw [Nat.add_sub_of_le hmr] at hw
      exact hw
  have h₁ : 1 ≤ Real.sqrt (Fintype.card K:ℝ) :=
    Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  have h₂ : 0 ≤ GammaProg.Word.centerCost m (r-(m+1)) d := by unfold GammaProg.Word.centerCost; positivity
  rw [← GammaProg.actual hdr g a,← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_intCast,
    amplitude,add_mul]
  exact (norm_le_norm_sub_add _ ((GammaProg.Word.copSum r d g:ℂ)/M)).trans
    (add_le_add he (hu.trans (le_mul_of_one_le_right h₂ (one_le_pow₀ h₁))))

def dropSet (q : ℕ) (α β : Option (Fin m) → Bar p)
    (τ : Equiv.Perm (Option (Fin m))) (σ : Equiv.Perm (Rows r d)) (v : K → Bar p) :=
  univ.filter fun x => x ≠ 0 ∧
    ¬ Eligible (Fin m) (padicResidueLift p) σ τ q α (Table.extend none β (v x))

lemma drop_le (hc : Fintype.card K = p^b)
    (α β : Option (Fin m) → Bar p) (τ : Equiv.Perm (Option (Fin m)))
    (ht : τ none = none) (hi : Function.Injective α)
    (ha : invariant τ (p^b) α) (hb : ∀ j, β j ≠ 0)
    (σ : Equiv.Perm (Rows r d)) (v : K → Bar p) (hv : Function.Injective v)
    (hz : v 0 = 0) {H : ℕ} (hH : ExcludedBound (Fin m) (padicResidueLift p)
      σ (none : Option (Fin m)) H) :
    (dropSet (p^b) α β τ σ v).card ≤ H := by
  let U := dropSet (p^b) α β τ σ v
  have hq : (U.image v).card ≤ p^b := by
    rw [card_image_of_injective _ hv,← hc]
    exact card_le_univ _
  have he : ∀ z ∈ U.image v, z ≠ 0 := by
    intro z hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz'
    exact (hv.ne (mem_filter.mp hx).2.1).trans_eq hz
  rw [← card_image_of_injective U hv]
  apply hH b (NeZero.pos b) τ ht α β hi ha hb _ hq he
  intro z hz'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz'
  exact (mem_filter.mp hx).2.2

def threshold (p r d m : ℕ) [Fact p.Prime] (H : Equiv.Perm (Rows r d) → ℕ) :=
  ∀ σ, ExcludedBound (Fin m) (padicResidueLift p) σ (none : Option (Fin m)) (H σ)

lemma threshold_exists (p r d m : ℕ) [Fact p.Prime] (hm : 2 ≤ m)
    [Nonempty (Rows r d)] : ∃ H, threshold p r d m H := by
  have h (σ : Equiv.Perm (Rows r d)) := few_excluded (Fin m) (none : Option (Fin m))
    (by rw [Fintype.card_option,Fintype.card_fin]; omega) (by simp)
    (padicResidueLift p) σ
  exact ⟨fun σ => (h σ).choose,fun σ => (h σ).choose_spec⟩

lemma most (hc : Fintype.card K = p^b)
    (α β : Option (Fin m) → Bar p) (τ : Equiv.Perm (Option (Fin m)))
    (ht : τ none = none) (hi : Function.Injective α)
    (ha : invariant τ (p^b) α) (hb : ∀ j, β j ≠ 0)
    (v : K → Bar p) (hv : Function.Injective v) (hz : v 0 = 0)
    {H : Equiv.Perm (Rows r d) → ℕ} (hH : threshold p r d m H) :
    ∃ bad : Finset K, bad.card ≤ ∑ σ, H σ ∧ ∀ x : K, x ≠ 0 → x ∉ bad →
        regular r d τ (p^b) α (Table.extend none β (v x)) := by
  let bad (σ : Equiv.Perm (Rows r d)) := dropSet (p^b) α β τ σ v
  refine ⟨univ.biUnion bad,card_biUnion_le.trans (sum_le_sum fun σ _ =>
    drop_le hc α β τ ht hi ha hb σ v hv hz (hH σ)),?_⟩
  intro x hx h σ
  by_contra hn
  exact h (mem_biUnion.mpr ⟨σ,mem_univ _,mem_filter.mpr ⟨mem_univ _,hx,hn⟩⟩)

end GpFruit.Weak
end
end
end

/- Extra -/
section
-- Adapted from TgfqtShort/FinalEstimate by @lovelytoady 354e3d8172.

noncomputable section
namespace GammaProg.RH

section
open GammaDwork Finset Filter
open scoped Classical Topology BigOperators
section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial GammaBezoutAux

namespace ProductFiber

variable {K : Type} [Field K] {g a b : K[X]} {u v : K} {n : ℕ}

def extendG (g : K[X]) (u : K) := g * (X - C u)

def extendA (g a : K[X]) (u v : K) :=
  a + g * C ((v - a.eval u) / g.eval u)

theorem extendG_monic (hg : g.Monic) (u : K) : (extendG g u).Monic :=
  hg.mul (monic_X_sub_C u)

theorem extendG_degree (hg : g.Monic) (u : K) :
    (extendG g u).natDegree = g.natDegree + 1 := by
  rw [extendG,natDegree_mul hg.ne_zero (monic_X_sub_C _).ne_zero, natDegree_X_sub_C]

theorem linear_unit (hu : g.eval u ≠ 0) : IsCoprime g (X - C u) :=
  ((irreducible_X_sub_C u).coprime_iff_not_dvd.mpr fun h => hu (dvd_iff_isRoot.mp h)).symm

theorem extendG_square (hs : Squarefree g) (hu : g.eval u ≠ 0) :
    Squarefree (extendG g u) :=
  squarefree_mul_iff.mpr ⟨(linear_unit hu).isRelPrime,hs,(irreducible_X_sub_C u).squarefree⟩

theorem extendA_value (a : K[X]) (hu : g.eval u ≠ 0) (v : K) :
    (extendA g a u v).eval u = v := by
  rw [extendA,eval_add,eval_mul,eval_C,mul_div_cancel₀ _ hu]
  ring

theorem extendA_unit (ha : IsCoprime a g) (hu : g.eval u ≠ 0) (hv : v ≠ 0) :
    IsCoprime (extendA g a u v) (extendG g u) :=
  (ha.add_mul_left_left _).mul_right (linear_unit (g:=extendA g a u v) (by rwa [extendA_value _ hu]))

theorem extend_dvd (hu : g.eval u ≠ 0) (a f : K[X]) (v : K) :
    extendG g u ∣ f - extendA g a u v ↔ g ∣ f - a ∧ f.eval u = v := by
  have hg : g ∣ f - extendA g a u v ↔ g ∣ f - a := by
    rw [extendA, ← sub_sub, dvd_sub_left (dvd_mul_right _ _)]
  have hv : (X - C u) ∣ f - extendA g a u v ↔ f.eval u = v := by
    rw [dvd_iff_isRoot,IsRoot,eval_sub,sub_eq_zero,extendA_value _ hu]
  rw [← hg,← hv]
  exact ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
    fun h => (linear_unit hu).mul_dvd h.1 h.2⟩

variable [Fintype K]
theorem fresh (hg : g.Monic) (hq : g.natDegree < Fintype.card K) :
    ∃ u : K, g.eval u ≠ 0 :=
  not_forall.mp fun h => hg.ne_zero
    (eq_zero_of_natDegree_lt_card_of_eval_eq_zero g Function.injective_id h hq)

end ProductFiber

end
section

variable {p : ℕ} [Fact p.Prime]
variable {J R : Type}

open Polynomial GammaBezoutAux

namespace ProductFiber

variable {K : Type} [Field K] {g a b : K[X]} {u v : K} {n : ℕ}

section
variable [Fintype K]

omit [Fintype K] in
theorem sum_over_bad {U : Type} [Fintype U] {B : Finset U} {H : ℕ} (hB : B.card ≤ H)
    (F : U → ℝ) {A T : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hb : ∀ v ∈ B, |F v| ≤ A) (hg : ∀ v ∉ B, |F v| ≤ T) :
    |∑ v, F v| ≤ (H:ℝ)*A + (Fintype.card U:ℝ)*T := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_filter_add_sum_filter_not univ (fun v => v ∈ B)]
  refine add_le_add ?_ ?_
  · have he : univ.filter (fun v => v ∈ B) = B := by ext; simp
    rw [he]
    refine (Finset.sum_le_card_nsmul _ _ _ hb).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB) hA
  · refine (Finset.sum_le_card_nsmul _ _ T (fun v hv => hg v (mem_filter.mp hv).2)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ _) hT

theorem scale_split {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) {B : Finset K} {H : ℕ}
    (hB : B.card ≤ H) (F : K → ℝ) {d : ℕ}
    (hb : ∀ v ∈ B, |F v| ≤ (A+1)*Real.sqrt (Fintype.card K)^(d+1))
    (hg : ∀ v ∉ B, |F v| ≤ C*Real.sqrt (Fintype.card K)^d) :
    |∑ v, F v| ≤ ((H:ℝ)*(A+1)+C)*Real.sqrt (Fintype.card K)^(d+2) := by
  let q : ℝ := Fintype.card K
  have hq : 1 ≤ q := by unfold q; exact_mod_cast Fintype.card_pos (α:=K)
  have hw : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr hq
  refine (sum_over_bad hB F (by positivity) (by positivity) hb hg).trans ?_
  rw [add_mul _ C, mul_assoc (H:ℝ)]
  refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hw (by omega)) (by positivity)) (by positivity)) ?_
  rw [pow_add,Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card K : ℝ))]
  exact le_of_eq (by ring)

end

end ProductFiber

end

end

section
open Finset
open scoped Classical BigOperators
open GammaDwork Filter Module HilbertStep
open scoped Topology

namespace Toric
section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Count
open Table Descent Polynomial GammaBezoutAux ProductFiber

variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E]
variable {n m d : ℕ} {g a b : K[X]}
variable [Algebra K (Bar p)]
def valAt (n : ℕ) (a : K[X]) (z : Bar p) := (-1:Bar p)^n * aeval z a

variable (hc : Fintype.card K = p^d)

include hc in
theorem eval_turn (z : Bar p) (a : K[X]) :
    aeval (z ^ (p^d)) a = (aeval z a)^(p^d) := by
  let f : Bar p →ₐ[K] Bar p := {
    toRingHom := iterateFrobenius (Bar p) p d
    commutes' u := by
      change (algebraMap K (Bar p) u)^(p^d) = algebraMap K (Bar p) u
      rw [← map_pow,← hc,FiniteField.pow_card] }
  exact aeval_algHom_apply f _ _

include hc in
theorem values_turn {α : J → Bar p} {τ : Equiv.Perm J} (ha : invariant τ (p^d) α)
    (n : ℕ) (a : K[X]) : invariant τ (p^d) (valAt n a ∘ α) := by
  intro j
  simp only [Function.comp_apply,ha j,valAt,eval_turn hc,mul_pow]
  have he : (-1:Bar p)^(p^d) = -1 := (map_neg (iterateFrobenius (Bar p) p d) 1).trans
    (congrArg Neg.neg (map_one (iterateFrobenius (Bar p) p d)))
  rw [← pow_mul,Nat.mul_comm,pow_mul,he]

include hc in
theorem roots_turn [Fintype J] {α : J → Bar p} (ha : ∀ j, α j ∈ splitRoots (Bar p) g)
    (he : ∀ z ∈ splitRoots (Bar p) g, ∃ j, α j = z)
    (hi : Function.Injective α) :
    ∃ τ : Equiv.Perm J, invariant τ (p^d) α := by
  have ht (j) : α j ^ (p^d) ∈ splitRoots (Bar p) g := by
    obtain ⟨h₁,h₂⟩ := splitRoots_mem.mp (ha j)
    rw [splitRoots_mem,eval_turn hc,h₂,zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    exact ⟨h₁,rfl⟩
  choose f hf using fun j => he _ (ht j)
  have hf' : Function.Injective f := by
    intro i j e
    apply hi
    apply (iterateFrobenius (Bar p) p d).injective
    change α i ^ (p^d) = α j ^ (p^d)
    rw [← hf,← hf,e]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf'),hf⟩

omit [Fintype K] in
theorem val_ne (n : ℕ) (ha : IsCoprime a g) {z : Bar p} (hz : z ∈ splitRoots (Bar p) g) :
    valAt n a z ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (eval_ne_of_unit (mk_unit_iff.mpr ha) hz)
end Count

end

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Count
open Table Descent Polynomial GammaBezoutAux ProductFiber

variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E]
variable {n m d : ℕ} {g a b : K[X]}
variable [Algebra K (Bar p)] {u : K} (hu : g.eval u ≠ 0)

omit [Fintype K] in
theorem mem_extend (hg : g.Monic) (z : Bar p) :
    z ∈ splitRoots (Bar p) (extendG g u) ↔
      z ∈ splitRoots (Bar p) g ∨ z = algebraMap K (Bar p) u := by
  have he : extendG g u ≠ 0 := (extendG_monic hg u).ne_zero
  rw [splitRoots_mem,splitRoots_mem,and_iff_right he,and_iff_right hg.ne_zero]
  simp [extendG,mul_eq_zero,sub_eq_zero]

include hu in
theorem labels (hg : g.Monic) (hs : Squarefree g) (hm : g.natDegree = m) :
    ∃ α : Option (Fin m) → Bar p, Function.Injective α ∧ α none = algebraMap K (Bar p) u ∧
      (∀ j, α j ∈ splitRoots (Bar p) (extendG g u)) ∧
      (∀ z ∈ splitRoots (Bar p) (extendG g u), ∃ j, α j = z) := by
  have he : Fintype.card (Fin m) = Fintype.card ↥(splitRoots (Bar p) g) := by
    rw [Fintype.card_fin,Fintype.card_coe,splitRoots_card hs (IsAlgClosed.splits _),hm]
  let e := Fintype.equivOfCardEq he
  let v := algebraMap K (Bar p) u
  have hv : v ∉ splitRoots (Bar p) g := by
    intro h
    have hh := (splitRoots_mem.mp h).2
    rw [show v = algebraMap K (Bar p) u from rfl,aeval_algebraMap_apply_eq_algebraMap_eval] at hh
    exact hu ((map_eq_zero _).mp hh)
  let α : Option (Fin m) → Bar p := fun i => i.elim v (fun j => (e j).val)
  refine ⟨α,?_,rfl,?_,?_⟩
  · rintro (_|i) (_|j) h
    · rfl
    · exact (hv ((show v = (e j).val from h).symm ▸ (e j).property)).elim
    · exact (hv ((show (e i).val = v from h) ▸ (e i).property)).elim
    exact congrArg some (e.injective (Subtype.ext h))
  · rintro (_|i)
    · exact (mem_extend (u:=u) hg _).mpr (Or.inr rfl)
    exact (mem_extend (u:=u) hg _).mpr (Or.inl (e i).property)
  intro z hz
  rcases (mem_extend (u:=u) hg _).mp hz with hz|rfl
  · obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
    exact ⟨some i,congrArg Subtype.val hi⟩
  exact ⟨none,rfl⟩
end Count

end

/- Adjoin one new evaluation point to the roots of the modulus. -/

section

variable {p : ℕ} [Fact p.Prime] {I J M : Type}

namespace Count
open Table Descent Polynomial GammaBezoutAux ProductFiber

variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E]
variable {n m d : ℕ} {g a b : K[X]}
variable [Algebra K (Bar p)] {u : K} (hu : g.eval u ≠ 0)
variable {α : Option (Fin m) → Bar p} (hi : Function.Injective α)
    (h0 : α none = algebraMap K (Bar p) u)
    (ha : ∀ j, α j ∈ splitRoots (Bar p) (extendG g u))

include h0 hi in
theorem fixes_extra {τ : Equiv.Perm (Option (Fin m))} (hc : Fintype.card K = p^d)
    (ht : invariant τ (p^d) α) : τ none = none := by
  apply hi
  rw [ht,h0,← map_pow,← hc,FiniteField.pow_card]

def newValue (p n : ℕ) [Fact p.Prime] [Algebra K (Bar p)] (x : K) :=
  (-1:Bar p)^n * algebraMap K (Bar p) x

omit [Fintype K] in
theorem newValue_inj (p n : ℕ) [Fact p.Prime] [Algebra K (Bar p)] :
    Function.Injective (newValue (K:=K) p n) := by
  intro x y he
  exact (algebraMap K (Bar p)).injective
    (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) he)

omit [Fintype K] in
include hu h0 hi ha in
theorem changed (hg : g.Monic) (n : ℕ) (a : K[X]) (v : K) :
    valAt n (extendA g a u v) ∘ α = Table.extend none (valAt n (extendA g a u 1) ∘ α)
      (newValue p n v) := by
  funext j
  by_cases hj : j = none
  · subst j
    simp only [Function.comp_apply,valAt,h0,aeval_algebraMap_apply_eq_algebraMap_eval,
      extendA_value _ hu,Table.extend,ite_true,newValue]
  have hn : α j ≠ algebraMap K (Bar p) u := by rw [← h0];exact hi.ne hj
  have hz := (splitRoots_mem.mp (((mem_extend (u:=u) hg _).mp (ha j)).resolve_right hn)).2
  simp only [Function.comp_apply,Table.extend,ite_eq_right hj,valAt,extendA,
    map_add,map_mul,hz,zero_mul,add_zero]
end Count

end

end Toric
end
end GammaProg.RH
end
end

/- GPGood -/
section
-- Adapted from DswStepPerturbedSawinSum/Witt by @xiao-qiu-qiu 10423e4295.

/- GoodValues -/
section
open Finset GammaDwork Polynomial GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GpFruit.Weak
open Descent ProductFiber GammaBezoutAux

variable {K : Type} [Field K] [Fintype K]
variable {p b r m d : ℕ} [Fact p.Prime]

def GoodAt (K : Type) [Field K] [Fintype K] [DecidableEq K] (r m d H : ℕ) (A : ℝ) : Prop :=
  ∀ g ∈ mon m, Squarefree g → ∀ a : K[X], IsCoprime a g →
    ∀ t : K, g.eval t ≠ 0 → ∃ bad : Finset K, bad.card ≤ H ∧
      ∀ z : K, z ≠ 0 → z ∉ bad →
        |GammaProg.prog r d (extendG g t) (extendA g a t z)| ≤
        A * Real.sqrt (Fintype.card K)^(r-m-1)

lemma slice [DecidableEq K] [Algebra K (Bar p)] [NeZero b] (ho : 9 ≤ Fintype.card K)
    (he : Fintype.card K = p^b) (hK : 2*(m+1) ≤ Fintype.card K)
    (hm : 2 ≤ m) (hmr : m < r) (hd : d < m)
    (o : Rows r d) {H : Equiv.Perm (Rows r d) → ℕ} (hH : threshold p r d m H) :
    GoodAt K r m d (∑ σ, H σ) (amplitude m o) := by
  intro g hg hs a ha t hu
  obtain ⟨hmon,hdeg⟩ := mem_mon_iff.mp hg
  obtain ⟨α,hi,h₀,hα,hroots⟩ := Count.labels (p:=p) hu hmon hs hdeg
  obtain ⟨τ,ht⟩ := Count.roots_turn he hα hroots hi
  let β := Count.valAt r (extendA g a t 1) ∘ α
  have hb (j) : β j ≠ 0 := Count.val_ne r (extendA_unit ha hu one_ne_zero) (hα j)
  obtain ⟨bad,hbad,hreg⟩ := most he α β τ (Count.fixes_extra hi h₀ he ht)
    hi ht hb (Count.newValue p r) (Count.newValue_inj (K:=K) p r)
    (by simp [Count.newValue]) hH
  refine ⟨bad,hbad,?_⟩
  intro z hz hz'
  have hv := hreg z hz hz'
  unfold β at hv
  rw [← Count.changed hu hi h₀ hα hmon r a z] at hv
  have hlabel (x : Bar p) :
      x ∈ ((extendG g t).map (algebraMap K (Bar p))).roots ↔ ∃ j, α j = x := by
    rw [← Multiset.mem_toFinset]
    exact ⟨hroots x,by rintro ⟨j,rfl⟩; exact hα j⟩
  refine generic_bound (algebraMap K (Bar p)) hm hmr hd ho he hK
    (extendG_monic hmon t) ((extendG_degree hmon t).trans (congrArg (· + 1) hdeg)) (extendG_square hs hu)
    (extendA g a t z) α (Count.valAt r (extendA g a t z) ∘ α) hlabel ?_
    τ hi ht (Count.values_turn he ht r _) (fun j => Count.val_ne r
      (extendA_unit ha hu hz) (hα j)) o hv
  intro j
  rw [Function.comp_apply,Count.valAt,aeval_def,eval_map]

def plenty (K : Type) [Fintype K] (r : ℕ) : Prop :=
  9 ≤ Fintype.card K ∧ 2*(r+1) ≤ Fintype.card K

theorem good (p : ℕ) [Fact p.Prime] (hm : 2 ≤ m) (hmr : m < r) (hd : d < m) :
    ∃ (H : ℕ) (A : ℝ), 0 ≤ A ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K p], plenty K r →
        GoodAt K r m d H A := by
  have hr : 0 < Fintype.card (Rows r d) := by rw [card_rows (by omega)]; omega
  let _ : Nonempty (Rows r d) := Fintype.card_pos_iff.mp hr
  let o : Rows r d := Classical.arbitrary _
  obtain ⟨H,hH⟩ := threshold_exists p r d m hm
  refine ⟨∑ σ, H σ,amplitude m o,amplitude_pos _ _,?_⟩
  intro K _ _ _ _ hK
  obtain ⟨e,_,he⟩ := FiniteField.card K p
  let _ : NeZero (e:ℕ) := ⟨e.pos.ne'⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra _ _
  let _ : Algebra K (Bar p) := (IsAlgClosed.lift (R:=ZMod p) : K →ₐ[ZMod p] Bar p).toRingHom.toAlgebra
  exact slice hK.1 he (le_trans (Nat.mul_le_mul_left _ (by omega : m+1 ≤ r+1)) hK.2)
    hm hmr hd o hH
end Weak
end GpFruit
end
end
end
