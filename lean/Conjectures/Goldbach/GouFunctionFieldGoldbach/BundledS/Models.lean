import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Assembly
import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPSparse

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GPGood
section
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

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.WeakField
section
/- Excise -/
section
open Polynomial Finset Equiv
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {K : Type} [Field K] [Fintype K] {p b n i k : ℕ} [Fact p.Prime]
variable {I J : Type} [Fintype I] [Fintype J]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

variable [NeZero b] {d : ℕ}

def point (u a g Y : K[X]) := if g ∣ u*Y-a then (1 : ℤ) else 0

def twinned (r : K) (Q : ℤ) (k d : ℕ) (W : K[X] → ℤ) :=
  tally f hq true k (fun B => tally f hq false d (fun D => W (B*D)) (mark (f r) Q))
    (mark (f r) Q)

def small (k d : ℕ) (W : K[X] → ℤ) :=
  signed k (fun B => ∑ D : M K d, W (B*D.val))

lemma signed_scale {L : Type} (s : Finset L) (x : L → ℤ) (W : L → K[X] → ℤ) (l : ℤ) :
    signed k (fun B => l * ∑ j ∈ s, x j * W j B) =
    l * ∑ j ∈ s, x j * signed k (W j) := by
  simp only [signed,mul_sum]
  rw [sum_comm (s:=s)]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pair_shift (r : K) (Q : ℤ) (k d : ℕ) (W : K[X] → ℤ) :
    twinned f hq r Q k d W =
      fac k * fac d * ∑ i ∈ range (k+1), Q^i * ∑ j ∈ range (d+1), Q^j * coeff false j *
        small (k-i) (d-j) (fun Y => W ((X-C r)^(i+j)*Y)) := by
  rw [twinned,tally_mark, mul_assoc]
  simp only [group, Bool.false_eq_true, ite_true, coeff, mul_one, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hi (B : K[X]) := tally_mark f hq false r Q d (fun D => W (((X-C r)^i * B) * D))
  simp_rw [hi]
  rw [signed_scale]
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have he (B D : K[X]) :
      (X-C r)^i*B*((X-C r)^j*D) = (X-C r)^(i+j)*(B*D) := by rw [pow_add]; ring
  simp only [he,group,small,coeff, Bool.false_eq_true,ite_false]
  ring

omit [Fintype K] in
lemma powers_unit {P g R : K[X]} (h : g ∣ P*R-1) (i : ℕ) : g ∣ P^i * R^i - 1 := by
  rw [← mul_pow]
  exact dvd_trans h (by simpa using sub_dvd_pow_sub_pow (P*R) (1 : K[X]) i)

omit [Fintype K] in
lemma dvd_move {P g R : K[X]} (h : g ∣ P*R-1) (Y a : K[X]) :
    g ∣ P*Y-a ↔ g ∣ Y-R*a := by
  constructor
  · intro hd
    convert dvd_sub (dvd_mul_of_dvd_right hd R) (dvd_mul_of_dvd_left h Y) using 1
    ring
  · intro hd
    convert dvd_add (dvd_mul_of_dvd_right hd P) (dvd_mul_of_dvd_left h a) using 1
    ring

lemma small_shift {P g R : K[X]} (h : g ∣ P*R-1) (a : K[X]) (i : ℕ) :
    small k d (fun Y => point 1 a g (P^i*Y)) =
    signedClass (k+d) d g (R^i*a) := by
  simp only [small,point,one_mul,dvd_move (powers_unit h i),signedClass,Nat.add_sub_cancel]

theorem shift (r : K) (Q : ℤ) (k d : ℕ) {g R : K[X]} (h : g ∣ (X-C r)*R-1) (a : K[X]) :
    twinned f hq r Q k d (point 1 a g) =
      fac k * fac d * ∑ i ∈ range (k+1), Q^i * ∑ j ∈ range (d+1), Q^j * coeff false j *
        signedClass (k-i+(d-j)) (d-j) g (R^(i+j)*a) := by
  rw [pair_shift]
  simp_rw [small_shift h]
end Word
end GammaProg
end
end

/- Cycles -/
section
open Polynomial Finset Equiv
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {K : Type} [Field K] [Fintype K] {p b n i k : ℕ} [Fact p.Prime]
variable {I J : Type} [Fintype I] [Fintype J]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

lemma cut_sign [DecidableEq I] (θ : Perm I) (P : I → Prop) [DecidablePred P]
    (h : ∀ i, P (θ i) ↔ P i) :
    twist θ = twist (θ.subtypePerm h) * twist (θ.subtypePerm (p:=fun i => ¬P i) (fun i => not_congr (h i))) := by
  have hc := Fintype.card_congr (Equiv.sumCompl P)
  rw [Fintype.card_sum] at hc
  have hv : (θ.subtypePerm h).subtypeCongr (θ.subtypePerm (p:=fun i => ¬P i) (fun i => not_congr (h i))) = θ := by
    ext i
    by_cases hp : P i
    · rw [Perm.subtypeCongr.left_apply _ _ hp]; rfl
    · rw [Perm.subtypeCongr.right_apply _ _ hp]; rfl
  have hs := congrArg Perm.sign hv
  rw [Perm.sign_subtypeCongr] at hs
  rw [twist,← hc,← hs,Units.val_mul,pow_add,twist,twist]
  ring

omit [Fintype I] in
lemma cut_reaches (σ : Perm I) {P : I → Prop} [DecidablePred P]
    (h : ∀ i, P (σ i) ↔ P i) (x y : {i // P i})
    (a : ∃ k : ℕ, (σ^k) x.val = y.val) :
    ∃ k : ℕ, ((σ.subtypePerm h)^k) x = y := by
  obtain ⟨k,hk⟩ := a
  refine ⟨k,Subtype.ext ?_⟩
  rw [Perm.subtypePerm_pow]
  exact hk

omit [Fintype J] in
theorem count_sign [DecidableEq I] (T : Finset J) (σ : Perm I) (c : I → J)
    (hc : ∀ j, j ∈ T ↔ ∃ x, c x = j) (hi : ∀ i, c (σ i) = c i)
    (hr : ∀ x y, c x = c y → ∃ k : ℕ, (σ^k) x = y) :
    twist σ = (-1 : ℤ)^T.card := by
  induction T using Finset.induction_on generalizing I with
  | empty =>
    have : IsEmpty I := ⟨fun i => notMem_empty (c i) ((hc _).mpr ⟨i,rfl⟩)⟩
    simp [twist,show σ = 1 from Subsingleton.elim _ _]
  | @insert j T hj ih =>
    let P := fun i => c i = j
    have h (i) : P (σ i) ↔ P i := by simp [P,hi]
    have hn (i) : ¬P (σ i) ↔ ¬P i := not_congr (h i)
    have hne : Nonempty {i // P i} := by
      obtain ⟨i,hi'⟩ := (hc j).mp (mem_insert_self _ _)
      exact ⟨⟨i,hi'⟩⟩
    have ht : twist (σ.subtypePerm h) = -1 := by
      apply twist_cycle
      intro x y
      obtain ⟨k,hk⟩ := cut_reaches σ h x y (hr _ _ (x.property.trans y.property.symm))
      exact ⟨(k:ℤ), by simpa using hk⟩
    rw [cut_sign σ P h, ht, card_insert_of_notMem hj, pow_succ']
    exact congrArg ((-1:ℤ) * ·) (ih (σ.subtypePerm (p:=fun i => ¬P i) hn) (fun i => c i.val)
      (fun j' => by
        constructor
        · intro hj'
          obtain ⟨i,hci⟩ := (hc j').mp (mem_insert_of_mem hj')
          exact ⟨⟨i,fun hp => hj (((hci.symm.trans hp) ▸ hj' : j ∈ T))⟩,hci⟩
        · rintro ⟨i,rfl⟩
          exact (mem_insert.mp ((hc _).mpr ⟨i.val,rfl⟩)).resolve_left i.property)
      (fun i => hi _) (fun x y e => cut_reaches σ hn x y (hr _ _ e)))
end Word
end GammaProg
end
end

/- Stable -/
section
open Polynomial Finset Equiv
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {K : Type} [Field K] [Fintype K] {p b n i k : ℕ} [Fact p.Prime]
variable {I J : Type} [Fintype I] [Fintype J]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

def stable (θ : Perm I) (S : Finset I) := ∀ a, θ a ∈ S ↔ a ∈ S

def fst (S : Part n i) : Fin i ≃ {x // x ∈ S.val} :=
  (Fintype.equivFinOfCardEq (show Fintype.card {x // x ∈ S.val} = i by simp [S.property])).symm

def snd (S : Part n i) : Fin (n-i) ≃ {x // x ∉ S.val} :=
  (Fintype.equivFinOfCardEq (show Fintype.card {x // x ∉ S.val} = n-i by
    rw [Fintype.card_subtype_compl,Fintype.card_fin, Fintype.card_congr (fst S).symm,
      Fintype.card_fin])).symm

lemma scatter_left (S : Part n i) (σ : Perm (Fin i)) (τ : Perm (Fin (n-i))) (a : Fin i) :
    scatter (arrange S) σ τ (fst S a).val = (fst S (σ a)).val := by
  change scatter (arrange S) σ τ (arrange S (.inl a)) = _
  rw [scatter,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

lemma scatter_right (S : Part n i) (σ : Perm (Fin i)) (τ : Perm (Fin (n-i))) (a : Fin (n-i)) :
    scatter (arrange S) σ τ (snd S a).val = (snd S (τ a)).val := by
  change scatter (arrange S) σ τ (arrange S (.inr a)) = _
  rw [scatter,Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

lemma stable_scatter (S : Part n i) (σ : Perm (Fin i)) (τ : Perm (Fin (n-i))) :
    stable (scatter (arrange S) σ τ) S.val := by
  intro a
  obtain ⟨a,rfl⟩ := (arrange S).surjective a
  cases a with
  | inl a => exact iff_of_true ((scatter_left S σ τ a).symm ▸ (fst S (σ a)).property) (fst S a).property
  | inr a => exact iff_of_false ((scatter_right S σ τ a).symm ▸ (snd S (τ a)).property) (snd S a).property

lemma recover {θ : Perm (Fin n)} (S : Part n i) (h : stable θ S.val) :
    ∃ (σ : Perm (Fin i)) (τ : Perm (Fin (n-i))),
      scatter (arrange S) σ τ = θ ∧
      twist σ = twist (θ.subtypePerm (p:=fun x => x ∈ S.val) h) := by
  let α := θ.subtypePerm (p:=fun x => x ∈ S.val) h
  let β := θ.subtypePerm (p:=fun x => x ∉ S.val) (fun x => not_congr (h x))
  refine ⟨(fst S).symm.permCongr α,(snd S).symm.permCongr β,?_,?_⟩
  · apply Equiv.ext
    intro a
    obtain ⟨a,rfl⟩ := (arrange S).surjective a
    cases a with
    | inl a =>
      change scatter _ _ _ (fst S a).val = θ (fst S a).val
      rw [scatter_left, Equiv.permCongr_apply,Equiv.symm_symm,Equiv.apply_symm_apply]
      rfl
    | inr a =>
      change scatter _ _ _ (snd S a).val = θ (snd S a).val
      rw [scatter_right, Equiv.permCongr_apply,Equiv.symm_symm,Equiv.apply_symm_apply]
      rfl
  · rw [twist,twist,Fintype.card_congr (fst S),Perm.sign_permCongr]

lemma scatter_uniq (S : Part n i) {σ σ' : Perm (Fin i)} {τ τ' : Perm (Fin (n-i))}
    (h : scatter (arrange S) σ τ = scatter (arrange S) σ' τ') : σ = σ' ∧ τ = τ' := by
  constructor
  · apply Equiv.ext
    intro a
    apply (fst S).injective
    exact Subtype.ext (by rw [← scatter_left S σ τ,h,scatter_left])
  · apply Equiv.ext
    intro a
    apply (snd S).injective
    exact Subtype.ext (by rw [← scatter_right S σ τ,h,scatter_right])

def block (θ : Perm I) [DecidableEq I] (S : Finset I) : ℤ :=
  if h : stable θ S then twist (θ.subtypePerm (p:=fun x => x ∈ S) h) else 0

lemma pickup (z : Bar p) (x : Fin n → Bar p) (S : Part n i) :
    pick (arrange S) z x ↔ ∀ a ∈ S.val, x a = z := by
  constructor
  · intro h a ha
    obtain ⟨b,hb⟩ := (fst S).surjective ⟨a,ha⟩
    rw [← (show (fst S b).val = a from congrArg Subtype.val hb)]
    exact h b
  · exact fun h b => h _ (fst S b).property

lemma weight_part (z : Bar p) (x : Fin n → Bar p) (θ : Perm (Fin n)) (S : Part n i) :
    (∑ σ : Perm (Fin i), ∑ τ : Perm (Fin (n-i)), wt (arrange S) σ τ z θ x) =
      if ∀ a ∈ S.val, x a = z then block θ S.val else 0 := by
  by_cases h : stable θ S.val
  · obtain ⟨σ,τ,he,ht⟩ := recover S h
    rw [sum_eq_single σ]
    · rw [sum_eq_single τ]
      · simp only [wt,he,ite_true,pickup,block,dite_eq_left h,ht]
      · intro t _ hne
        have hh : scatter (arrange S) σ t ≠ θ :=
          fun hh => hne (scatter_uniq S (hh.trans he.symm)).2
        exact ite_eq_right hh
      · simp
    · intro s _ hne
      exact sum_eq_zero fun t _ => ite_eq_right fun hh =>
        hne (scatter_uniq S (hh.trans he.symm)).1
    · simp
  · simp only [block,dite_eq_right h,ite_self]
    exact sum_eq_zero fun σ _ => sum_eq_zero fun τ _ =>
      ite_eq_right fun (he : scatter (arrange S) σ τ = θ) => h (he ▸ stable_scatter S σ τ)

lemma marked (z : Bar p) (Q : ℤ) (θ : Perm (Fin n)) (x : Fin n → Bar p) :
    mark z Q θ x =
      ∑ S : Finset (Fin n), Q^S.card * if ∀ a ∈ S, x a = z then block θ S else 0 := by
  have hm (S : Finset (Fin n)) (_ : S ∈ univ) : S.card ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ))
  rw [← sum_fiberwise_of_maps_to (g:=Finset.card) hm,mark]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_subtype _ (show ∀ S : Finset (Fin n), S ∈ univ.filter (fun s => s.card = i)
    ↔ S.card = i by simp),mul_sum]
  exact sum_congr rfl fun S _ => by rw [weight_part,S.property]
end Word
end GammaProg
end
end

/- Orbits -/
section
open Polynomial Finset Equiv
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {K : Type} [Field K] [Fintype K] {p b n i k : ℕ} [Fact p.Prime]
variable {I J : Type} [Fintype I] [Fintype J]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

variable (θ : Perm I) (c : I → J)

structure Partition : Prop where
  surj : Function.Surjective c
  step : ∀ i, c (θ i) = c i
  reach : ∀ x y, c x = c y → ∃ k : ℕ, (θ^k) x = y

def pull (T : Finset J) := univ.filter (fun i => c i ∈ T)

omit [Fintype J] in
lemma in_pull (T : Finset J) (x : I) : x ∈ pull c T ↔ c x ∈ T := by simp [pull]

lemma pull_card (T : Finset J) : (pull c T).card = ∑ j ∈ T, Fintype.card {i // c i = j} := by
  have hh := Fintype.sum_fiberwise c (fun x => if c x ∈ T then 1 else (0:ℕ))
  have he (j : J) (x : {i // c i = j}) : c x.val = j := x.property
  simp_rw [he] at hh
  simpa [pull, mul_ite, ← sum_filter] using hh.symm

variable {θ c}
variable (h : Partition θ c)
include h

omit [Fintype J] in
lemma pull_stable (T : Finset J) : stable θ (pull c T) := by
  intro x
  rw [in_pull,in_pull,h.step]

omit [Fintype J] in
lemma pull_inv (S : Finset I) (hs : stable θ S) : pull c (S.image c) = S := by
  ext x
  rw [in_pull,mem_image]
  constructor
  · rintro ⟨y,hy,he⟩
    obtain ⟨k,rfl⟩ := h.reach y x he
    clear he
    induction k with
    | zero => exact hy
    | succ k ih => rw [pow_succ',Perm.mul_apply]; exact (hs _).mpr ih
  · exact fun hx => ⟨x,hx,rfl⟩

omit [Fintype J] in
lemma pull_image (T : Finset J) : (pull c T).image c = T := by
  ext j
  simp only [mem_image,in_pull]
  exact ⟨by rintro ⟨x,hx,rfl⟩; exact hx,fun hj => by
    obtain ⟨i,rfl⟩ := h.surj j
    exact ⟨i,hj,rfl⟩⟩

omit [Fintype J] in
lemma pull_sign [DecidableEq I] (T : Finset J) :
    block θ (pull c T) = (-1:ℤ)^T.card := by
  rw [block,dite_eq_left (pull_stable h T)]
  apply count_sign T _ (fun i => c i.val)
  · intro j
    constructor
    · intro hj
      obtain ⟨x,rfl⟩ := h.surj j
      exact ⟨⟨x,(in_pull c T x).mpr hj⟩,rfl⟩
    · rintro ⟨i,rfl⟩; exact (in_pull c T i.val).mp i.property
  · exact fun _ => h.step _
  · intro x y he
    apply cut_reaches
    exact h.reach _ _ he

lemma sum_pull {R : Type} [AddCommMonoid R] (w : Finset I → R)
    (hw : ∀ S, ¬stable θ S → w S = 0) :
    ∑ S, w S = ∑ T : Finset J, w (pull c T) := by
  rw [← sum_subset (subset_univ (univ.filter (stable θ))) (fun S _ hn =>
    hw S fun hs => hn (mem_filter.mpr ⟨mem_univ _,hs⟩))]
  symm
  apply sum_bij (fun T _ => pull c T)
  · exact fun T _ => mem_filter.mpr ⟨mem_univ _,pull_stable h T⟩
  · intro T _ U _ he
    rw [← pull_image h T,he,pull_image h]
  · intro S hs
    exact ⟨S.image c,mem_univ _,pull_inv h S (mem_filter.mp hs).2⟩
  · exact fun _ _ => rfl

omit h in
def localTerm (c : I → J) (z : Bar p) (Q : ℤ) (x : I → Bar p) (j : J) :=
  if ∀ i, c i = j → x i = z then -(Q^Fintype.card {i // c i = j}) else 0

lemma prod_block [DecidableEq I] (z : Bar p) (Q : ℤ) (x : I → Bar p) (T : Finset J) :
    (∏ j ∈ T, localTerm c z Q x j) =
      Q^(pull c T).card * if ∀ a ∈ pull c T, x a = z then block θ (pull c T) else 0 := by
  by_cases hh : ∀ a ∈ pull c T, x a = z
  · rw [ite_eq_left hh,pull_sign h,pull_card,← prod_pow_eq_pow_sum]
    have he (j : J) (hj : j ∈ T) :
        localTerm c z Q x j = -(Q^Fintype.card {i // c i = j}) := by
      apply ite_eq_left
      intro i hi
      exact hh i ((in_pull c T _).mpr (hi.symm ▸ hj))
    rw [prod_congr rfl he,prod_neg,mul_comm]
  · rw [ite_eq_right hh,mul_zero]
    push Not at hh
    obtain ⟨i,hi,hx⟩ := hh
    exact prod_eq_zero ((in_pull c _ _).mp hi) (ite_eq_right fun he => hx (he i rfl))

omit h in
theorem mark_prod {θ : Perm (Fin n)} {c : Fin n → J} (h : Partition θ c)
    (z : Bar p) (Q : ℤ) (x : Fin n → Bar p) :
    mark z Q θ x = ∏ j, (localTerm c z Q x j + 1) := by
  rw [marked,prod_add_one,show (univ : Finset J).powerset = univ by ext; simp,
    sum_pull h]
  · refine sum_congr rfl fun T _ => ?_
    rw [prod_block h]
    congr 2
  · intro S hs
    simp [block,hs]

omit h in
abbrev Class (θ : Perm I) := Quotient (Equiv.Perm.SameCycle.setoid θ)

omit h in
def orbit (θ : Perm I) (i : I) : Class θ := Quotient.mk _ i

omit h [Fintype J] in
theorem orbit_partition (σ : Perm I) : Partition σ (orbit σ) where
  surj := Quotient.exists_rep
  step i := Quotient.sound ((Perm.SameCycle.refl σ i).apply_left)
  reach _ _ he := Perm.SameCycle.exists_nat_pow_eq (Quotient.exact he)

omit h [Fintype J] in
theorem mark_orbits (θ : Perm (Fin n)) (z : Bar p) (Q : ℤ) (x : Fin n → Bar p) :
    mark z Q θ x = ∏ j, (localTerm (orbit θ) z Q x j + 1) :=
  mark_prod (orbit_partition θ) z Q x
end Word
end GammaProg
end
end

/- Avoid -/
section
open Polynomial Finset Equiv
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {K : Type} [Field K] [Fintype K] {p b n i k : ℕ} [Fact p.Prime]
variable {I J : Type} [Fintype I] [Fintype J]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

variable {d : ℕ} {θ : Perm (Fin n)}

include hq in
lemma orbit_constant (r : K) (u : Descent.V θ p b) (a : Fin n) (ha : u.val a = f r) (j : Fin n)
    (hj : orbit θ j = orbit θ a) : u.val j = f r := by
  obtain ⟨t,ht⟩ := (orbit_partition θ).reach a j hj.symm
  rw [← ht]
  clear ht hj
  induction t with
  | zero => simpa
  | succ t ih =>
    rw [pow_succ',Perm.mul_apply,Descent.move,ih,← hq,← map_pow,FiniteField.pow_card]

include hq in
lemma avoid (r : K) (u : Descent.V θ p b) :
    mark (f r) 1 θ u.val = if ∀ j, u.val j ≠ f r then 1 else 0 := by
  rw [mark_orbits]
  split
  · rename_i he
    refine prod_eq_one fun j _ => ?_
    obtain ⟨i,rfl⟩ := (orbit_partition θ).surj j
    simp only [localTerm,ite_eq_right (show ¬∀ a, orbit θ a = orbit θ i → u.val a = f r
      from fun h => he i (h i rfl)), zero_add]
  · rename_i he
    push Not at he
    obtain ⟨a,ha⟩ := he
    refine prod_eq_zero (mem_univ (orbit θ a)) ?_
    rw [localTerm,ite_eq_left (orbit_constant f hq r u a ha),one_pow,neg_add_cancel]

lemma avoid_poly (r : K) (u : Descent.V θ p b) :
    mark (f r) 1 θ u.val = if (polyOf f hq u).val.eval r ≠ 0 then 1 else 0 := by
  rw [avoid f hq]
  have he : (polyOf f hq u).val.eval r ≠ 0 ↔ ∀ j, u.val j ≠ f r := by
    rw [← map_ne_zero_iff f f.injective, ← eval_map_apply,polyOf_map,rootPoly,eval_prod,
      prod_ne_zero_iff]
    simp only [eval_sub,eval_X,eval_C,mem_univ,forall_true_left,sub_ne_zero]
    exact forall_congr' fun _ => ne_comm
  simp only [he]

variable [NeZero b]

def restrict (r : K) (n d : ℕ) (W : K[X] → ℤ) :=
  small (n-d) d (fun Y => if Y.eval r ≠ 0 then W Y else 0)

theorem at_one (r : K) (n d : ℕ) (W : K[X] → ℤ) :
    twinned f hq r 1 (n-d) d W = fac (n-d) * fac d * restrict r n d W := by
  have he := pair_average f hq d (n-d)
    (fun B D => if (B*D).eval r ≠ 0 then W (B*D) else 0)
  rw [mul_comm (fac (n-d)),restrict,small,fac,fac,← he]
  simp only [twinned,tally,mul_sum,tag,ite_true,Bool.false_eq_true,ite_false,one_mul]
  rw [sum_comm (s:=(univ : Finset (Perm (Fin d))))]
  refine sum_congr rfl fun τ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [avoid_poly f hq r v,avoid_poly f hq r u,eval_mul]
  simp only [mul_ne_zero_iff,ite_and,mul_ite,ite_mul,mul_one,mul_zero,one_mul,zero_mul]
  split_ifs <;> rfl
end Word
end GammaProg
end
end

/- UnitSlices -/
section
open Polynomial Finset Equiv
open scoped Classical
noncomputable section
namespace GammaProg.Word

variable {K : Type} [Field K] [Fintype K] {p b n i k : ℕ} [Fact p.Prime]
variable {I J : Type} [Fintype I] [Fintype J]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

open RH.ProductFiber
variable {d : ℕ} {g a R : K[X]} {r : K}

def unitSum (r : K) (n d : ℕ) (g a : K[X]) :=
  restrict r n d (point 1 a g)

lemma unit_slices (hr : g.eval r ≠ 0) (n d : ℕ) (a : K[X]) :
    unitSum r n d g a =
      ∑ z : K, if z ≠ 0 then signedClass n d (extendG g r) (extendA g a r z) else 0 := by
  simp only [unitSum,restrict,small,signedClass,signed,point,one_mul,← sum_filter
    (p:=fun z : K => z ≠ 0)]
  rw [sum_comm (s:=univ.filter (fun z : K => z ≠ 0))]
  refine sum_congr rfl fun B _ => ?_
  rw [← mul_sum,sum_comm (s:=univ.filter (fun z : K => z ≠ 0))]
  congr 1
  refine sum_congr rfl fun D _ => ?_
  simp_rw [extend_dvd hr,ite_and]
  rw [sum_filter]
  by_cases he : g ∣ B.val*D.val-a
  · simp only [ite_eq_left he]
    rw [sum_eq_single ((B.val*D.val).eval r)]
    · simp
    · intro z _ hz
      simp only [ite_eq_right (Ne.symm hz),ite_self]
    · simp
  · simp [he]

lemma unit_expansion (h : g ∣ (X-C r)*R-1) (k d : ℕ) (a : K[X]) :
    unitSum r (k+d) d g a =
    ∑ i ∈ range (k+1), ∑ j ∈ range (d+1), coeff false j *
        signedClass (k-i+(d-j)) (d-j) g (R^(i+j)*a) := by
  obtain ⟨p,b,_,_,f,hq⟩ := embedded K
  have he := at_one f hq r (k+d) d (point 1 a g)
  rw [Nat.add_sub_cancel,shift f hq r 1 k d h a] at he
  have ht (l) : 0 < fac l := by unfold fac;exact_mod_cast Nat.factorial_pos l
  simp only [one_pow,one_mul] at he
  exact (mul_left_cancel₀ (mul_pos (ht k) (ht d)).ne' he.symm)

lemma two_terms (d : ℕ) (u : ℕ → ℤ) :
    ∑ j ∈ range (d+1), coeff false j * u j =
      u 0 - if d = 0 then 0 else u 1 := by
  cases d with
  | zero => simp [coeff]
  | succ d =>
    rw [sum_range_succ',sum_range_succ']
    simp [coeff]
    ring

theorem unit_rec (h : g ∣ (X-C r)*R-1) (k d : ℕ) (a : K[X]) :
    unitSum r (k+1+d) d g a =
      unitSum r (k+d) d g (R*a) + (signedClass (k+1+d) d g a -
        if d = 0 then 0 else signedClass (k+d) (d-1) g (R*a)) := by
  rw [unit_expansion h,unit_expansion h,sum_range_succ']
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show k+1-(i+1)=k-i by omega,show i+1+j=i+j+1 by omega,pow_succ,mul_assoc]
  · rw [two_terms]
    simp only [Nat.sub_zero,Nat.zero_add,pow_zero,one_mul,pow_one]
    by_cases hd : d=0
    · simp [hd]
    rw [ite_eq_right hd,ite_eq_right hd,show k+1+(d-1)=k+d by omega]
end Word
end GammaProg
end
end

/- Sliced -/
section
open Polynomial Finset GammaBezoutAux GpFruit.Weak
open scoped Classical
noncomputable section
namespace GammaProg.Fiber

open Word RH.ProductFiber
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]} {r : K}
variable {m d k n s : ℕ} {A B C : ℝ}

def clean (n d : ℕ) (g a : K[X]) (r : K) : ℝ := Word.unitSum r n d g a

lemma slices (hr : g.eval r ≠ 0) (hd : d ≤ n) (a : K[X]) :
    clean n d g a r =
      ∑ z : K, if z ≠ 0 then prog n d (extendG g r) (extendA g a r z) else 0 := by
  rw [clean,unit_slices hr,Int.cast_sum]
  simp only [apply_ite Int.cast,actual hd,Int.cast_zero]

lemma clean_filter (hr : g.eval r ≠ 0) (hd : d ≤ n) (a : K[X]) :
    clean n d g a r =
      ∑ Y ∈ (mon n).filter (fun Y => g ∣ Y-a), if Y.eval r ≠ 0 then G d Y else 0 := by
  rw [slices hr hd,← sum_filter,sum_filter (s:=mon n)]
  simp_rw [prog,sum_filter (s:=mon n)]
  rw [sum_comm]
  refine sum_congr rfl fun Y _ => ?_
  simp_rw [extend_dvd hr]
  by_cases h : g ∣ Y-a
  · simp [h]
  simp [h]

lemma clean_trivial (hg : g.Monic) (hm : g.natDegree ≤ n) (hd : d ≤ n)
    (a : K[X]) (hr : g.eval r ≠ 0) :
    |clean n d g a r| ≤ (Fintype.card K:ℝ)^(n-g.natDegree) * n.choose d := by
  rw [clean_filter hr hd]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (n.choose d:ℝ) (fun Y hY => ?_)).trans ?_
  · split
    · exact G_le (mem_filter.mp hY).1 _
    · rw [abs_zero]; positivity
  rw [nsmul_eq_mul,card_fiber hg hm,Nat.cast_pow]

lemma shift_unit (ha : IsCoprime a g) (hr : g.eval r ≠ 0) (hd : d < n) :
    ∃ u : K[X], IsCoprime u g ∧
      prog n d g a = clean n d g a r - clean (n-1) d g u r +
        (if d = 0 then 0 else prog (n-1) (d-1) g u) := by
  obtain ⟨R,S,he⟩ := (linear_unit hr).symm
  have hv : g ∣ (X-C r)*R-1 := by
    refine ⟨-S,?_⟩
    linear_combination he
  have hu : IsCoprime R g := ⟨X-C r,S,by rw [mul_comm _ R,he]⟩
  refine ⟨R*a,hu.mul_left ha,?_⟩
  have h := congrArg (fun x : ℤ => (x:ℝ)) (unit_rec hv (n-1-d) d a)
  rw [show n-1-d+1+d=n by omega,show n-1-d+d=n-1 by omega] at h
  simp only [Int.cast_add,Int.cast_sub,apply_ite Int.cast,Int.cast_zero,actual hd.le,
    actual (show d-1 ≤ n-1 by omega)] at h
  unfold clean
  linarith only [h]
end Fiber
end GammaProg
end
end

/- WeakField -/
section
open Polynomial Finset GammaBezoutAux GpFruit.Weak
open scoped Classical
noncomputable section
namespace GammaProg.Fiber

open Word RH.ProductFiber
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {g a : K[X]} {r : K}
variable {m d k n s : ℕ} {A B C : ℝ}

def Hold (K : Type) [Field K] [Fintype K] [DecidableEq K] (m s d : ℕ) (B : ℝ) : Prop :=
  ∀ g ∈ mon m, Squarefree g → ∀ a : K[X], IsCoprime a g →
    |prog (m+s) d g a| ≤ B * Real.sqrt (Fintype.card K)^(s+1) ∧
    ∀ r : K, g.eval r ≠ 0 → |clean (m+s) d g a r| ≤ B * Real.sqrt (Fintype.card K)^(s+1)

lemma one_sqrt (K : Type) [Fintype K] [Nonempty K] :
    1 ≤ Real.sqrt (Fintype.card K) :=
  Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr Fintype.card_pos)

lemma start (K : Type) [Field K] [Fintype K] [DecidableEq K] (hd : d < m) :
    Hold K m 0 d (m.choose d) := by
  intro g hg _ a _
  obtain ⟨hh,he⟩ := mem_mon_iff.mp hg
  have hu : (Fintype.card K:ℝ)^(m-g.natDegree) * m.choose d ≤
      m.choose d * Real.sqrt (Fintype.card K)^(0+1) := by
    rw [he,Nat.sub_self,pow_zero,one_mul]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (one_sqrt K))
  exact ⟨(prog_trivial hh he.le a d).trans hu,fun r hr =>
    (clean_trivial hh he.le hd.le a hr).trans hu⟩

def charge (H : ℕ) (A B : ℝ) := H*(B+1)+A

lemma better_slices {H : ℕ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (good : GoodAt K (m+(s+1)) m d H A) (prev : Hold K (m+1) s d B)
    (hd : d < m) (hg : g ∈ mon m) (hs : Squarefree g) (ha : IsCoprime a g)
    (hr : g.eval r ≠ 0) :
    |clean (m+(s+1)) d g a r| ≤ charge H A B * Real.sqrt (Fintype.card K)^(s+2) := by
  obtain ⟨hmon,he⟩ := mem_mon_iff.mp hg
  have hg' : extendG g r ∈ mon (m+1) :=
    mem_mon_iff.mpr ⟨extendG_monic hmon _,(extendG_degree hmon r).trans (by rw [he])⟩
  obtain ⟨bad,hbad,hg''⟩ := good g hg hs a ha r hr
  rw [slices hr (by omega : d ≤ m+(s+1))]
  refine scale_split hB hA hbad _ ?_ ?_
  · intro z _
    split
    · rename_i hz
      have h := (prev _ hg' (extendG_square hs hr) _ (extendA_unit ha hr hz)).1
      rw [show m+1+s=m+(s+1) by omega] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · rw [abs_zero]; positivity
  · intro z he
    split
    · rename_i hz
      simpa only [Nat.add_sub_cancel_left,Nat.add_sub_cancel] using hg'' z hz he
    · rw [abs_zero]; positivity

lemma recover_cost {x y z q U V W : ℝ} (hq : 1 ≤ q) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hx : |x| ≤ U*q^(s+2)) (hy : |y| ≤ V*q^(s+1)) (hz : |z| ≤ W*q^(s+1)) :
    |x-y+z| ≤ (U+V+W)*q^(s+2) := by
  rw [add_mul,add_mul]
  have hq' : q^(s+1) ≤ q^(s+2) := pow_le_pow_right₀ hq (by omega)
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add hx (hy.trans (mul_le_mul_of_nonneg_left hq' hV))))
    (hz.trans (mul_le_mul_of_nonneg_left hq' hW)))

lemma advance {U V W : ℝ} (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hU : ∀ g ∈ mon (F:=K) m, Squarefree g → ∀ a : K[X], IsCoprime a g →
      ∀ r, g.eval r ≠ 0 → |clean (m+(s+1)) d g a r| ≤ U * Real.sqrt (Fintype.card K)^(s+2))
    (hstep : Hold K m s d V) (hlower : Hold K m s (d-1) W)
    (hd : d < m) (hq : plenty K (m+(s+1))) :
    Hold K m (s+1) d (U+V+W) := by
  intro g hg hs a ha
  obtain ⟨hmon,he⟩ := mem_mon_iff.mp hg
  constructor
  · have hq' := hq.2
    obtain ⟨r,hr⟩ := fresh hmon (by omega)
    obtain ⟨u,hu,heq⟩ := shift_unit ha hr (show d < m+(s+1) by omega)
    rw [heq,show m+(s+1)-1=m+s by omega]
    refine recover_cost (one_sqrt _) hV hW (hU g hg hs a ha r hr)
      ((hstep g hg hs u hu).2 r hr) ?_
    split
    · rw [abs_zero]; positivity
    · exact (hlower g hg hs u hu).1
  · intro r hr
    exact (hU g hg hs a ha r hr).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

variable (p : ℕ) [Fact p.Prime]

def All (m s d : ℕ) (B : ℝ) :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K p], plenty K (m+s) → Hold K m s d B

theorem simultaneous (hm : 2 ≤ m) (hd : d < m) (s : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ All p m s d B := by
  induction s generalizing m d with
  | zero =>
    exact ⟨m.choose d, by positivity, fun K _ _ _ _ _ => start K hd⟩
  | succ s ih =>
    obtain ⟨B,hB,hB'⟩ := ih (show 2 ≤ m+1 by omega) (show d < m+1 by omega)
    obtain ⟨V,hV,hV'⟩ := ih hm hd
    obtain ⟨W,hW,hW'⟩ := ih hm (show d-1 < m by omega)
    obtain ⟨H,A,hA,hA'⟩ := good p hm (show m < m+(s+1) by omega) hd
    refine ⟨charge H A B + V + W,by unfold charge;positivity,?_⟩
    intro K _ _ _ _ hq
    have hq' : plenty K (m+s) :=
      ⟨hq.1,le_trans (by omega : 2*(m+s+1) ≤ 2*(m+(s+1)+1)) hq.2⟩
    have hq'' : plenty K (m+1+s) := by rw [show m+1+s=m+(s+1) by omega]; exact hq
    apply advance hV hW _ (hV' K hq') (hW' K hq') hd hq
    intro g hg hs a ha r hr
    exact better_slices hA hB (hA' K hq) (hB' K hq'') hd hg hs ha hr

theorem all_fields (hm : 2 ≤ m) (hd : d < m) (s : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K p],
      ∀ g ∈ mon (F:=K) m, Squarefree g → ∀ a : K[X], IsCoprime a g →
      |prog (m+s) d g a| ≤ B * Real.sqrt (Fintype.card K)^(s+1) := by
  obtain ⟨B,hB,h⟩ := simultaneous p hm hd s
  let N := 9 + 2*(m+s+1)
  let T := (N:ℝ)^s * (m+s).choose d
  refine ⟨max B T,hB.trans (le_max_left _ _),?_⟩
  intro K _ _ _ _ g hg hs a ha
  by_cases hq : plenty K (m+s)
  · exact ((h K hq g hg hs a ha).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hq' : Fintype.card K ≤ N := by unfold N;unfold plenty at hq;omega
  obtain ⟨hmon,he⟩ := mem_mon_iff.mp hg
  have h0 := prog_trivial hmon (show g.natDegree ≤ m+s by omega) a d
  rw [he,Nat.add_sub_cancel_left] at h0
  have ht : |prog (m+s) d g a| ≤ T := h0.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq') _) (by positivity))
  exact ht.trans ((le_max_right B T).trans (le_mul_of_one_le_right (hB.trans (le_max_left _ _))
    (one_le_pow₀ (one_sqrt K))))
end Fiber
end GammaProg
end
end

end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.Models
section
/- MobiusStep -/
section
noncomputable section
open Finset Polynomial GammaBezoutAux GammaDwork GammaProg.RH
open scoped Classical
namespace GammaProg.Orbit

variable {K : Type} [Field K] [Fintype K] {n d : ℕ}

lemma vectors (n : ℕ) (W : K[X] → ℤ) :
    ∑ A : M K n, W A.val = ∑ v : Fin n → K, W (stdMon v) := by
  rw [sum_monic,sum_mon_vec]

lemma signed_zero (W : K[X] → ℤ) : signed 0 W = W 1 := by
  rw [signed,vectors 0 (fun z => imob K z * W z)]
  simp [stdMon,stdLow,imob]

def extend (n : ℕ) (W : K[X] → ℤ) (z : K[X]) :=
  ∑ v : Fin n → K, W (z * stdMon v)

lemma weighted [DecidableEq K] (hd : d ≤ n) (W : K[X] → ℤ) :
    signed d (extend (n-d) W) = ∑ y ∈ mon n, (∑ t ∈ (mon d).filter (fun t => t ∣ y),
      imob K t) * W y := by
  simp_rw [sum_mul,sum_filter]
  rw [sum_comm,signed,sum_monic d (fun t => imob K t * extend (n-d) W t)]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hm,hd'⟩ := mem_mon_iff.mp ht
  rw [← sum_filter,extend,← sum_mon_vec (n-d) (fun b => W (t*b)),mul_sum]
  apply sum_bij (fun b _ => t*b)
  · intro b hb
    obtain ⟨hb,hbd⟩ := mem_mon_iff.mp hb
    rw [mem_filter,mem_mon_iff]
    refine ⟨⟨hm.mul hb,?_⟩,dvd_mul_right t b⟩
    rw [natDegree_mul hm.ne_zero hb.ne_zero,hd',hbd,Nat.add_sub_of_le hd]
  · exact fun _ _ _ _ he => mul_left_cancel₀ hm.ne_zero he
  · intro y hy
    rw [mem_filter,mem_mon_iff] at hy
    obtain ⟨⟨hy,hn⟩,b,rfl⟩ := hy
    have hb := hm.of_mul_monic_left hy
    rw [natDegree_mul hm.ne_zero hb.ne_zero,hd'] at hn
    exact ⟨b,mem_mon_iff.mpr ⟨hb,by omega⟩,rfl⟩
  · exact fun _ _ => rfl

lemma signed_recurrence (hn : 0 < n) (W : K[X] → ℤ) :
    signed n W = -∑ i ∈ range n, signed i (extend (n-i) W) := by
  have hh : (∑ i ∈ range (n+1), signed i (extend (n-i) W)) = 0 := by
    rw [sum_congr rfl (fun i hi => weighted (Nat.le_of_lt_succ (mem_range.mp hi)) W),sum_comm]
    refine sum_eq_zero fun y hy => ?_
    obtain ⟨hm,he⟩ := mem_mon_iff.mp hy
    have ho : y ≠ 1 := by rintro rfl; simp at he; omega
    rw [← sum_mul,← he]
    apply mul_eq_zero_of_left
    apply Int.cast_injective (α:=ℂ)
    simpa only [mu_eq,imob,Int.cast_sum,Int.cast_zero,ite_eq_right ho] using cancel_mu hm
  have hu : extend 0 W = W := by
    funext z
    simp [extend,stdMon,stdLow]
  rw [sum_range_succ,Nat.sub_self,hu,add_comm] at hh
  exact eq_neg_of_add_eq_zero_left hh
end Orbit
end GammaProg
end
end

/- Orbit -/
section
-- Adapted from DswStepPerturbedSawinSum/Cancellation by @xiao-qiu-qiu 10423e4295.

/- Orbit -/
section
open GammaDwork Finset Function Polynomial GammaProg.RH
open scoped Classical
noncomputable section
namespace GammaProg.Orbit

variable {K L : Type} [Field K] [Field L] [Fintype L] {I : Type} [Fintype I]

lemma agree {A : Type} {u v : Fintype A} :
    @Finset.univ A u = @Finset.univ A v := by
  rw [Subsingleton.elim u v]

def test (f : K →+* L) (g a : K[X]) (W : Polynomial (MvPolynomial I K)) (z : L[X]) : ℤ :=
  ∑ u : I → L, if g.map f ∣ z * W.map (MvPolynomial.eval₂Hom f u) - a.map f
    then (1:ℤ) else 0

def addFactor (j : ℕ) (W : Polynomial (MvPolynomial I K)) :
    Polynomial (MvPolynomial (Fin j ⊕ I) K) :=
  stdMon (n:=j) (fun i => MvPolynomial.X (Sum.inl i)) *
    W.map (MvPolynomial.rename (R:=K) Sum.inr).toRingHom

lemma test_add (f : K →+* L) (g a : K[X]) (j : ℕ) (W : Polynomial (MvPolynomial I K)) :
    extend j (test f g a W) = test f g a (addFactor j W) := by
  funext z
  unfold extend test
  rw [← Fintype.sum_prod_type']
  symm
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow (Fin j) I L)]
  apply Finset.sum_congr agree
  intro u _
  have hc : (MvPolynomial.eval₂Hom f u).comp
      (MvPolynomial.rename (R:=K) (@Sum.inr (Fin j) I)).toRingHom =
      MvPolynomial.eval₂Hom f (u ∘ Sum.inr) :=
    RingHom.ext (fun x => MvPolynomial.eval₂Hom_rename _ _ _ _)
  rw [addFactor,Polynomial.map_mul,map_stdMon,Polynomial.map_map,hc]
  simp only [MvPolynomial.eval₂Hom_X',← mul_assoc]
  rfl

def equations (g a : K[X]) (W : Polynomial (MvPolynomial I K)) (i : ℕ) :=
  (Polynomial.modByMonic (W - a.map MvPolynomial.C) (g.map MvPolynomial.C)).coeff i

lemma test_one (f : K →+* L) {g : K[X]} (hg : g.Monic) (a : K[X])
    (W : Polynomial (MvPolynomial I K)) :
    test f g a W 1 = (Nat.card (solutionSet f (equations g a W)) : ℤ) := by
  have h (u : I → L) :
      (∀ i, MvPolynomial.eval₂Hom f u (equations g a W i) = 0) ↔
      g.map f ∣ W.map (MvPolynomial.eval₂Hom f u) - a.map f := by
    have hf : (MvPolynomial.eval₂Hom f u).comp MvPolynomial.C = f :=
      RingHom.ext fun x => MvPolynomial.eval₂Hom_C f u x
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd (hg.map f),Polynomial.ext_iff]
    simp only [equations,← Polynomial.coeff_map,
      Polynomial.map_modByMonic _ (hg.map MvPolynomial.C),Polynomial.map_sub,
      Polynomial.map_map,hf,Polynomial.coeff_zero]
  rw [Nat.card_eq_fintype_card]
  unfold solutionSet
  rw [Fintype.card_subtype]
  simp only [test,one_mul,Finset.sum_boole,h]

variable {p b j : ℕ} [Fact p.Prime]

lemma dilated {A : Type} (P : A → MvPolynomial I (FExt p b 1)) (hb : 1 ≤ b)
    (hj : 1 ≤ j) : integerOrbits (fun s => geoCount P (j*s)) := by
  let V (s : ℕ) := univ.image (toGeometric P (j*s))
  apply orbits_of_fixed ((geoFrob P hb)^[j]) V
  · intro s hs x
    unfold IsPeriodicPt
    rw [← Function.iterate_mul]
    change _ ↔ IsPeriodicPt (geoFrob P hb) (j*s) x
    rw [← periodic_iff P hb (Nat.mul_pos hj hs)]
    simp [V,Set.mem_range]
  intro s _
  have h : Injective (toGeometric P (j*s)) :=
    pushPoint_injective (f:=fqSubfieldIncl p b (j*s)) (P:=P)
      (FqSubfield p b (j*s)).subtype rfl
  dsimp only [V,geoCount]
  rw [Finset.card_image_of_injective _ h,card_univ,Nat.card_eq_fintype_card]

def push (e : K ≃+* FExt p b 1) (g a : K[X]) (n : ℕ) (W : Polynomial (MvPolynomial I K))
    (s : ℕ) : ℤ :=
  signed n (test ((fqSubfieldIncl p b s).comp e.toRingHom) g a W)

lemma integral_push (e : K ≃+* FExt p b 1) (hb : 1 ≤ b) (hj : 1 ≤ j)
    {g : K[X]} (hg : g.Monic) (a : K[X]) (n : ℕ) (W : Polynomial (MvPolynomial I K)) :
    IntegralTrace (fun s => push e g a n W (j*s)) := by
  induction n using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      let P := equations g a W
      refine (show IntegralTrace (fun s => geoCount (fun i => (P i).map e.toRingHom) (j*s))
        from integral_zeta (dilated _ hb hj)).congr ?_
      intro s _
      rw [push,signed_zero,test_one _ hg]
      exact (geoCount_congr (s:=j*s) P e.toRingHom
        ((fqSubfieldIncl p b (j*s)).comp e.toRingHom) (RingEquiv.refl _) rfl).symm
    have h := IntegralTrace.sum (range n) (fun i s => push e g a i (addFactor (n-i) W) (j*s))
      (fun i hi => ih i (mem_range.mp hi) _)
    refine h.neg.congr ?_
    intro s _
    simp only [push,signed_recurrence (Nat.pos_of_ne_zero hn),test_add]

lemma push_one [Fintype K] (e : K ≃+* FExt p b 1) {g : K[X]} (hg : g.Monic)
    (a : K[X]) (n : ℕ) (W : Polynomial (MvPolynomial I K)) :
    push e g a n W 1 = signed n (test (RingHom.id K) g a W) := by
  induction n using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      let P := equations g a W
      rw [push,signed_zero,signed_zero,test_one _ hg,test_one _ hg]
      rw [← geoCount_congr (s:=1) P e.toRingHom
        ((fqSubfieldIncl p b 1).comp e.toRingHom) (RingEquiv.refl _) rfl]
      exact geoCount_congr P e.toRingHom (RingHom.id K) e rfl
    rw [push,signed_recurrence (Nat.pos_of_ne_zero hn),signed_recurrence
      (Nat.pos_of_ne_zero hn) (test (RingHom.id K) g a W)]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [test_add,test_add]
    exact ih i (mem_range.mp hi) _

def sequence (e : K ≃+* FExt p b 1) (r d : ℕ) (g a : K[X]) : ℕ → ℤ :=
  push e g a (r-d) (stdMon (n:=d) (MvPolynomial.X (R:=K)))

theorem integral (e : K ≃+* FExt p b 1) (hb : 1 ≤ b) (hj : 1 ≤ j)
    {g : K[X]} (hg : g.Monic) (a : K[X]) (r d : ℕ) :
    IntegralTrace (fun s => sequence e r d g a (j*s)) :=
  integral_push e hb hj hg a _ _

theorem value (e : K ≃+* FExt p b 1) (r d : ℕ) (g a : K[X]) (s : ℕ) :
    sequence e r d g a s =
      let f := (fqSubfieldIncl p b s).comp e.toRingHom
      signedClass r d (g.map f) (a.map f) := by
  unfold sequence push signedClass test
  simp only [map_stdMon,MvPolynomial.eval₂Hom_X']
  apply congrArg (signed (r-d))
  funext z
  let φ := (fqSubfieldIncl p b s).comp e.toRingHom
  rw [vectors d (fun D => if g.map φ ∣ z * D - a.map φ then (1:ℤ) else 0)]
  exact sum_congr agree fun _ _ => rfl

theorem base [Fintype K] (e : K ≃+* FExt p b 1) {g : K[X]} (hg : g.Monic)
    (a : K[X]) (r d : ℕ) :
    sequence e r d g a 1 = signedClass r d g a := by
  rw [sequence,push_one _ hg]
  unfold signedClass test
  simp only [map_stdMon,MvPolynomial.eval₂Hom_X',Polynomial.map_id]
  apply congrArg (signed (r-d))
  funext z
  rw [vectors d (fun D => if g ∣ z * D - a then (1:ℤ) else 0)]
  exact sum_congr agree fun _ _ => rfl

end GammaProg.Orbit
end
end
end

/- Tower -/
section
/- Extension argument adapted from the Growth section of DswStepPerturbedSawinSum.Cancellation
   by @xiao-qiu-qiu, 10423e4295, now using uniformity in every characteristic. -/
noncomputable section
open Finset Polynomial GammaDwork GammaBezoutAux GammaProg.RH
open scoped Classical
namespace GammaProg.Orbit

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {g a : K[X]} {p b m s d : ℕ} [Fact p.Prime]

def Growth (S : ℝ) (s : ℕ) (T : ℕ → ℤ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, 1 ≤ n → |(T n:ℝ)| ≤ C*(S^(s+1))^n

theorem growth (e : K ≃+* FExt p b 1) (hb : 1 ≤ b)
    (hm : 2 ≤ m) (hd : d < m)
    (hg : g ∈ mon m) (hs : Squarefree g) (ha : IsCoprime a g) :
    Growth (Real.sqrt (Fintype.card K)) s (sequence e (m+s) d g a) := by
  obtain ⟨B,hB,h⟩ := Fiber.all_fields p hm hd s
  refine ⟨B,hB,?_⟩
  intro j hj
  let L := FExt p b j
  let f : K →+* L := (fqSubfieldIncl p b j).comp e.toRingHom
  have hk : Fintype.card K = p^b := by
    simpa only [mul_one] using (Fintype.card_congr e.toEquiv).trans
      (card_fqSubfield p b 1 hb le_rfl)
  have hcard : Fintype.card L = Fintype.card K ^ j := by
    rw [hk,← pow_mul]
    exact card_fqSubfield p b j hb hj
  have hq : Real.sqrt (Fintype.card L) = Real.sqrt (Fintype.card K) ^ j := by
    rw [hcard,Nat.cast_pow,PhasePath.sqrt_pow _ _ (by positivity)]
  obtain ⟨hmon,hdeg⟩ := mem_mon_iff.mp hg
  have hgL : g.map f ∈ mon m :=
    mem_mon_iff.mpr ⟨hmon.map f,by rw [natDegree_map,hdeg]⟩
  have hsL : Squarefree (g.map f) :=
    PerfectField.separable_iff_squarefree.mp (PerfectField.separable_iff_squarefree.mpr hs).map
  have hw := h L _ hgL hsL (a.map f) (ha.map (mapRingHom f))
  rw [hq,← pow_mul,Nat.mul_comm j,pow_mul] at hw
  rw [value]
  change |(signedClass (m+s) d (g.map f) (a.map f):ℝ)| ≤ _
  rwa [actual (show d ≤ m+s by omega)]

lemma growth_power {S : ℝ} {T : ℕ → ℤ} {j : ℕ} (hj : 1 ≤ j) (h : Growth S s T) :
    Growth (S^j) s (fun n => T (j*n)) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,fun n hn => ?_⟩
  have hb := h _ (Nat.mul_pos hj hn)
  simp only [← pow_mul] at hb ⊢
  rw [Nat.mul_assoc, Nat.mul_left_comm j]
  exact hb
end Orbit
end GammaProg
end
end

/- PowerData -/
section
-- Adapted from DswStepPerturbedSawinSum/Cancellation by @xiao-qiu-qiu 10423e4295.
/- FinitePowers -/
section
open Finset Filter GammaDwork GammaProg.RH GammaProg.RH.Toric
open scoped Classical
noncomputable section
namespace GammaProg.Freq

variable {p : ℕ} [Fact p.Prime] {T : ℕ → ℤ} {n : ℕ}

lemma raw_powers {F : PS ℚ} {P Q : Polynomial ℚ}
    (h : IsZeta (fun n => (T n:ℚ)) F) (hQ : Q.coeff 0 = 1)
    (hF : (Q : PS ℚ)*F = (P : PS ℚ)) :
    ∃ (r s : ℕ) (α : Fin r → ℂ_[p]) (β : Fin s → ℂ_[p]),
      ∀ k, 1 ≤ k → (T k:ℂ_[p]) = (∑ i, α i ^ k) - ∑ i, β i ^ k := by
  let f := algebraMap ℚ ℂ
  have hc := h.map f
  have he (A : Polynomial ℚ) : PowerSeries.map f (A : PS ℚ) = (A.map f : PS ℂ) := by
    ext n
    rw [PowerSeries.coeff_map,Polynomial.coeff_coe,Polynomial.coeff_coe,Polynomial.coeff_map]
  have hm := congrArg (PowerSeries.map f) hF
  rw [map_mul,he,he] at hm
  have hq : (Q.map f).coeff 0 = 1 := by rw [Polynomial.coeff_map,hQ,map_one]
  have hp : (P.map f).coeff 0 = 1 := by
    have hv := congrArg PowerSeries.constantCoeff hm
    rw [map_mul,hc.1,mul_one,← PowerSeries.coeff_zero_eq_constantCoeff,Polynomial.coeff_coe,
      Polynomial.coeff_coe,hq] at hv
    exact hv.symm
  obtain ⟨r,α,_,ha⟩ := polynomial_zeta hq
  obtain ⟨s,β,_,hb⟩ := polynomial_zeta hp
  have hx := ha.mul hc
  rw [hm] at hx
  obtain ⟨e⟩ := PhasePath.cp_equiv p
  refine ⟨r,s,e.symm ∘ α,e.symm ∘ β,?_⟩
  intro k hk
  have hu := hx.same hb hk
  simp only [powers,sum_neg_distrib,map_intCast] at hu
  apply e.injective
  simp only [map_intCast,map_sub,map_sum,map_pow,Function.comp_apply,RingEquiv.apply_symm_apply]
  linear_combination hu

def count {I : Type} [Fintype I] (f : I → ℂ_[p]) (x : ℂ_[p]) := (univ.filter fun i => f i=x).card

def sums (s : Finset ℂ_[p]) (a : ℂ_[p] → ℕ) (n : ℕ) :=
  ∑ z ∈ s, (a z : ℂ_[p]) * z^n

lemma collect {I : Type} [Fintype I] (f : I → ℂ_[p]) (s : Finset ℂ_[p])
    (hs : ∀ i, f i ≠ 0 → f i ∈ s) (hn : 1 ≤ n) :
    sums s (count f) n = ∑ i, f i ^ n := by
  calc
    _ = ∑ z ∈ s, ∑ i : I, if f i = z then z^n else 0 := by
      apply sum_congr rfl
      intro z _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      rfl
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      by_cases hi : f i = 0
      · have hz : ∀ z : ℂ_[p], (if f i=z then z^n else 0) = 0 := by
          intro z
          split
          · subst z
            rw [hi,zero_pow (by omega : n ≠ 0)]
          · rfl
        rw [sum_eq_zero (fun z _ => hz z),hi,zero_pow (by omega : n ≠ 0)]
      rw [sum_eq_single_of_mem (f i) (hs i hi)]
      · simp
      exact fun z _ hz => ite_eq_right (Ne.symm hz)

def PowerData (T : ℕ → ℤ) (s : Finset ℂ_[p]) (a b : ℂ_[p] → ℕ) :=
  0 ∉ s ∧ (∀ z, a z = 0 ∨ b z = 0) ∧
    ∀ n, 1 ≤ n → (T n:ℂ_[p]) = sums s a n - sums s b n


theorem of_rational {F : PS ℚ} {P Q : Polynomial ℚ}
    (hz : IsZeta (fun n => (T n:ℚ)) F) (hQ : Q.coeff 0 = 1)
    (hF : (Q : PS ℚ)*F = (P : PS ℚ)) :
    ∃ (s : Finset ℂ_[p]) (a b : ℂ_[p] → ℕ), PowerData T s a b := by
  obtain ⟨r,k,α,β,he⟩ := raw_powers (p:=p) hz hQ hF
  let s := (univ.image α ∪ univ.image β).erase 0
  let a := count α
  let b := count β
  refine ⟨s,fun z => a z-b z,fun z => b z-a z,notMem_erase _ _,?_,?_⟩
  · intro z
    dsimp only
    omega
  intro n hn
  have hx := collect α s (fun i hi => mem_erase.mpr ⟨hi,
    mem_union_left _ (mem_image_of_mem α (mem_univ i))⟩) hn
  have hy := collect β s (fun i hi => mem_erase.mpr ⟨hi,
    mem_union_right _ (mem_image_of_mem β (mem_univ i))⟩) hn
  rw [he n hn,← hx,← hy]
  unfold sums
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  change (a z:ℂ_[p])*z^n - (b z:ℂ_[p])*z^n = _
  dsimp only
  rcases le_total (a z) (b z) with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h]
    ring

def factor (s : Finset ℂ_[p]) (a : ℂ_[p] → ℕ) :=
  ∏ z ∈ s, oneSubInvX z⁻¹ ^ a z

lemma linear_log (z : ℂ_[p]) : IsZeta (fun k => -z^k) (oneSubInvX z⁻¹) := by
  refine ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff,coeff_oneSubInvX_zero],?_⟩
  rw [mul_comm (logs _)]
  ext k
  rw [euler_derivative]
  rcases k with _|_|k
  · rw [coeff_oneSubInvX_mul_zero,logs_coeff,ite_eq_left rfl,Nat.cast_zero,zero_mul]
  · rw [coeff_oneSubInvX_mul_succ,logs_coeff,logs_coeff,coeff_oneSubInvX_one]
    simp
  · rw [coeff_oneSubInvX_mul_succ,logs_coeff,logs_coeff,inv_inv,
      coeff_oneSubInvX_of_two_le _ (by omega),mul_zero]
    simp only [Nat.succ_ne_zero,ite_false,pow_succ]
    ring

lemma power_log (z : ℂ_[p]) (n : ℕ) :
    IsZeta (fun k => -((n:ℂ_[p])*z^k)) (oneSubInvX z⁻¹ ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine IsZeta.of_coeff (by simp) ?_
    intro k
    by_cases hk : k = 0 <;> simp [PowerSeries.coeff_one,hk]
  | succ n ih =>
    rw [pow_succ]
    simpa only [Nat.cast_succ,add_mul,one_mul,neg_add] using ih.mul (linear_log z)

lemma factor_log (s : Finset ℂ_[p]) (a : ℂ_[p] → ℕ) :
    IsZeta (fun k => -sums s a k) (factor s a) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [factor,prod_empty,sums,sum_empty,pow_zero,Nat.cast_zero,zero_mul] using
      power_log (0:ℂ_[p]) 0
  | @insert z s hz ih =>
    simpa only [factor,prod_insert hz,sums,sum_insert hz,neg_add] using (power_log z (a z)).mul ih

end GammaProg.Freq
end
end

/- OrderData -/
section
open Finset Filter GammaDwork GammaProg.RH
open scoped Classical
noncomputable section
namespace GammaProg.Freq

variable {p : ℕ} [Fact p.Prime] {z x : ℂ_[p]} {m n : ℕ} {F G : PS ℂ_[p]}

def AtOrder (F : PS ℂ_[p]) (z : ℂ_[p]) (m : ℕ) : Prop :=
  ∃ h : ℕ → ℂ_[p], IsPadicEntire p h ∧ evalEntire h z ≠ 0 ∧
    F = oneSubInvX z ^ m * PowerSeries.mk h

lemma reassemble (F : PS ℂ_[p]) : PowerSeries.mk (fun n => PowerSeries.coeff n F) = F := by
  ext n
  rw [PowerSeries.coeff_mk]

theorem AtOrder.unique (hz : z ≠ 0) (h : AtOrder F z m) (h' : AtOrder F z n) : m = n := by
  obtain ⟨f,hf,ha,hb⟩ := h
  obtain ⟨g,hg,hc,hd⟩ := h'
  exact vanishingOrder_unique hf hg hz ha hc ((reassemble F).trans hb) ((reassemble F).trans hd)

theorem AtOrder.mul (hf : AtOrder F z m) (hg : AtOrder G z n) : AtOrder (F*G) z (m+n) := by
  obtain ⟨f,hu,hu',rfl⟩ := hf
  obtain ⟨g,hv,hv',rfl⟩ := hg
  refine ⟨_,hu.mul hv,?_,?_⟩
  · rw [evalEntire_mul hu hv]
    exact mul_ne_zero hu' hv'
  · rw [reassemble,pow_add,mul_mul_mul_comm]

lemma AtOrder.zero (hf : IsPadicEntire p (fun i => PowerSeries.coeff i F))
    (hz : evalEntire (fun i => PowerSeries.coeff i F) z ≠ 0) : AtOrder F z 0 :=
  ⟨_,hf,hz,by rw [reassemble,pow_zero,one_mul]⟩

lemma one_entire : IsPadicEntire p (fun n => PowerSeries.coeff n (1 : PS ℂ_[p])) := by
  simpa only [pow_zero] using isPadicEntire_coeff_oneSubInvX_pow (0:ℂ_[p]) 0

lemma one_ne (z : ℂ_[p]) :
    evalEntire (fun n => PowerSeries.coeff n (1 : PS ℂ_[p])) z ≠ 0 := by
  rw [evalEntire_def,tsum_eq_single 0]
  · simp
  intro n hn
  simp [PowerSeries.coeff_one,hn]

lemma AtOrder.one (z : ℂ_[p]) : AtOrder 1 z 0 := AtOrder.zero one_entire (one_ne z)

lemma AtOrder.pow (h : AtOrder F z m) (k : ℕ) : AtOrder (F^k) z (m*k) := by
  induction k with
  | zero => rw [pow_zero,Nat.mul_zero]; exact AtOrder.one z
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

lemma self_order (z : ℂ_[p]) (m : ℕ) : AtOrder (oneSubInvX z ^ m) z m :=
  ⟨_,one_entire,one_ne z,by rw [reassemble,mul_one]⟩

lemma other_order (hz : z ≠ 0) (hx : x ≠ z) : AtOrder (oneSubInvX x⁻¹) z⁻¹ 0 := by
  apply AtOrder.zero (isPadicEntire_coeff_oneSubInvX _)
  have hs : ∀ n : ℕ, n ∉ ({0,1} : Finset ℕ) →
      PowerSeries.coeff n (oneSubInvX x⁻¹) * (z⁻¹)^n = 0 := by
    intro n hn
    simp only [mem_insert,mem_singleton,not_or] at hn
    rw [coeff_oneSubInvX_of_two_le _ (by omega),zero_mul]
  rw [evalEntire_def,tsum_eq_sum hs]
  simp only [sum_insert (by simp : (0:ℕ) ∉ ({1}:Finset ℕ)),sum_singleton,
    coeff_oneSubInvX_zero,coeff_oneSubInvX_one,inv_inv,pow_one,pow_zero,mul_one,neg_mul,
    ← sub_eq_add_neg]
  exact sub_ne_zero.mpr fun he => hx (by
    have h := congrArg (fun t => t*z) he
    simpa only [one_mul,mul_assoc,inv_mul_cancel₀ hz,mul_one] using h.symm)

lemma other_factors {s : Finset ℂ_[p]} (a : ℂ_[p] → ℕ) (hz : z ≠ 0) (hs : z ∉ s) :
    AtOrder (factor s a) z⁻¹ 0 := by
  induction s using Finset.induction_on with
  | empty => simpa only [factor,prod_empty] using AtOrder.one z⁻¹
  | @insert x s hx ih =>
    rw [mem_insert,not_or] at hs
    simpa only [factor,prod_insert hx,Nat.zero_mul,Nat.zero_add] using
      ((other_order hz (Ne.symm hs.1)).pow (a x)).mul (ih hs.2)

theorem factor_order {s : Finset ℂ_[p]} (a : ℂ_[p] → ℕ) (hz : z ≠ 0) (hs : z ∈ s) :
    AtOrder (factor s a) z⁻¹ (a z) := by
  have h := (self_order z⁻¹ (a z)).mul (other_factors a hz (notMem_erase z s))
  rw [factor,← mul_prod_erase _ _ hs]
  exact h

variable {U V : ℕ → ℂ_[p]} {T : ℕ → ℤ} {s : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ}

lemma zeta_eq (hf : IsZeta U F) (hg : IsZeta V G) (h : ∀ i, 1 ≤ i → U i = V i) :
    F = G := by
  have he : logs U = logs V := by
    ext i
    rw [logs_coeff,logs_coeff]
    split
    · rfl
    · exact h i (by omega)
  apply fredholm_eq_of_X_mul_derivative_eq hf.1 hg.1 hf.2
  rw [he,hg.2]

theorem match_orders (hf : IsZeta (fun k => -U k) F) (hg : IsZeta (fun k => -V k) G)
    (ht : ∀ i, 1 ≤ i → (T i:ℂ_[p]) = U i - V i) (hd : PowerData T s a b)
    (hs : z ∈ s) (hm : AtOrder F z⁻¹ m) (hn : AtOrder G z⁻¹ n) :
    a z = m-n ∧ b z = n-m := by
  have hz : z ≠ 0 := by rintro rfl; exact hd.1 hs
  have he : F * factor s b = G * factor s a := by
    apply zeta_eq (hf.mul (factor_log _ _)) (hg.mul (factor_log _ _))
    intro i hi
    have h := (ht i hi).symm.trans (hd.2.2 i hi)
    linear_combination -h
  have h₁ := hm.mul (factor_order b hz hs)
  rw [he] at h₁
  have h₂ := h₁.unique (inv_ne_zero hz) (hn.mul (factor_order a hz hs))
  rcases hd.2.1 z with h|h <;> omega
end Freq
end GammaProg
end
end
end

/- NuclearOrders -/
section
-- Adapted from DswStepPerturbedSawinSum/Traces and Spectral by @xiao-qiu-qiu 10423e4295.
/- NuclearFitting -/
section
open Module GammaDwork
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear

variable {K X Y : Type} [NontriviallyNormedField K]
variable [NormedAddCommGroup X] [NormedSpace K X]
variable [NormedAddCommGroup Y] [NormedSpace K Y]

def FixedKernel (S : X →L[K] X) (n : ℕ) : Prop :=
  ∀ x, (S^(n+1)) x = 0 → (S^n) x = 0

def Root (T : X →L[K] X) (z : K) (x : X) : Prop :=
  ∃ n : ℕ, ((1-z • T)^n) x = 0

lemma power_zero {S : X →L[K] X} {n m : ℕ} {x : X}
    (hn : (S^n) x = 0) (hm : n ≤ m) : (S^m) x = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm,pow_add,mul_apply_eq_comp,hn,map_zero]

lemma FixedKernel.lower {S : X →L[K] X} {n : ℕ} (h : FixedKernel S n)
    {m : ℕ} {x : X} (hx : (S^m) x = 0) : (S^n) x = 0 := by
  induction m generalizing x with
  | zero => exact power_zero hx (Nat.zero_le _)
  | succ m ih =>
    rw [pow_succ,mul_apply_eq_comp] at hx
    apply h
    rw [pow_succ,mul_apply_eq_comp]
    exact ih hx

lemma small_sub [CompleteSpace X] {A : X →L[K] X} (ha : ‖A‖ < 1) :
    Function.Bijective (1-A : X →L[K] X) := by
  rcases subsingleton_or_nontrivial X with hs | hn
  · exact ⟨fun _ _ _ => Subsingleton.elim _ _,fun x => ⟨x,Subsingleton.elim _ _⟩⟩
  have h := spectrum.mem_resolventSet_of_norm_lt
    (show ‖A‖ < ‖(1 : K)‖ by rwa [norm_one])
  rw [spectrum.mem_resolventSet_iff, map_one,
    ContinuousLinearMap.isUnit_iff_bijective] at h
  exact h

/- Solve the equation on the finite space containing the error. -/
lemma finite_perturbation (V : Submodule K X) [FiniteDimensional K V]
    (F : X →ₗ[K] X) (hi : Function.Injective F) (he : ∀ x, x - F x ∈ V) :
    Function.Surjective F := by
  have hv : ∀ x ∈ V, F x ∈ V := by
    intro x hx
    simpa using V.sub_mem hx (he x)
  have hh : Function.Injective (F.restrict hv) :=
    fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  intro x
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hh ⟨x-F x,he x⟩
  have hev : F v = x - F x := congrArg Subtype.val hv
  exact ⟨x + v,by rw [map_add,hev]; abel⟩

/- Factor out an invertible tail before using finite dimensionality. -/
lemma perturbation_bijective (V : Submodule K X) [FiniteDimensional K V]
    (S L : X →ₗ[K] X) (hl : Function.Bijective L) (hi : Function.Injective S)
    (he : ∀ x, L x - S x ∈ V) : Function.Bijective S := by
  let e := LinearEquiv.ofBijective L hl
  have hh := finite_perturbation V (S.comp e.symm.toLinearMap)
    (hi.comp e.symm.injective) (fun x => by
      have h := he (e.symm x)
      change e (e.symm x) - S (e.symm x) ∈ V at h
      rw [e.apply_symm_apply] at h
      exact h)
  refine ⟨hi,fun x => ?_⟩
  obtain ⟨y,hy⟩ := hh x
  exact ⟨e.symm y,hy⟩

variable {T : X →L[K] X} {V : Y →L[K] Y} {f : X →ₗ[K] Y} {z : K}

def roots (T : X →L[K] X) (z : K) : Submodule K X := by
  refine ⟨⟨⟨{x | Root T z x},?_⟩,?_⟩,?_⟩
  · rintro x y ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨m+n,by rw [map_add,power_zero hm (Nat.le_add_right m n),
      power_zero hn (Nat.le_add_left n m),zero_add]⟩
  · exact ⟨0,map_zero _⟩
  · rintro c x ⟨n,hn⟩
    exact ⟨n,by rw [map_smul,hn,smul_zero]⟩

lemma FixedKernel.roots_eq {n : ℕ} (h : FixedKernel (1-z • T) n) :
    roots T z = ((1-z • T)^n).ker :=
  le_antisymm (fun _ ⟨_,hx⟩ => h.lower hx) (fun _ hx => ⟨n,hx⟩)

/- The map P may be taken continuous.  Its error factors through
   arbitrarily high powers of the shift. -/
def Resolved (T : X →L[K] X) (z : K) : Prop :=
  FiniteDimensional K (roots T z) ∧
  ∃ n, FixedKernel (1-z • T) n ∧ ∀ k : ℕ, ∃ P : X →L[K] X,
    ∀ x, Root T z (P x) ∧ ∃ w, x - P x = ((1-z • T)^k) w

section Nuclear
variable {p : ℕ} [Fact p.Prime] {I : Type} {w : I → PosReal}
variable {u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w}

lemma finite_rows (w : I → PosReal) (s : Finset I) :
    FiniteDimensional ℂ_[p] (truncProj (p := p) (w := w) s).range := by
  let V := (truncProj (p := p) (w := w) s).range
  let f : V →ₗ[ℂ_[p]] (s → ℂ_[p]) :=
    LinearMap.pi (fun i => (WeightedC0.coordCLM i.val).toLinearMap.comp V.subtype)
  refine FiniteDimensional.of_injective f ?_
  intro x y h
  apply Subtype.ext
  apply WeightedC0.ext
  intro i
  by_cases hi : i ∈ s
  · exact congrFun h ⟨i,hi⟩
  have hz (v : V) : v.val i = 0 := by
    obtain ⟨a,ha⟩ := v.property
    change truncProj s a = v.val at ha
    rw [← ha,truncProj_apply,ite_eq_right hi]
  rw [hz,hz]

theorem nuclear_bijective (hu : IsNuclear u) (hi : Function.Injective (1-u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w)) :
    Function.Bijective (1-u : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w) := by
  obtain ⟨s,hs⟩ := hu.exists_finset_rowSup_le (show (0:ℝ) < 1/2 by norm_num)
  let A := (truncProj s).comp u
  have hsmall : ‖u - A‖ < 1 :=
    (norm_sub_truncProj_comp_le s u (by norm_num : (0:ℝ) ≤ 1/2) hs).trans_lt (by norm_num)
  letI := finite_rows (p := p) w s
  refine perturbation_bijective (truncProj (p := p) (w := w) s).range
    (1-u).toLinearMap (1-(u-A)).toLinearMap (small_sub hsmall) hi ?_
  intro x
  change x - (u x - A x) - (x - u x) ∈ _
  rw [show x - (u x - A x) - (x - u x) = A x by abel]
  exact ⟨u x,rfl⟩

lemma nuclear_power_error (hu : IsNuclear u) (k : ℕ) : IsNuclear (1 - (1-u)^k) := by
  induction k with
  | zero =>
    rw [pow_zero,sub_self]
    exact IsNuclear.zero
  | succ k ih =>
    have he : 1 - (1-u)^(k+1) = 1 - (1-u)^k + u * (1-u)^k := by
      rw [pow_succ',sub_mul,one_mul]
      abel
    rw [he]
    exact ih.add (hu.comp_right ((1-u)^k))

set_option maxHeartbeats 1200000 in
theorem resolved_of_fixed (hu : IsNuclear u) {z : ℂ_[p]} {m : ℕ}
    (hf : FiniteDimensional ℂ_[p] (genEigenspace u z m))
    (hm : FixedKernel (1-z • u) m) : Resolved u z := by
  let S := 1-z • u
  let E := genEigenspace u z m
  have hE : roots u z = E := hm.roots_eq
  refine ⟨by rw [hE]; exact hf, m,hm,fun k => ?_⟩
  obtain ⟨P,_,_,hp,_,_,_,hr,hid⟩ := exists_nuclear_proj E
  let n := m+k
  let A := S^n + P
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change (S^n) x + P x = 0 at hx
    have hxn : (S^n) x = -P x := eq_neg_of_add_eq_zero_left hx
    have hxE : x ∈ E := by
      have hmem : (S^n) x ∈ E := hxn.symm ▸ E.neg_mem (hr x)
      change (S^m) ((S^n) x) = 0 at hmem
      rw [← mul_apply_eq_comp,← pow_add] at hmem
      exact hm.lower hmem
    have hzero : (S^n) x = 0 :=
      power_zero (show (S^m) x = 0 from hxE) (Nat.le_add_right _ _)
    rwa [hzero,zero_add,hid x hxE] at hx
  have hb : Function.Bijective A := by
    have hnu : IsNuclear (1 - A) := by
      unfold A
      rw [← sub_sub]
      exact (nuclear_power_error (hu.smul z) n).sub hp
    have he : 1 - (1 - A) = A := sub_sub_cancel _ _
    rw [← he] at hi ⊢
    exact nuclear_bijective hnu hi
  obtain ⟨e,he⟩ := ContinuousLinearMap.isUnit_iff_bijective.mpr hb
  let U := (↑e⁻¹ : WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w)
  have hu' : A * U = 1 := by rw [← he]; exact e.mul_inv
  refine ⟨P.comp U,fun x => ⟨⟨m,hr (U x)⟩, (S^m) (U x),?_⟩⟩
  have ha : (S^n) (U x) + P (U x) = x := by
    change (A * U) x = x
    rw [hu',one_apply_eq_self]
  change x - P (U x) = (S^k) ((S^m) (U x))
  have hpow : (S^k) ((S^m) (U x)) = (S^n) (U x) := by
    rw [← mul_apply_eq_comp,← pow_add,Nat.add_comm k m]
  rw [hpow]
  exact sub_eq_of_eq_add ha.symm

theorem resolved_nuclear (hu : IsNuclear u) {z : ℂ_[p]} (hz : z ≠ 0) :
    Resolved u z := by
  obtain ⟨m,h,hh,_,hne,hdet⟩ := exists_vanishingOrder hu.isPadicEntire_fredholmCoeff
    (fredholmCoeff_zero u) hz
  have hmk : PowerSeries.mk (fredholmCoeff u) = fredholmDet u := by
    ext n
    rw [PowerSeries.coeff_mk,coeff_fredholmDet]
  rw [hmk] at hdet
  obtain ⟨hf,_,hstab⟩ := finrank_genEigenspace_eq_vanishingOrder hu hz hh hne hdet
  apply resolved_of_fixed hu hf
  intro x hx
  change x ∈ genEigenspace u z m
  rw [← hstab (m+1) (Nat.le_succ _)]
  exact hx

theorem roots_multiplicity [DecidableEq I] (hu : IsNuclear u) {z : ℂ_[p]}
    (hz : z ≠ 0) {m : ℕ} {h : ℕ → ℂ_[p]} (hh : IsPadicEntire p h)
    (hne : evalEntire h z ≠ 0)
    (he : fredholmDet u = oneSubInvX z ^ m * PowerSeries.mk h) :
    finrank ℂ_[p] (roots u z) = m := by
  obtain ⟨_,hf,hstab⟩ := finrank_genEigenspace_eq_vanishingOrder hu hz hh hne he
  have hm : FixedKernel (1-z • u) m := by
    intro x hx
    change x ∈ genEigenspace u z m
    rw [← hstab (m+1) (Nat.le_succ _)]
    exact hx
  rw [hm.roots_eq]
  exact hf

end Nuclear

end GpFruit.Nuclear
end
end

/- SpectralModel -/
section
open Finset Filter GammaDwork GammaProg.RH
open scoped Classical
noncomputable section
namespace GpFruit.Spectrum
open GammaProg.Freq

variable {p : ℕ} [Fact p.Prime] {R B : ℝ}
variable {I J : Type} {w : I → PosReal} {v : J → PosReal}

abbrev Operator (p : ℕ) [Fact p.Prime] {I : Type} (w : I → PosReal) :=
  WeightedC0 p I w →L[ℂ_[p]] WeightedC0 p I w

def mult (U : Operator p w) (z : ℂ_[p]) := Module.finrank ℂ_[p] (Nuclear.roots U z)

def Charge (R B : ℝ) (U : Operator p w) (V : Operator p v) :=
  ∀ s : Finset ℂ_[p], (∀ z ∈ s, z ≠ 0 ∧ 1 < ‖z⁻¹‖*R) →
    (∏ z ∈ s, (‖z⁻¹‖*R) ^ (mult U z - mult V z)) ≤ B

def Model (p : ℕ) [Fact p.Prime] (R B : ℝ) (T : ℕ → ℤ) : Prop :=
  ∃ (I J : Type) (w : I → PosReal) (v : J → PosReal)
    (U : Operator p w) (V : Operator p v), IsNuclear U ∧ IsNuclear V ∧
    (∀ k, 1 ≤ k → (T k:ℂ_[p]) = nuclearTrace (U^k) - nuclearTrace (V^k)) ∧
    Charge R B U V ∧ Charge R B V U

variable {U : Operator p w} {V : Operator p v} {T : ℕ → ℤ}

lemma fredholm_log [DecidableEq I] (h : IsNuclear U) :
    IsZeta (fun n => -nuclearTrace (U^n)) (fredholmDet U) := by
  refine ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff,coeff_fredholmDet,fredholmCoeff_zero],?_⟩
  rw [X_mul_derivative_fredholmDet h]
  congr 1
  ext k
  rw [map_neg,PowerSeries.coeff_mk,logs_coeff]
  split <;> simp

end GpFruit.Spectrum
end
end
section
open GammaDwork Finset Module
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear

variable {p : ℕ} [Fact p.Prime]

/- Blocks can have different index types and weights. -/
structure Block (p : ℕ) [Fact p.Prime] where
  index : Type
  weight : index → PosReal
  op : WeightedC0 p index weight →L[ℂ_[p]] WeightedC0 p index weight
  nuc : IsNuclear op

abbrev Block.space (F : Block p) := WeightedC0 p F.index F.weight

def Block.dim (F : Block p) (z : ℂ_[p]) : ℕ := finrank ℂ_[p] (roots F.op z)

def Block.trace (F : Block p) (n : ℕ) : ℂ_[p] := nuclearTrace (F.op^n)
namespace Block

variable {U V A C : Block p}

lemma local_order (U : Block p) {z : ℂ_[p]} (hz : z ≠ 0) :
    GammaProg.Freq.AtOrder (fredholmDet U.op) z (U.dim z) := by
  obtain ⟨m,h,hh,_,he,hd⟩ := exists_vanishingOrder U.nuc.isPadicEntire_fredholmCoeff
    (fredholmCoeff_zero U.op) hz
  change fredholmDet U.op = oneSubInvX z ^ m * PowerSeries.mk h at hd
  have hm : U.dim z = m := roots_multiplicity U.nuc hz hh he hd
  rw [hm]
  exact ⟨h,hh,he,hd⟩

end Block
end GpFruit.Nuclear
end
end
end

/- Rational -/
section
noncomputable section
open Finset GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime] {T : ℕ → ℤ} {U V : Block p}

def Signed (T : ℕ → ℤ) (U V : Block p) : Prop :=
  ∀ n, 1 ≤ n → (T n:ℂ_[p]) = U.trace n - V.trace n

lemma Signed.padic (h : Signed T U V) {a : ℕ → ℤ}
    (ha : IsZeta (fun n => (T n : ℚ)) (PowerSeries.mk (fun n => (a n:ℚ)))) :
    PowerSeries.mk (fun n => (a n:ℂ_[p])) * fredholmDet U.op = fredholmDet V.op := by
  have hz : IsZeta (fun i => (T i : ℂ_[p])) (PowerSeries.mk (fun k => (a k : ℂ_[p]))) := by
    have hi := ha.map (algebraMap ℚ ℂ_[p])
    have hx : PowerSeries.map (algebraMap ℚ ℂ_[p]) (PowerSeries.mk (fun n => (a n : ℚ))) =
        PowerSeries.mk (fun n => (a n : ℂ_[p])) := by
      ext n
      rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,PowerSeries.coeff_mk,map_intCast]
    simpa only [hx,map_intCast] using hi
  apply zeta_eq (hz.mul (GpFruit.Spectrum.fredholm_log U.nuc))
    (GpFruit.Spectrum.fredholm_log V.nuc)
  intro i hi
  rw [h i hi]
  unfold Block.trace
  ring

lemma pure_growth {S : ℝ} {s : ℕ} (hs : 1 ≤ S) (hg : Orbit.Growth S s T) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n, 1 ≤ n → |(T n:ℝ)| ≤ B ^ n := by
  obtain ⟨C,hC,h⟩ := hg
  have hx : 1 ≤ max 1 C := le_max_left _ _
  refine ⟨max 1 C * S^(s+1),one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hs),fun n hn => ?_⟩
  rw [mul_pow]
  exact (h n hn).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
    (le_self_pow₀ hx (Nat.ne_of_gt hn))) (pow_nonneg (pow_nonneg (zero_le_one.trans hs) _) _))

theorem Signed.finite {S : ℝ} {s : ℕ} (h : Signed T U V)
    (hi : IntegralTrace T) (hs : 1 ≤ S) (hg : Orbit.Growth S s T) :
    ∃ (r : Finset ℂ_[p]) (a b : ℂ_[p] → ℕ), PowerData T r a b := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨C,hC,hg⟩ := pure_growth hs hg
  have hc (n : ℕ) : |(x n : ℝ)| ≤ C^n := by
    simpa only [PowerSeries.coeff_mk,Rat.cast_intCast] using arch_zeta hx hg n
  obtain ⟨_,_,hQ,hF⟩ := borel_dwork_rational x C hC hc (fredholmCoeff V.op)
    (fredholmCoeff U.op) V.nuc.isPadicEntire_fredholmCoeff U.nuc.isPadicEntire_fredholmCoeff
    (fredholmCoeff_zero U.op) (h.padic hx)
  exact of_rational hx hQ hF

theorem Signed.orders {r : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ} (h : Signed T U V)
    (hd : PowerData T r a b) {z : ℂ_[p]} (hz : z ∈ r) :
    a z = U.dim z⁻¹ - V.dim z⁻¹ ∧ b z = V.dim z⁻¹ - U.dim z⁻¹ := by
  have h0 : z ≠ 0 := by rintro rfl; exact hd.1 hz
  exact match_orders (GpFruit.Spectrum.fredholm_log U.nuc)
    (GpFruit.Spectrum.fredholm_log V.nuc) h hd hz (U.local_order (inv_ne_zero h0))
    (V.local_order (inv_ne_zero h0))
end Freq
end GammaProg
end
end

/- Annulus -/
section
noncomputable section
open Finset GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime] {T : ℕ → ℤ} {U V : Block p}

variable {I : Type} {w : I → ℝ} {c : I → ℕ} {q : ℝ} {L : ℕ}

def Band (q : ℝ) (w : I → ℝ) (s : Finset I) (c : I → ℕ) (L : ℕ) : Prop :=
  ∀ t ⊆ s, ∀ r : ℝ, (∀ i ∈ t, w i ≤ r ∧ r < q * w i) → (∑ i ∈ t, c i) ≤ L

theorem mass (s : Finset I) (c : I → ℕ) (w : I → ℝ) {R : ℝ} (_hr : 0 ≤ R)
    (hw : ∀ i ∈ s, c i ≠ 0 → w i ≤ R) :
    ∑ i ∈ s, c i * w i ≤ (∑ i ∈ s, c i : ℕ) * R := by
  rw [Nat.cast_sum,Finset.sum_mul]
  refine sum_le_sum fun i hi => ?_
  by_cases hc : c i = 0
  · simp [hc]
  exact mul_le_mul_of_nonneg_left (hw i hi hc) (Nat.cast_nonneg _)

theorem Band.bound (hq : 10 ≤ q) {s : Finset I} (h : Band q w s c L)
    (hp : ∀ i ∈ s, 0 < w i) {R : ℝ} (hr : 0 ≤ R)
    (hw : ∀ i ∈ s, c i ≠ 0 → w i ≤ R) :
    ∑ i ∈ s, c i * w i ≤ L * (10/9 * R) := by
  induction s using Finset.strongInductionOn generalizing R with
  | _ s ih =>
    by_cases hh : ∀ i ∈ s, c i = 0
    · rw [sum_eq_zero fun i hi => by simp [hh i hi]]
      positivity
    push Not at hh
    let u := s.filter fun i => c i ≠ 0
    have hu : u.Nonempty := ⟨hh.choose,mem_filter.mpr hh.choose_spec⟩
    obtain ⟨m,hm,hmax⟩ := u.exists_max_image w hu
    have hm' := mem_filter.mp hm
    have hm0 := hp m hm'.1
    have hq' : 0 < q := by linarith
    let a := s.filter fun i => w i ≤ w m ∧ w m < q * w i
    have ha : a ⊆ s := filter_subset _ _
    have hl := h a ha (w m) (fun i hi => (mem_filter.mp hi).2)
    have hma : m ∈ a := mem_filter.mpr ⟨hm'.1,le_rfl,
      lt_mul_of_one_lt_left hm0 (by linarith)⟩
    have hb : s \ a ⊂ s := ⟨sdiff_subset,fun he => (mem_sdiff.mp (he hm'.1)).2 hma⟩
    have hf (i) (hi : i ∈ s \ a) (hc : c i ≠ 0) : w i ≤ w m / q := by
      obtain ⟨his,hia⟩ := mem_sdiff.mp hi
      rw [le_div_iff₀ hq',mul_comm]
      exact le_of_not_gt fun h' => hia (mem_filter.mpr
        ⟨his,hmax i (mem_filter.mpr ⟨his,hc⟩),h'⟩)
    have htail := ih _ hb (fun t ht => h _ (ht.trans hb.1)) (fun i hi => hp i (hb.1 hi))
      (div_nonneg hm0.le hq'.le) hf
    have htop := (mass a c w hm0.le (fun i hi _ => (mem_filter.mp hi).2.1)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hm0.le)
    have hmR := hw _ hm'.1 hm'.2
    have hs : w m / q ≤ R / 10 := div_le_div₀ hr hmR (by norm_num) hq
    rw [← sum_sdiff ha]
    refine (add_le_add htail htop).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
end Freq
end GammaProg
end
end

/- Poles -/
section
noncomputable section
open Finset GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime] {T : ℕ → ℤ} {U V : Block p}

variable {r : Finset ℂ_[p]} {a b : ℂ_[p] → ℕ}
variable (ι : ℂ_[p] ≃+* ℂ)

theorem PowerData.formula (h : PowerData T r a b) {n : ℕ} (hn : 1 ≤ n) :
    (T n : ℂ) = ∑ x ∈ r, ((a x:ℂ) - b x) * ι x ^ n := by
  have hf := congrArg ι (h.2.2 n hn)
  simpa only [sums,map_intCast,map_natCast,map_sum,map_sub,map_mul,map_pow,sub_mul,
    sum_sub_distrib] using hf

theorem PowerData.poles (h : PowerData T r a b) {S : ℝ} {s : ℕ}
    (hs : 0 < S) (hg : Orbit.Growth S s T) {z : ℂ_[p]} (hz : z ∈ r)
    (h₀ : a z ≠ 0 ∨ b z ≠ 0) : ‖ι z‖ ≤ S^(s+1) := by
  let e := (Fintype.equivFin ↥r).symm
  let y := fun j => (e j).val
  let v := fun j => ι (y j)
  let w := fun j => (a (y j):ℂ) - b (y j)
  have hi : Function.Injective v :=
    ι.injective.comp (Subtype.val_injective.comp e.injective)
  have h0 (j) : v j ≠ 0 := by
    refine (map_ne_zero_iff ι ι.injective).mpr fun hj => ?_
    exact h.1 (hj ▸ (e j).property : (0:ℂ_[p]) ∈ r)
  obtain ⟨C,hC,hg⟩ := hg
  have hw (n : ℕ) (hn : 1 ≤ n) : ‖∑ j, w j * v j ^ n‖ ≤ C*(S^(s+1))^n := by
    have he : (∑ j, w j * v j ^ n) = (T n : ℂ) :=
      (Equiv.sum_comp e (fun x => ((a x.val:ℂ)-b x.val)*ι x.val^n)).trans
        ((Finset.sum_attach r (fun x => ((a x:ℂ)-b x)*ι x^n)).trans (h.formula ι hn).symm)
    rw [he,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
    exact hg n hn
  have hp := (GammaProg.FqtPoleDecoupling _ v w _ C _ hi h0 hC (pow_pos hs _) le_rfl hw).1
  obtain ⟨j,hj⟩ := e.surjective ⟨z,hz⟩
  have hy : y j = z := congrArg Subtype.val hj
  change ‖ι z‖ ≤ _
  rw [← hy]
  apply hp j
  unfold w
  rw [hy,sub_ne_zero,Ne,Nat.cast_inj]
  rcases h.2.1 z with ha|hb <;> omega

theorem PowerData.at_one (h : PowerData T r a b) :
    |(T 1:ℝ)| ≤ (∑ z ∈ r, (a z:ℝ) * ‖ι z‖) + ∑ z ∈ r, (b z:ℝ) * ‖ι z‖ := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_intCast,h.formula ι le_rfl]
  simp only [pow_one,sub_mul,sum_sub_distrib]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [norm_mul,Complex.norm_natCast] using
      norm_sum_le r (fun z => (a z:ℂ) * ι z)
  · simpa only [norm_mul,Complex.norm_natCast] using
      norm_sum_le r (fun z => (b z:ℂ) * ι z)
end Freq
end GammaProg
end
end

/- Shape -/
section
noncomputable section
open Finset GammaDwork GammaProg.RH GpFruit.Nuclear
open scoped Classical
namespace GammaProg.Freq
variable {p : ℕ} [Fact p.Prime] {T : ℕ → ℤ} {U V : Block p}

open GammaProg.Ranks GammaProg.Small
variable {t d s : ℕ} {q : ℝ} {ι : ℂ_[p] ≃+* ℂ}

def excess (U V : Block p) (x : ℂ_[p]) : ℕ := U.dim x⁻¹ - V.dim x⁻¹

def Thin (ι : ℂ_[p] ≃+* ℂ) (q : ℝ) (r : Finset ℂ_[p]) :=
  ∃ R : ℝ, ∀ x ∈ r, ‖ι x‖ ≤ R ∧ R < q * ‖ι x‖

structure Shape (ι : ℂ_[p] ≃+* ℂ) (q : ℝ) (t d s : ℕ) (U V : Block p) : Prop where
  positive : ∀ r : Finset ℂ_[p], 0 ∉ r → (∑ x ∈ r, excess U V x) ≤ row (t+1) d s
  weight : ∀ x : ℂ_[p], x ≠ 0 → excess U V x ≠ 0 → ‖ι x‖ ≤ Real.sqrt q ^ s
  negative : ∀ r : Finset ℂ_[p], 0 ∉ r → Thin ι q r →
    (∑ x ∈ r, excess V U x) ≤ t.choose d * B t s

theorem Shape.positive_bound (h : Shape ι q t d s U V) {r : Finset ℂ_[p]}
    {a b : ℂ_[p] → ℕ} (he : Signed T U V) (hD : PowerData T r a b) :
    (∑ x ∈ r, (a x:ℝ) * ‖ι x‖) ≤ ((t+1).choose d:ℝ) * A t s * Real.sqrt q^s := by
  have hw (x : ℂ_[p]) (hx : x ∈ r) (ha : a x ≠ 0) : ‖ι x‖ ≤ Real.sqrt q^s :=
    h.weight x (by rintro rfl; exact hD.1 hx) (by unfold excess; rwa [← (he.orders hD hx).1])
  refine (mass r a (fun x => ‖ι x‖) (by positivity) hw).trans ?_
  have hr := (h.positive _ hD.1).trans (row_upper (by omega) d s)
  rw [show 2*(t+1)-2=2*t by omega] at hr
  have ha : (∑ x ∈ r, a x) = ∑ x ∈ r, excess U V x :=
    sum_congr rfl fun x hx => (he.orders hD hx).1
  rw [ha]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (by positivity)

theorem Shape.negative_bound (h : Shape ι q t d s U V) {r : Finset ℂ_[p]}
    {a b : ℂ_[p] → ℕ} (he : Signed T U V) (hD : PowerData T r a b)
    (hq : 10 ≤ q) (hg : Orbit.Growth (Real.sqrt q) s T) :
    (∑ x ∈ r, (b x:ℝ) * ‖ι x‖) ≤ (t.choose d:ℝ) * B t s * (10/9 * Real.sqrt q^(s+1)) := by
  have hn : Band q (fun x => ‖ι x‖) r b (t.choose d * B t s) := by
    intro u hu R hR
    refine le_trans (le_of_eq ?_) (h.negative u (fun h0 => hD.1 (hu h0)) ⟨R,hR⟩)
    exact sum_congr rfl fun x hx => (he.orders hD (hu hx)).2
  have h0 : 0 < Real.sqrt q := Real.sqrt_pos.2 (by linarith)
  have hi (x : ℂ_[p]) (hx : x ∈ r) : 0 < ‖ι x‖ := norm_pos_iff.mpr
    ((map_ne_zero_iff ι ι.injective).mpr (by rintro rfl;exact hD.1 hx))
  rw [← Nat.cast_mul]
  exact hn.bound hq hi (pow_pos h0 _).le (fun _ hx hb => hD.poles ι h0 hg hx (.inr hb))

theorem Shape.estimate (h : Shape ι q t d s U V) (he : Signed T U V)
    (hq : 10 ≤ q) (hi : IntegralTrace T) (hg : Orbit.Growth (Real.sqrt q) s T) :
    |(T 1 : ℝ)| ≤ Small.limit q t s d := by
  obtain ⟨r,a,b,hD⟩ := he.finite hi (Real.one_le_sqrt.mpr (by linarith)) hg
  have hp := h.positive_bound he hD
  have hn := h.negative_bound he hD hq hg
  refine (hD.at_one ι).trans ((add_le_add hp hn).trans ?_)
  rw [Small.limit]
  have h0 : 0 ≤ (t.choose d : ℝ) * B t s * Real.sqrt q^(s+1) := by positivity
  have h1 : 0 ≤ ((t+1).choose d : ℝ) * A t s * Real.sqrt q^s := by positivity
  linarith only [h0,h1]
end Freq
end GammaProg
end
end

/- Interpolate -/
section
noncomputable section
open Finset Equiv Polynomial GammaDwork GammaProg.RH GammaProg.Word
open GammaBezoutAux
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime]
variable {π : Perm (Fin m)} {α β : Fin m → Bar p}

structure Regular (b : ℕ) (π : Perm (Fin m)) (α β : Fin m → Bar p) : Prop where
  distinct : Function.Injective α
  roots : Descent.invariant π (p^b) α
  values : Descent.invariant π (p^b) β
  units : ∀ i, β i ≠ 0

variable {K : Type} [Field K] [Fintype K]
variable (f : K →+* Bar p) (hq : Fintype.card K = p ^ b)

include hq in
theorem Regular.interpolate (h : Regular b π α β) (n : ℕ) :
    ∃ a : K[X], ∀ i, eval (α i) (a.map f) = (-1:Bar p)^n * β i := by
  let F := iterateFrobenius (Bar p) p b
  let v := fun i => (-1:Bar p)^n * β i
  let P := Lagrange.interpolate univ α v
  have hi : Set.InjOn α ↑(univ : Finset (Fin m)) := h.distinct.injOn
  have hr i : eval (α i) P = v i := Lagrange.eval_interpolate_at_node v hi (mem_univ i)
  have hm : P.map F = P := by
    apply Lagrange.eq_interpolate_of_eval_eq v hi
    · exact lt_of_le_of_lt degree_map_le (Lagrange.degree_interpolate_lt v hi)
    intro i _
    obtain ⟨u,rfl⟩ := π.surjective i
    have hu : α (π u) = F (α u) := h.roots u
    have hv : β (π u) = F (β u) := h.values u
    rw [hu,eval_map_apply,hr]
    simp only [v,map_mul,map_pow,map_neg,map_one,hv]
  have hp : P ∈ lifts f := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    apply (fixed_bar f hq _).mp
    change F (P.coeff i) = _
    rw [← coeff_map,hm]
  obtain ⟨a,ha⟩ := (mem_lifts _).mp hp
  exact ⟨a,fun i => by rw [ha]; exact hr i⟩

include hq in
theorem Regular.polys [NeZero b] [DecidableEq K] (h : Regular b π α β) (n : ℕ) :
    ∃ g ∈ mon (F:=K) m, Squarefree g ∧ g.map f = rootPoly α ∧
      ∃ a : K[X], IsCoprime a g ∧ target f n a ∘ α = β := by
  obtain ⟨g,hg⟩ := exists_monic f hq (σ:=π) ⟨α,h.roots⟩
  change g.val.map f = rootPoly α at hg
  have hs : Squarefree g.val := (roots_nodup f g.property.1.ne_zero).mp (by
    rw [hg,rootPoly_roots,bag_nodup];exact h.distinct)
  obtain ⟨a,ha⟩ := h.interpolate f hq n
  refine ⟨g.val,mem_mon_iff.mpr g.property,hs,hg,a,?_,?_⟩
  · rw [← Polynomial.isCoprime_map f,hg,isCoprime_comm,rootPoly,IsCoprime.prod_left_iff]
    intro i _
    rw [(irreducible_X_sub_C (α i)).coprime_iff_not_dvd,dvd_iff_isRoot,IsRoot,ha]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (h.units i)
  · funext i
    rw [Function.comp_apply,target,ha,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
end Labels
end GammaProg
end
end

/- Signal -/
section
noncomputable section
open Finset Equiv Polynomial GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime]
variable {π : Perm (Fin m)} {α β : Fin m → Bar p}

theorem invariant_pow (h : Descent.invariant π (p^b) α) (j : ℕ) :
    Descent.invariant (π^j) (p^(b*j)) α := by
  intro i
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Perm.mul_apply,h,ih,← pow_mul,Nat.mul_succ b j,pow_add]

theorem Regular.power (h : Regular b π α β) (j : ℕ) :
    Regular (b*j) (π^j) α β :=
  ⟨h.distinct,invariant_pow h.roots j,invariant_pow h.values j,h.units⟩

variable [NeZero b]

def signal (b n d : ℕ) [NeZero b] (π : Perm (Fin m)) (α β : Fin m → Bar p) (j : ℕ) : ℤ :=
  if hj : j = 0 then 0 else by
    let _ : NeZero j := ⟨hj⟩
    exact measured (b*j) n d (π^j) α β

lemma signal_pos [NeZero j] :
    signal b n d π α β j = measured (b*j) n d (π^j) α β := by
  rw [signal,dite_eq_right (NeZero.ne j)]

lemma signal_one : signal b n d π α β 1 = measured b n d π α β := by
  rw [signal_pos,pow_one]
  congr 1
  exact mul_one _

lemma signal_power [NeZero j] (k : ℕ) :
    signal (b*j) n d (π^j) α β k = signal b n d π α β (j*k) := by
  by_cases hk : k = 0
  · simp [hk,signal]
  let _ : NeZero k := ⟨hk⟩
  rw [signal_pos,signal_pos,← pow_mul]
  congr 1
  exact mul_assoc _ _ _

abbrev base (p b : ℕ) [Fact p.Prime] := (FqSubfield p b 1).subtype

theorem signal_eq {g a : (FExt p b 1)[X]} (hg : Squarefree g) (hd : d ≤ n)
    (hr : g.map (base p b) = rootPoly α) (hv : target (base p b) n a ∘ α = β)
    (π : Perm (Fin m)) (hj : 1 ≤ j) :
    signal b n d π α β j =
      (-1:ℤ)^m * (-1:ℤ)^d * ((Perm.sign π:ℤ)^j *
        Orbit.sequence (RingEquiv.refl _) n d g a j) := by
  let _ : NeZero j := ⟨Nat.ne_of_gt hj⟩
  let ι := fqSubfieldIncl p b j
  let f := (FqSubfield p b j).subtype
  have he (P : (FExt p b 1)[X]) : (P.map ι).map f = P.map (base p b) := by
    rw [Polynomial.map_map];rfl
  have hv' : β = target f n (a.map ι) ∘ α := by
    rw [← hv]
    funext i
    simp only [Function.comp_apply,target,he]
  have hn (z : Bar p) : z ∈ ((g.map ι).map f).roots ↔ ∃ i, α i = z := by
    rw [he,hr,rootPoly_roots,bag,Multiset.mem_map]
    simp
  have hs : Squarefree (g.map ι) :=
    PerfectField.separable_iff_squarefree.mp (PerfectField.separable_iff_squarefree.mpr hg).map
  rw [signal_pos,hv',measured_eq f (card_fqSubfield p b j (NeZero.pos b) hj) hd hs _ _ _ hn,
    Orbit.value]
  change twist (π^j) * _ * signedClass _ _ (g.map ι) (a.map ι) =
    _ * ((Perm.sign π:ℤ)^j * signedClass _ _ (g.map ι) (a.map ι))
  have hp : ((Perm.sign π ^ j : ℤˣ) : ℤ) = (Perm.sign π:ℤ)^j :=
    map_pow (Units.coeHom ℤ) _ _
  rw [twist,Fintype.card_fin,map_pow,hp]
  ring
end Labels
end GammaProg
end
end

/- Models -/
section
noncomputable section
open Finset Equiv Polynomial GammaDwork GammaProg.RH GammaProg.Word GammaBezoutAux
open scoped Classical
namespace GammaProg.Labels
variable {p b n m s t d j : ℕ} [Fact p.Prime]
variable {π : Perm (Fin m)} {α β : Fin m → Bar p}

open GpFruit.Nuclear GammaProg.Freq
variable [NeZero b]

lemma integral_unit {T : ℕ → ℤ} (hi : IntegralTrace T) (n : ℕ) :
    IntegralTrace (fun j => (-1:ℤ)^n * T j) := by
  induction n with
  | zero => simpa
  | succ n ih => simpa only [pow_succ',neg_one_mul,neg_mul,one_mul] using ih.neg

lemma base_card (p b : ℕ) [Fact p.Prime] [NeZero b] :
    Fintype.card (FExt p b 1) = p^b := by
  simpa only [mul_one] using card_fqSubfield p b 1 (NeZero.pos b) le_rfl

theorem Regular.integral (h : Regular b π α β) (hd : d ≤ n) :
    IntegralTrace (signal b n d π α β) := by
  obtain ⟨g,hg,hs,hr,a,ha,hv⟩ := h.polys (base p b) (base_card p b) n
  have hi : IntegralTrace (Orbit.sequence (RingEquiv.refl _) n d g a) := by
    simpa only [one_mul] using Orbit.integral (RingEquiv.refl _) (NeZero.pos b) (j:=1)
      le_rfl (mem_mon_iff.mp hg).1 a n d
  apply (integral_unit (integral_unit (hi.twist (Perm.sign π)) d) m).congr
  intro j hj
  rw [signal_eq hs hd hr hv π hj,mul_assoc]

theorem Regular.growth (h : Regular b π α β) (hm : 2 ≤ m) (hd : d < m) (s : ℕ) :
    Orbit.Growth (Real.sqrt (p^b:ℕ)) s (signal b (m+s) d π α β) := by
  obtain ⟨g,hg,hs,hr,a,ha,hv⟩ := h.polys (base p b) (base_card p b) (m+s)
  have hw := Orbit.growth (s:=s) (RingEquiv.refl _) (NeZero.pos b) hm hd hg hs ha
  rw [base_card p b] at hw
  obtain ⟨C,hC,hw⟩ := hw
  refine ⟨C,hC,fun j hj => ?_⟩
  rw [signal_eq hs (show d ≤ m+s by omega) hr hv π hj]
  rcases Int.units_eq_one_or (Perm.sign π) with hπ|hπ <;>
    simpa [hπ,abs_mul,abs_pow] using hw j hj

def Models : Prop :=
  ∀ (p b t s d : ℕ) [Fact p.Prime] [NeZero b], Middle ((p^b:ℕ):ℝ) t s d →
  ∀ (π : Perm (Fin (t+1))) (α β : Fin (t+1) → Bar p), Regular b π α β →
  ∃ (ι : ℂ_[p] ≃+* ℂ) (U V : Block p), Signed (signal b (t+1+s) d π α β) U V ∧
    Shape ι (p^b:ℕ) t d s U V

theorem within (h : Models) : Within := by
  intro p b t s d hp hb hm π α β hf hα hβ hu
  have hR : Regular b π α β := ⟨hf,hα,hβ,hu⟩
  obtain ⟨ι,U,V,he,hs⟩ := h _ _ _ _ _ hm _ _ _ hR
  have ht := hm.pos
  have hd := hm.deg
  rw [← signal_one]
  exact hs.estimate he hm.big (hR.integral (by omega)) (hR.growth (by omega) (by omega) s)
end Labels
end GammaProg
end
end

end
