import Conjectures.TriangleLogSaving.Eg05.FactorSum

open Finset OGPLongProof.High
open scoped Classical BigOperators
noncomputable section
namespace EG05.Uniform

def RangeOf (M W C : ℕ) (U : Finset ℕ) :=
  ∀ a ∈ U, W^C ≤ a ∧ a^C ≤ M

variable {M W C D A B K N s e L : ℕ} [NeZero N]
  {U : Finset ℕ} {g : ZMod N → ℂ} {β : ℕ → ℂ}

lemma RangeOf.sub (h : RangeOf M W C U) (hw : 1 ≤ W) (hp : ∀ a ∈ U, Nat.Prime a)
    (hd : D ≤ C) : RangeOf M W D U := by
  intro a ha
  exact ⟨(Nat.pow_le_pow_right hw hd).trans (h a ha).1,
    (Nat.pow_le_pow_right (hp a ha).pos hd).trans (h a ha).2⟩

def spanB (M A : ℕ) := (2*M^3)/A+1

lemma spanB_range (hm : 1 ≤ M) (ha : 1 ≤ A) (hl : A ≤ M) :
    M ≤ spanB M A ∧ 2*M^3 < A * spanB M A ∧ A * spanB M A ≤ 4*M^3 := by
  have h : M ≤ M^3 := Nat.le_pow (by decide)
  have h₀ : M*A ≤ 2*M^3 := by
    refine (Nat.mul_le_mul_left _ hl).trans ?_
    rw [← sq]
    exact (Nat.pow_le_pow_right hm (show 2 ≤ 3 by decide)).trans (by omega)
  have h₁ := (Nat.le_div_iff_mul_le ha).mpr h₀
  have h₂ := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self (2*M^3/A))
  rw [Nat.mul_comm _ A,Nat.succ_eq_add_one] at h₂
  have h₃ := Nat.mul_div_le (2*M^3) A
  unfold spanB
  rw [Nat.mul_add,Nat.mul_one] at h₂ ⊢
  exact ⟨Nat.le_succ_of_le h₁,h₂,by omega⟩

lemma spanB_mono {a : ℕ} (ha : 1 ≤ A) (h : A ≤ a) : spanB M a ≤ spanB M A := by
  apply Nat.add_le_add_right
  rw [Nat.le_div_iff_mul_le ha]
  exact (Nat.mul_le_mul_left _ h).trans (Nat.div_mul_le_self _ _)

def AllRect (M W K s e : ℕ) (g : ZMod N → ℂ) :=
  ∀ A : ℕ, W^e ≤ A → A^e ≤ M → Rect A (spanB M A) s (K^2) g

lemma FactorSum.block (h : FactorSum (2*M^3) U g β)
    (hS : Span M W) (he : 1 ≤ e) (hr : RangeOf M W (e+1) U)
    (hK : K ≤ M) (hk : 1 ≤ K) (hall : AllRect M W K s e g) (t : ℕ) :
    (∑ a ∈ U.filter (fun a => Nat.log 2 a = t), rowNorm (spanB M a) s a g β) ≤
      (24:ℝ)*M^3/K := by
  let S := U.filter (fun a => Nat.log 2 a = t)
  let A := 2^t
  have hs : S ⊆ marks A := by
    intro a ha
    have hm := mark_log (h.prime _ (mem_filter.mp ha).1) (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_range.mpr hm.2.2,hm⟩
  change (∑ a ∈ S, _) ≤ _
  rcases S.eq_empty_or_nonempty with hem|⟨i,hi⟩
  · rw [hem,sum_empty]; positivity
  have hi' := (mem_filter.mp (hs hi)).2
  have hp : 1 ≤ A := by unfold A; exact one_le_pow₀ (by decide)
  have hw := hS.wide
  obtain ⟨hu,hv⟩ := hr i (mem_filter.mp hi).1
  have hl : W^e ≤ A := by
    rw [pow_succ'] at hu
    have hh := (Nat.mul_le_mul_right (W^e) (show 2 ≤ W by omega)).trans hu
    have := hi'.2.2
    omega
  have ha : A^e ≤ M := (Nat.pow_le_pow_left hi'.2.1 e).trans
    ((Nat.pow_le_pow_right hi'.1.pos (by omega : e ≤ e+1)).trans hv)
  have ham : A ≤ M := (Nat.le_pow he).trans ha
  have hb := spanB_range hS.mpos hp ham
  have H := (hall A hl ha).taper h.unit h.bound hk (hK.trans hb.1) hs
    (spanB M) (fun a ha => spanB_mono hp (mem_filter.mp (hs ha)).2.2.1)
  apply H.trans (div_le_div_of_nonneg_right _ (by positivity))
  have he₁ : (A:ℝ)*spanB M A ≤ 4*(M:ℝ)^3 := by exact_mod_cast hb.2.2
  linarith

lemma FactorSum.large (h : FactorSum (2*M^3) U g β)
    (hS : Span M W) (hn : N = 8*M^3) (he : 1 ≤ e)
    (hr : RangeOf M W (e+1) U) (hK : W^(L+2) ≤ M)
    (hall : AllRect M W (W^(L+2)) s e g) :
    ‖cube s g‖ ≤ ((W:ℝ)^L)⁻¹ := by
  have hm := hS.mpos
  have hp : 0 < M^3 := pow_pos hm _
  apply (h.cubes (by omega) s).trans
  have ha : ∀ a ∈ U, Nat.log 2 a ∈ range (2*W+1) := fun a hₐ =>
    mem_range.mpr (Nat.lt_succ_of_le ((Nat.log_mono_right
      ((Nat.le_pow (Nat.succ_pos _)).trans (hr a hₐ).2)).trans (dyadic_count hS)))
  rw [←sum_fiberwise_of_maps_to ha,div_le_iff₀ (by exact_mod_cast NeZero.pos N)]
  refine (sum_le_card_nsmul _ _ _ (fun t _ => h.block hS he hr hK
    (one_le_pow₀ hS.pos) hall t)).trans ?_
  rw [nsmul_eq_mul,card_range,hn]
  push_cast
  have hw : (100:ℝ) ≤ W := by exact_mod_cast hS.wide
  have hw0 : 0 < (W:ℝ) := by linarith
  have hm0 : 0 < (M:ℝ) := by exact_mod_cast hm
  rw [pow_add]
  field_simp
  nlinarith

end EG05.Uniform
end
