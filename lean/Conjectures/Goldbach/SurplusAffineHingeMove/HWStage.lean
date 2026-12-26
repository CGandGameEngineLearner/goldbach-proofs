import Conjectures.Goldbach.SurplusAffineHingeMove.HWNormalize
namespace NianAffineMove.Wrap
noncomputable section
open Finset Filter
open scoped Classical Topology

def bias (N : ℕ) : ℝ := 3*(Real.log (Real.log N))^4/Real.log N
def Y (N : ℕ) : ℝ := Real.sqrt N * Real.exp (-3 * (Real.log (Real.log N))^4)
def Z (N : ℕ) (ε : ℝ) : ℝ := (N : ℝ) ^ ((1:ℝ)/2 + ε)

structure Stage (N : ℕ) (δ ε K : ℝ) : Prop where
  law : LawAt N δ K
  hK : 0 < K
  hn : 2 ≤ N
  hl : 1 ≤ Real.log N
  hpow : (Real.log N)^900 ≤ N
  hd : 0 < δ
  he : 0 < ε
  hu : ε < 1/1000
  hinv : 1 / Real.log N ≤ ε
  hbd : bias N ≤ δ/2
  hbe : bias N ≤ ε

variable {N g : ℕ} {δ ε K : ℝ}

lemma stages (hw : OuterLaw) (hd : 0 < δ) (hdu : δ < 1/20) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 1/1000 →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → Stage N δ ε K := by
  obtain ⟨K,hK,hmain⟩ := hw δ hd hdu
  refine ⟨K,hK,fun ε he hu => eventually_atTop.1 ?_⟩
  have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hpow := (Real.isLittleO_pow_log_id_atTop (n:=900)).bound
    (show (0:ℝ) < 1 from one_pos)
  have hb : Tendsto bias atTop (𝓝 0) := by
    have ht := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp hlog
    change Tendsto (fun N : ℕ => 3*(Real.log (Real.log N))^4/Real.log N) atTop (𝓝 0)
    simpa [Function.comp_def,mul_div_assoc] using ht.const_mul 3
  have hinv : Tendsto (fun N : ℕ => 1 / Real.log N) atTop (𝓝 0) := by
    simp_rw [one_div]
    exact hlog.inv_tendsto_atTop
  filter_upwards [eventually_ge_atTop 2,hmain,hlog.eventually_ge_atTop 1,hnat.eventually hpow,
    hinv.eventually (ge_mem_nhds he),hb.eventually (ge_mem_nhds (half_pos hd)),
    hb.eventually (ge_mem_nhds he)] with N hn hlaw hl hpow hi hbd hbe
  intro hen
  refine ⟨hlaw hen,hK,hn,hl,?_,hd,he,hu,hi,hbd,hbe⟩
  change ‖(Real.log N)^900‖ ≤ 1 * ‖(N:ℝ)‖ at hpow
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs] at hpow
  exact (le_abs_self _).trans (hpow.trans_eq (abs_of_nonneg (Nat.cast_nonneg N)))

lemma Stage.pos (D : Stage N δ ε K) : (0:ℝ) < N := by
  exact_mod_cast (show 0 < N by have := D.hn; omega)

lemma Stage.log_pos (D : Stage N δ ε K) : 0 < Real.log N := zero_lt_one.trans_le D.hl
lemma Stage.bias_nn (D : Stage N δ ε K) : 0 ≤ bias N :=
  div_nonneg (by positivity) D.log_pos.le
lemma Stage.posY (D : Stage N δ ε K) : 0 < Y N :=
  mul_pos (Real.sqrt_pos.mpr D.pos) (Real.exp_pos _)
lemma Stage.posZ (D : Stage N δ ε K) : 0 < Z N ε := Real.rpow_pos_of_pos D.pos _

lemma Stage.markY (D : Stage N δ ε K) (g : ℕ) :
    mark N g (Y N) = 1/2-bias N-u N g := by
  unfold mark Y bias
  rw [Real.log_mul (Real.sqrt_pos.mpr D.pos).ne' (Real.exp_pos _).ne',
    Real.log_sqrt D.pos.le,Real.log_exp]
  have hL := D.log_pos
  field_simp
  ring

lemma Stage.markZ (D : Stage N δ ε K) (g : ℕ) :
    mark N g (Z N ε) = 1/2+ε-u N g := by
  unfold mark Z
  rw [Real.log_rpow D.pos, mul_div_cancel_right₀ _ D.log_pos.ne']

lemma Stage.range (D : Stage N δ ε K) (hg : 1 ≤ g)
    (hgu : (g:ℝ) ≤ (N:ℝ)^(1/2-δ)) :
    δ/2 ≤ mark N g (Y N) ∧ mark N g (Y N) ≤ mark N g (Z N ε) ∧
    mark N g (Z N ε) ≤ 501/1000-u N g := by
  have hl := Real.log_le_log (show (0:ℝ)<g by exact_mod_cast (show 0<g from hg)) hgu
  rw [Real.log_rpow D.pos] at hl
  have hu : u N g ≤ 1/2-δ := (div_le_iff₀ D.log_pos).mpr hl
  rw [D.markY,D.markZ]
  exact ⟨by linarith [D.hbd],by linarith [D.bias_nn,D.he],by linarith [D.hu]⟩

end
end NianAffineMove.Wrap
